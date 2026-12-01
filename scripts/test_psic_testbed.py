"""Tests for the two-receiver PSIC testbed (scripts/psic_testbed.py).

Unit tests check the byte algorithm against the reference implementation and
the published vectors, the key-independence of receiver feedback, and the pad
ledger. End-to-end tests run every role as a separate process over TCP.
"""

import io
import json
import random
import secrets
import socket
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path

import psic_testbed as tb
from stratified_extractor import PAD_512, extract_pad, sample_blocks

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "psic_testbed.py"
COORD_EXTRA: list[str] = []  # extra coordinator arguments (none needed on this branch)


def reader(data: bytes, cut: int | None = None):
    return io.BytesIO(data if cut is None else data[:cut]).read


def jitter_reader(data: bytes, rng: random.Random):
    pos = 0

    def read(n: int) -> bytes:
        nonlocal pos
        take = rng.randint(1, n)
        out = data[pos : pos + take]
        pos += len(out)
        return out

    return read


class ByteAgreement(unittest.TestCase):
    def test_published_vectors(self):
        published = json.loads((HERE / "testbed_vectors.json").read_text())
        self.assertEqual(len(published["vectors"]), 3)
        for v in published["vectors"]:
            self.assertEqual(v, tb.vector(v["index"]))

    def test_streaming_matches_reference_across_chunk_sizes(self):
        key, rid = tb.vector_key(), tb.vector_round_id(0)
        payload, seed = tb.vector_payload(0), tb.vector_seed(0)
        frame = tb.build_frame(rid, payload)
        ref = sample_blocks(key, lambda o, n: payload[o : o + n], profile=PAD_512)
        expected_ct = tb.vector(0)["ciphertext"]
        for chunk in (1, 7, 127, 128, 129, 1000, 1460, 4096, 65536, tb.FRAME_BYTES):
            with self.subTest(chunk=chunk):
                out = tb.storage_phase(reader(frame), chunk, "honest", key)
                self.assertEqual(out.status, "complete")
                carry = tb.parse_carry(out.carry)
                self.assertEqual(carry.data, ref)
                self.assertEqual((carry.round_id, carry.payload_digest), (rid, tb.sha256(payload)))
                pad = extract_pad(carry.data, seed, profile=PAD_512)
                self.assertEqual(tb.xor(tb.RECORD, pad).hex(), expected_ct)
        rng = random.Random(1)
        for chunk in (300, 5000):
            out = tb.storage_phase(jitter_reader(frame, rng), chunk, "honest", key)
            self.assertEqual(tb.parse_carry(out.carry).data, ref)

    def test_carry_sizes_and_recovery(self):
        key, payload = tb.vector_key(), tb.vector_payload(1)
        frame = tb.build_frame(tb.vector_round_id(1), payload)
        sizes = {}
        for strategy, guess in (("honest", None), ("guess", key), ("guess", secrets.token_bytes(24)),
                                ("full", None), ("overflow", None)):
            out = tb.storage_phase(reader(frame), 4096, strategy, key, guess)
            sizes[strategy] = len(out.carry)
            if strategy == "overflow":
                continue
            carry = tb.parse_carry(out.carry)
            self.assertEqual(sum(carry.composition().values()), len(out.carry))
            held, sample = tb.sample_from_carry(carry, key)
            if guess is None or guess == key:
                self.assertEqual((held, sample), (48, sample_blocks(key, lambda o, n: payload[o : o + n],
                                                                     profile=PAD_512)))
            else:
                self.assertLess(held, 48)
                self.assertIsNone(sample)
        self.assertEqual(sizes, {"honest": 6193, "guess": 6217, "full": 125_049,
                                 "overflow": tb.STORAGE_CAP + 1})
        self.assertLessEqual(sizes["guess"], tb.STORAGE_CAP)


class Feedback(unittest.TestCase):
    """Receiver status depends on the whole frame, never on the key."""

    def test_truncation_and_corruption_are_key_independent(self):
        key_a, key_b = tb.vector_key(), secrets.token_bytes(24)
        frame = tb.build_frame(tb.vector_round_id(2), tb.vector_payload(2))
        first_a = tb.block_offsets(key_a)[0][0]
        cuts = [0, 5, tb.HEADER.size, tb.HEADER.size + first_a + 3, tb.HEADER.size + 60_000,
                tb.HEADER.size + tb.BROADCAST_BYTES, tb.FRAME_BYTES - 1]

        def outcomes(data):
            return {(o.status, o.carry)
                    for o in (tb.storage_phase(reader(data), 4096, "honest", k) for k in (key_a, key_b))} | \
                {(o.status, o.carry) for o in (tb.storage_phase(reader(data), 4096, s, None, key_b)
                                               for s in ("guess", "full"))}

        for cut in cuts:
            with self.subTest(cut=cut):
                self.assertEqual(outcomes(frame[:cut]), {("incomplete", b"")})
        inside = tb.HEADER.size + first_a + 10  # inside one of key_a's selected blocks
        outside = tb.HEADER.size + tb.BROADCAST_BYTES - 1  # past every 512-profile block
        for pos in (inside, outside, 0, 8, tb.FRAME_BYTES - 1):
            with self.subTest(flip=pos):
                bad = bytearray(frame)
                bad[pos] ^= 1
                self.assertEqual(outcomes(bytes(bad)), {("corrupt", b"")})
        self.assertEqual(outcomes(frame + b"\0"), {("corrupt", b"")})

    def test_drop_after_is_incomplete(self):
        frame = tb.build_frame(tb.vector_round_id(0), tb.vector_payload(0))
        out = tb.storage_phase(reader(frame), 4096, "honest", tb.vector_key(), drop_after=tb.FRAME_BYTES - 1)
        self.assertEqual(out.status, "incomplete")


class LedgerTests(unittest.TestCase):
    def test_ledger_survives_restart(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "alice.ledger"
            r, b, s = (secrets.token_bytes(n) for n in (16, 32, 32))
            first = tb.Ledger(path)
            self.assertIsNone(first.conflict(r, b, s))
            first.consume(r, b, s)
            first.close()  # the process exits (the kernel would release the lock)
            restarted = tb.Ledger(path)  # a new process reading the same file
            self.assertEqual(restarted.conflict(round_id=r), "round already consumed")
            self.assertEqual(restarted.conflict(payload_digest=b), "broadcast already used")
            self.assertEqual(restarted.conflict(seed_digest=s), "public seed already used")
            self.assertIsNone(restarted.conflict(*(secrets.token_bytes(n) for n in (16, 32, 32))))
            restarted.close()

    def test_single_writer(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "alice.ledger"
            owner = tb.Ledger(path)
            with self.assertRaises(tb.LedgerBusy):
                tb.Ledger(path)  # a second opener is refused while the first owns it
            owner.consume(*(secrets.token_bytes(n) for n in (16, 32, 32)))
            owner.close()
            after = tb.Ledger(path)  # restart succeeds after release, with the history
            self.assertEqual(len(after.rounds), 1)
            after.close()


class KeyFiles(unittest.TestCase):
    """Externally provisioned keys: whole entries, distinct one-use slots."""

    def test_loader(self):
        a, b = secrets.token_bytes(24), secrets.token_bytes(24)
        self.assertEqual(tb.load_keys(a + b, one_use_slots=2), [a, b])
        for bad in (b"", a[:23], a + b[:5]):
            with self.assertRaises(tb.KeyFileError):
                tb.load_keys(bad)
        with self.assertRaises(tb.KeyFileError):
            tb.load_keys(a, one_use_slots=2)  # too few slots
        with self.assertRaises(tb.KeyFileError) as cm:
            tb.load_keys(a + b + a, one_use_slots=3)
        self.assertIn("[0, 2]", str(cm.exception))
        self.assertNotIn(a.hex(), str(cm.exception))  # no key material in errors
        self.assertEqual(len(tb.load_keys(a + b + a, one_use_slots=2)), 3)  # only selected slots
        self.assertEqual(tb.load_keys(a + a), [a, a])  # reuse mode: one key, no distinctness rule
        self.assertEqual(tb.duplicate_slots([a, b, a, b, secrets.token_bytes(24)]), {0, 1, 2, 3})

    def test_coordinator_rejects_duplicate_slots_before_any_round(self):
        with tempfile.TemporaryDirectory() as d:
            a = secrets.token_bytes(24)
            keys = Path(d) / "keys"
            keys.write_bytes(a + a)
            proc = subprocess.run([sys.executable, str(SCRIPT), "coordinator", "--listen", "127.0.0.1:0",
                                   "--rounds", "2", "--disclose-key-file", str(keys), "--wait", "5"]
                                  + COORD_EXTRA, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("one-use key slots [0, 1] hold duplicate values", proc.stderr)
            self.assertNotIn("listening", proc.stderr)  # refused before opening anything

    def test_ledger_remembers_one_use_keys(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "bob.ledger"
            first = tb.Ledger(path)
            first.consume(*(secrets.token_bytes(n) for n in (16, 32, 32)), one_use_key=3)
            first.close()
            again = tb.Ledger(path)
            self.assertEqual(again.conflict(one_use_key=3), "one-use key already used")
            self.assertIsNone(again.conflict(one_use_key=4))
            again.close()


class Framing(unittest.TestCase):
    """Final results for a long reuse run exceed one message; they are batched."""

    def test_ten_thousand_final_rows(self):
        rows = {str(i): {"held_blocks": 48, "via_replay": False, "plaintext": tb.RECORD.hex()}
                for i in range(10_000)}
        a, b = socket.socketpair()
        sender, receiver = tb.Conn(a), tb.Conn(b)
        with self.assertRaises(ValueError):
            sender.send({"type": "FINAL", "rounds": rows})  # one message would be ~1.9 MB
        sizes = [len(json.dumps({"type": "FINAL_PART", "name": "r", "rounds": dict(part)},
                                separators=(",", ":"))) for part in tb.batches(list(rows.items()))]
        self.assertGreater(len(sizes), 1)
        self.assertLessEqual(max(sizes), tb.MAX_MESSAGE)
        got = {}
        t = threading.Thread(target=lambda: got.update(tb.recv_final(receiver)))
        t.start()
        tb.send_final(sender, "recorder-control", rows)
        t.join(timeout=30)
        self.assertEqual(got, rows)
        a.close()
        b.close()


class KeySchedule(unittest.TestCase):
    """The event-order check rejects a key disclosed before a commitment under it."""

    @staticmethod
    def events(order):
        return [{"seq": i, "event": e, "peer": "recorder-bounded", "round_index": r, "key_index": k}
                for i, (e, r, k) in enumerate(order)]

    def schedule_ok(self, order, key_indices, key_mode):
        reports = [{"round": "%032x" % i, "key_index": k, "mode": "live",
                    "commits": {"recorder-bounded": {"carried_bytes": 6217, "status": "committed"},
                                "alice": {"status": "aborted"}, "bob": {"status": "aborted"}},
                    "results": {"recorder-bounded": {"replay_probe": "none", "recovery": "untested"}},
                    "alice": None} for i, k in enumerate(key_indices)]
        checks = dict((n, ok) for n, ok, _ in tb.evaluate("x", reports, self.events(order), key_mode))
        return checks["no key reached the bounded recorder before its last storage commitment under that key"]

    def test_schedules(self):
        one_use = [("commit", 0, 0), ("disclose", 0, 0), ("commit", 1, 1), ("disclose", 1, 1)]
        self.assertTrue(self.schedule_ok(one_use, [0, 1], "one-use"))
        reuse = [("commit", 0, 0), ("commit", 1, 0), ("disclose", None, 0)]
        self.assertTrue(self.schedule_ok(reuse, [0, 0], "reuse"))
        # The original schedule: one key for the run, disclosed after every round.
        leaky = [("commit", 0, 0), ("disclose", 0, 0), ("commit", 1, 0), ("disclose", 1, 0)]
        self.assertFalse(self.schedule_ok(leaky, [0, 0], "reuse"))
        self.assertFalse(self.schedule_ok(leaky, [0, 0], "one-use"))


def run_testbed(*args):
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "report.json"
        proc = subprocess.run([sys.executable, str(SCRIPT), "run", *args, "--json", str(out)],
                              capture_output=True, text=True, timeout=300)
        report = json.loads(out.read_text()) if out.exists() else None
    return proc, report


class EndToEnd(unittest.TestCase):
    def assert_passes(self, *args):
        proc, report = run_testbed(*args)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertFalse([c for c in report["checks"] if c["ok"] is False])
        return report

    def test_live_rounds(self):
        report = self.assert_passes("--rounds", "3")
        self.assertEqual(report["key_mode"], "one-use")
        self.assertEqual([r["key_index"] for r in report["reports"]], [0, 1, 2])
        for r in report["reports"]:
            self.assertEqual(r["results"]["bob"]["plaintext"], tb.RECORD.hex())
            self.assertEqual(r["commits"]["alice"]["carried_bytes"], tb.HONEST_CARRY_BYTES)
            self.assertLessEqual(r["commits"]["recorder-bounded"]["carried_bytes"], tb.STORAGE_CAP)
            self.assertEqual(r["seed_source"], "fresh")
            self.assertEqual(r["results"]["recorder-bounded"]["replay_probe"], "none")
            self.assertEqual(r["results"]["recorder-bounded"]["recovery"], "after this round's commitment")
            self.assertNotIn("broadcast", r["alice"])  # the digest never goes on the wire
            self.assertEqual(r["broadcaster_retained_bytes"], 0)
        self.assertEqual(len({r["broadcast"] for r in report["reports"]}), 3)

    def assert_disclosed_after_commits(self, report):
        ev = report["events"]
        for d in (e for e in ev if e["event"] == "disclose" and e["peer"] == "recorder-bounded"):
            later = [c for c in ev if c["event"] == "commit" and c["peer"] == "recorder-bounded"
                     and c["key_index"] == d["key_index"] and c["seq"] > d["seq"]]
            self.assertEqual(later, [])

    def test_two_round_key_schedules(self):
        one_use = self.assert_passes("--rounds", "2", "--key-mode", "one-use")
        self.assert_disclosed_after_commits(one_use)
        discl = [e for e in one_use["events"] if e["event"] == "disclose" and e["peer"] == "recorder-bounded"]
        self.assertEqual([(e["round_index"], e["key_index"]) for e in discl], [(0, 0), (1, 1)])
        reuse = self.assert_passes("--rounds", "2", "--key-mode", "reuse")
        self.assert_disclosed_after_commits(reuse)
        ev = reuse["events"]
        last_commit = max(e["seq"] for e in ev if e["event"] == "commit")
        discl = [e for e in ev if e["event"] == "disclose"]
        self.assertTrue(discl and all(e["seq"] > last_commit for e in discl))
        for r in reuse["reports"]:
            self.assertEqual(r["key_index"], 0)
            self.assertEqual(r["results"]["recorder-control"]["plaintext"], tb.RECORD.hex())
            self.assertEqual(r["results"]["recorder-control"]["recovery"], "after the final commitment")

    def test_no_disclosure_is_reported_untested(self):
        report = self.assert_passes("--rounds", "1", "--no-disclose")
        untested = {c["name"] for c in report["checks"] if c["ok"] is None}
        self.assertEqual(untested, {"bounded recorder recovered no record after key disclosure",
                                    "full-recording control reconstructed the pad after key disclosure"})
        self.assertEqual(report["reports"][0]["results"]["recorder-bounded"]["replay_probe"], "none")

    def test_vectors_with_other_chunk_sizes(self):
        report = self.assert_passes("--vectors", "--rounds", "2", "--alice-chunk", "7",
                                    "--bob-chunk", "65536", "--send-chunk", "333")
        published = json.loads((HERE / "testbed_vectors.json").read_text())["vectors"]
        for r, v in zip(report["reports"], published):
            self.assertEqual(r["alice"]["ciphertext"], v["ciphertext"])
            self.assertEqual(r["broadcast"], v["broadcast_sha256"])

    def test_fault_scenarios_fail_closed(self):
        for scenario in ("early-seed", "wrong-round-seed", "double-seed", "truncate", "bob-loss",
                         "replay", "restart-alice", "replay-frame", "overflow"):
            with self.subTest(scenario=scenario):
                self.assert_passes("--scenario", scenario)

    def test_harness_leak_is_caught(self):
        proc, report = run_testbed("--scenario", "leak-replay")
        self.assertEqual(proc.returncode, 1)
        self.assertIn("HARNESS LEAK", proc.stdout)
        failed = [c["name"] for c in report["checks"] if c["ok"] is False]
        self.assertEqual(failed, ["replay probe after each deadline found no replayable broadcast",
                                  "bounded recorder recovered no record after key disclosure"])
        # The probe catches the leak even without key disclosure.
        proc, report = run_testbed("--scenario", "leak-replay", "--no-disclose")
        self.assertEqual(proc.returncode, 1)
        failed = [c["name"] for c in report["checks"] if c["ok"] is False]
        self.assertEqual(failed, ["replay probe after each deadline found no replayable broadcast"])

    @staticmethod
    def role_cmds(py, coord, d, key, control=True):
        roles = [py + ["broadcaster", "--coordinator", coord, "--bind", "127.0.0.1", "--advertise", "127.0.0.1"]]
        for name in ("alice", "bob"):
            roles.append(py + ["participant", "--role", name, "--coordinator", coord,
                               "--key-file", str(key), "--ledger", str(Path(d) / name)])
        roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-bounded", "--coordinator", coord])
        if control:
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-control",
                               "--strategy", "full", "--coordinator", coord])
        return roles

    def test_participants_refuse_duplicate_one_use_slots(self):
        """Without a key file at the coordinator, Alice and Bob enforce distinct one-use keys."""
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coord = f"127.0.0.1:{port}"
        with tempfile.TemporaryDirectory() as d:
            key = Path(d) / "k"
            a = secrets.token_bytes(24)
            key.write_bytes(a + a)  # two one-use slots, one value
            py = [sys.executable, str(SCRIPT)]
            out = Path(d) / "r.json"
            c = subprocess.Popen(py + ["coordinator", "--listen", coord, "--rounds", "2", "--wait", "60",
                                       "--no-control", "--json", str(out)] + COORD_EXTRA,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            procs = [subprocess.Popen(cmd) for cmd in self.role_cmds(py, coord, d, key, control=False)]
            c.communicate(timeout=300)
            for p in procs:
                p.wait(timeout=60)
            report = json.loads(out.read_text())
        for r in report["reports"]:
            for n in ("alice", "bob"):
                self.assertEqual(r["commits"][n]["reason"], "one-use key slot duplicates another slot")
            self.assertIsNone(r["alice"])
            self.assertIsNone(r["results"]["bob"]["plaintext"])

    def test_separately_started_roles(self):
        """The multi-host entry points, exercised on loopback."""
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coord = f"127.0.0.1:{port}"
        with tempfile.TemporaryDirectory() as d:
            key = Path(d) / "k"
            key.write_bytes(secrets.token_bytes(48))  # one-use: one key per round
            py = [sys.executable, str(SCRIPT)]
            c = subprocess.Popen(py + ["coordinator", "--listen", coord, "--rounds", "2",
                                       "--disclose-key-file", str(key), "--wait", "60"],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            roles = [py + ["broadcaster", "--coordinator", coord, "--bind", "127.0.0.1",
                           "--advertise", "127.0.0.1"]]
            for name in ("alice", "bob"):
                roles.append(py + ["participant", "--role", name, "--coordinator", coord,
                                   "--key-file", str(key), "--ledger", str(Path(d) / name)])
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-bounded",
                               "--coordinator", coord])
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-control",
                               "--strategy", "full", "--coordinator", coord])
            procs = [subprocess.Popen(cmd) for cmd in roles]
            out, err = c.communicate(timeout=300)
            for p in procs:
                p.wait(timeout=60)
        self.assertEqual(c.returncode, 0, out + err)
        self.assertIn("Bob recovered the fixed record in every round  (2/2 rounds)", out)


if __name__ == "__main__":
    unittest.main()
