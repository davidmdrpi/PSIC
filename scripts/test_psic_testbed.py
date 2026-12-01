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
import unittest
from pathlib import Path

import psic_testbed as tb
from stratified_extractor import PAD_512, extract_pad, sample_blocks

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "psic_testbed.py"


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
            restarted = tb.Ledger(path)  # a new process reading the same file
            self.assertEqual(restarted.conflict(round_id=r), "round already consumed")
            self.assertEqual(restarted.conflict(payload_digest=b), "broadcast already used")
            self.assertEqual(restarted.conflict(seed_digest=s), "public seed already used")
            self.assertIsNone(restarted.conflict(*(secrets.token_bytes(n) for n in (16, 32, 32))))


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
        self.assertTrue(all(c["ok"] for c in report["checks"]))
        return report

    def test_live_rounds(self):
        report = self.assert_passes("--rounds", "3")
        for r in report["reports"]:
            self.assertEqual(r["results"]["bob"]["plaintext"], tb.RECORD.hex())
            self.assertEqual(r["commits"]["alice"]["carried_bytes"], tb.HONEST_CARRY_BYTES)
            self.assertLessEqual(r["commits"]["recorder-bounded"]["carried_bytes"], tb.STORAGE_CAP)
            self.assertEqual(r["seed_source"], "fresh")
            self.assertEqual(r["broadcaster_retained_bytes"], 0)
        self.assertEqual(len({r["broadcast"] for r in report["reports"]}), 3)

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
        failed = [c["name"] for c in report["checks"] if not c["ok"]]
        self.assertEqual(failed, ["bounded recorder recovered no record (no replayable input)"])

    def test_separately_started_roles(self):
        """The multi-host entry points, exercised on loopback."""
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coord = f"127.0.0.1:{port}"
        with tempfile.TemporaryDirectory() as d:
            key = Path(d) / "k"
            key.write_bytes(secrets.token_bytes(24))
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
