"""Tests for the two-receiver PSIC testbed (scripts/psic_testbed.py).

Unit tests check the byte algorithm against the reference implementation and
the published vectors, the key-independence of receiver feedback, message and
datagram authentication, and the pad ledger. End-to-end tests run every role
as a separate process over UDP multicast and TCP, including a short
adversarial soak, and (as root, with iproute2) across network namespaces.
"""

import io
import json
import os
import random
import secrets
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch
from pathlib import Path

import psic_lan_report as lan
import psic_net as net
import psic_testbed as tb
from stratified_extractor import PAD_512, extract_pad, sample_blocks

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "psic_testbed.py"
COORD_EXTRA = ["--creds", "/dev/null"]  # coordinator needs a creds path; never read before key validation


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
        published = json.loads((HERE / "testbed_vectors_v3.json").read_text())
        self.assertEqual(len(published["vectors"]), 3)
        for v in published["vectors"]:
            self.assertEqual(v, tb.vector(v["index"]))

    def test_streaming_matches_reference_across_chunk_sizes(self):
        key, rid = tb.vector_key(), tb.vector_round_id(0)
        payload, seed = tb.vector_payload(0), tb.vector_seed(0)
        frame = tb.build_frame(rid, payload)
        ref = sample_blocks(key, lambda o, n: payload[o : o + n], profile=PAD_512)
        expected_ct = tb.vector(0)["ciphertext_sha256"]
        for chunk in (1, 7, 127, 128, 129, 1000, 1460, 4096, 65536, tb.FRAME_BYTES):
            with self.subTest(chunk=chunk):
                out = tb.storage_phase(reader(frame), chunk, "honest", key)
                self.assertEqual(out.status, "complete")
                carry = tb.parse_carry(out.carry)
                self.assertEqual(carry.data, ref)
                self.assertEqual((carry.round_id, carry.payload_digest), (rid, tb.sha256(payload)))
                pad = extract_pad(carry.data, seed, profile=tb.PROFILE)[:tb.RECORD_BYTES]
                self.assertEqual(tb.sha256(tb.xor(tb.RECORD, pad)).hex(), expected_ct)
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
        auth = secrets.token_bytes(32)
        frame = tb.build_frame(tb.vector_round_id(2), tb.vector_payload(2), auth)
        first_a = tb.block_offsets(key_a)[0][0]
        cuts = [0, 5, tb.HEADER.size, tb.HEADER.size + first_a + 3, tb.HEADER.size + 60_000,
                tb.HEADER.size + tb.BROADCAST_BYTES, tb.FRAME_BYTES - 1]

        def honest(data):
            return {(o.status, o.carry) for o in
                    (tb.storage_phase(reader(data), 4096, "honest", k, auth_key=auth) for k in (key_a, key_b))}

        def everyone(data):
            return honest(data) | {(o.status, o.carry) for o in
                                   (tb.storage_phase(reader(data), 4096, s, None, key_b) for s in ("guess", "full"))}

        self.assertEqual({st for st, _ in honest(frame)}, {"complete"})
        for cut in cuts:
            with self.subTest(cut=cut):
                self.assertEqual(everyone(frame[:cut]), {("incomplete", b"")})
        inside = tb.HEADER.size + first_a + 10  # inside one of key_a's selected blocks
        outside = tb.HEADER.size + tb.BROADCAST_BYTES - 1  # past every 512-profile block
        for pos in (inside, outside, 0, 8, tb.FRAME_PREFIX_BYTES - 1, tb.FRAME_BYTES - 1):
            with self.subTest(flip=pos):
                bad = bytearray(frame)
                bad[pos] ^= 1
                self.assertEqual(honest(bytes(bad)), {("corrupt", b"")})
        self.assertEqual(honest(frame + b"\0"), {("corrupt", b"")})
        # A frame authenticated under another key is rejected.
        forged = tb.build_frame(tb.vector_round_id(2), tb.vector_payload(2), secrets.token_bytes(32))
        self.assertEqual(honest(forged), {("corrupt", b"")})

    def test_drop_after_is_incomplete(self):
        frame = tb.build_frame(tb.vector_round_id(0), tb.vector_payload(0))
        out = tb.storage_phase(reader(frame), 4096, "honest", tb.vector_key(), drop_after=tb.FRAME_BYTES - 1)
        self.assertEqual(out.status, "incomplete")


class Datagrams(unittest.TestCase):
    """Multicast reception: authentication, reordering, gaps; status is key-independent."""

    def setUp(self):
        self.auth, self.rid = secrets.token_bytes(32), tb.vector_round_id(0)
        self.payload = tb.vector_payload(0)
        self.dgrams = net.make_datagrams(tb.PROFILE_ID, self.rid, self.payload, self.auth)
        self.ref = sample_blocks(tb.vector_key(), lambda o, n: self.payload[o : o + n], profile=PAD_512)

    def receive(self, dgrams, key=None, auth="default", **kw):
        it = iter(dgrams)
        auth = self.auth if auth == "default" else auth
        return tb.datagram_storage_phase(lambda timeout: next(it, None), self.rid, "honest",
                                         key or tb.vector_key(), auth_key=auth, window=0.2, idle=0.05, **kw)

    def test_in_order_reordered_and_duplicated(self):
        self.assertEqual(len(self.dgrams), tb.DATAGRAMS)
        rng = random.Random(3)
        shuffled = list(self.dgrams)
        for i in range(0, len(shuffled) - 4, 4):  # local reordering within the window
            block = shuffled[i : i + 4]
            rng.shuffle(block)
            shuffled[i : i + 4] = block
        for order in (self.dgrams, shuffled, [d for d in self.dgrams for _ in (0, 1)]):
            out = self.receive(order)
            self.assertEqual(out.status, "complete")
            self.assertEqual(tb.parse_carry(out.carry).data, self.ref)

    def test_bad_tags_foreign_rounds_and_gaps(self):
        tampered = list(self.dgrams)
        bad = bytearray(tampered[7])
        bad[50] ^= 1
        tampered[7] = bytes(bad)
        out = self.receive(tampered)
        self.assertEqual((out.status, out.stats["bad_tag"]), ("incomplete", 1))
        other = net.make_datagrams(tb.PROFILE_ID, secrets.token_bytes(16), self.payload, self.auth)
        out = self.receive(other[:5] + self.dgrams)
        self.assertEqual((out.status, out.stats["foreign"]), ("complete", 5))
        forged = net.make_datagrams(tb.PROFILE_ID, self.rid, self.payload, secrets.token_bytes(32))
        self.assertEqual(self.receive(forged).status, "incomplete")
        gap = self.dgrams[:3] + self.dgrams[4:]  # datagram 3 never arrives
        out = self.receive(gap, reorder_window=16)
        self.assertEqual((out.status, out.stats["gap_abort"]), ("incomplete", 1))
        self.assertLessEqual(out.stats["reorder_peak_bytes"], 17 * net.DG_PAYLOAD)

    def test_status_is_key_independent(self):
        cases = [self.dgrams[:50], self.dgrams[:3] + self.dgrams[4:], self.dgrams[:-1]]
        for dgrams in cases:
            statuses = {(o.status, o.carry) for o in
                        (self.receive(dgrams, key=k) for k in (tb.vector_key(), secrets.token_bytes(24)))}
            self.assertEqual(statuses, {("incomplete", b"")})

    def test_replay_probe_joins_mid_burst(self):
        """A leak repeats the broadcast; the probe may join halfway through a repetition."""
        stream = self.dgrams[50:] + self.dgrams + self.dgrams  # joined at datagram 50
        bounded = self.receive(stream, reorder_window=16)  # an honest receiver's window
        self.assertEqual((bounded.status, bounded.stats["gap_abort"]), ("incomplete", 1))
        it = iter(stream)
        probe = tb.probe_phase(lambda timeout: next(it, None), self.rid, 0.2)
        self.assertEqual(probe.status, "complete")
        self.assertEqual(tb.parse_carry(probe.carry).data, self.payload)

    def test_equivocation(self):
        other = net.make_datagrams(tb.PROFILE_ID, self.rid, bytes(len(self.payload)), self.auth)
        mixed = self.dgrams[:2] + [self.dgrams[3], other[3]] + [self.dgrams[2]] + self.dgrams[4:]
        self.assertEqual(self.receive(mixed).status, "corrupt")


class Authentication(unittest.TestCase):
    def test_record_tag_and_wire_limits(self):
        import record_mac as mac
        material = (17).to_bytes(16, "big") + (29).to_bytes(16, "big")
        seed = bytes(tb.SEED_BYTES)
        msg = dict(type="CIPHERTEXT", profile=3, round="11"*16, key_slot=7,
                   key_epoch="lab", key_mode="one-use", ciphertext="01"*64)
        msg["tag"] = mac.record_tag(material, msg, seed)
        self.assertTrue(mac.verifies(material, msg, seed))
        for field, value in dict(type="SEED", profile=2, round="12"*16, key_slot=8,
                                 key_epoch="lab2", key_mode="reuse", ciphertext="02"*64,
                                 tag="A"*32).items():
            self.assertFalse(mac.verifies(material, dict(msg, **{field: value}), seed), field)
        self.assertFalse(mac.verifies(material, msg, seed[:-1] + b"1"))
        self.assertFalse(mac.verifies(material, dict(msg, key_epoch="a"*256), seed))
        for offset in (0, 16):
            invalid = bytearray(material)
            invalid[offset:offset+16] = (2*mac.PRIME).to_bytes(16, "big")
            self.assertFalse(mac.verifies(invalid, msg, seed))
        self.assertEqual(mac.field_key((2*mac.PRIME-1).to_bytes(16, "big")), mac.PRIME-1)
        self.assertEqual(mac.field_key(mac.PRIME.to_bytes(16, "big")), 0)
        self.assertEqual(mac.MAX_DEGREE, 441)

    def test_vector_tag_against_direct_polynomial(self):
        import record_mac as mac
        v = json.loads((HERE / "testbed_vectors_v3.json").read_text())["vectors"][0]
        payload, seed = tb.vector_payload(0), tb.vector_seed(0)
        sample = sample_blocks(tb.vector_key(), lambda o, n: payload[o:o+n], profile=tb.PROFILE)
        pad = tb.derive_pad(sample, seed)
        data = (b"PSIC/record/alice-to-bob/v3" + bytes([3]) + tb.vector_round_id(0)
                + bytes(8) + bytes([1, 1]) + b"0" + seed + tb.xor(tb.RECORD, pad[:64]) + b"\x01")
        x = int.from_bytes(pad[64:80], "big") % mac.PRIME
        mask = int.from_bytes(pad[80:96], "big") % mac.PRIME
        digits = [int.from_bytes(data[i:i+15], "little") for i in range(0, len(data), 15)]
        expected = (mask + sum(a * pow(x, i+1, mac.PRIME) for i, a in enumerate(digits))) % mac.PRIME
        self.assertEqual(tb.sha256(expected.to_bytes(16, "big")).hex(), v["tag_sha256"])

    def test_seed_tags_bind_the_schedule(self):
        key = secrets.token_bytes(32)
        fields = dict(profile=3, round="11"*16, seed="22"*32,
                      key_slot=0, key_epoch="lab", key_mode="one-use")
        msg = net.seal(fields, key, "seed beacon->bob", net.SEED_FIELDS)
        self.assertTrue(net.opens(msg, key, "seed beacon->bob", net.SEED_FIELDS))
        self.assertFalse(net.opens(dict(msg, key_mode="reuse"), key, "seed beacon->bob", net.SEED_FIELDS))
        self.assertFalse(net.matches_schedule(msg, 0, "lab", "reuse"))

    def test_malformed_tags_are_rejected_not_raised(self):
        key = secrets.token_bytes(32)
        fields = dict(profile=3, round="11"*16, seed="22"*32, key_slot=0, key_epoch="lab", key_mode="one-use")
        msg = net.seal(fields, key, "seed beacon->bob", net.SEED_FIELDS)
        self.assertFalse(net.verify(bytes(32), "seed beacon->bob", {}, "\u00e9" * 32))  # the audit's reproduction
        for bad in tb.MALFORMED_TAGS + (msg["tag"].upper(), "\ud800" * 64, b"00" * 32):
            with self.subTest(tag=bad):
                self.assertFalse(net.verify(key, "seed beacon->bob", fields, bad))
                self.assertFalse(net.opens(dict(msg, tag=bad), key, "seed beacon->bob", net.SEED_FIELDS))
        for junk in (None, [], "SEED", 7):
            self.assertFalse(net.opens(junk, key, "seed beacon->bob", net.SEED_FIELDS))
        self.assertTrue(net.opens(msg, key, "seed beacon->bob", net.SEED_FIELDS))

    def test_role_credentials_are_exclusive_and_distinct(self):
        with tempfile.TemporaryDirectory() as d:
            path = net.keygen(d)["bob"]
            original = json.loads(path.read_text())
            for link in ("beacon-alice", "unrelated"):
                with self.subTest(link=link):
                    data = dict(original, keys=dict(original["keys"]))
                    data["keys"][link] = data["keys"]["broadcast"]
                    path.write_text(json.dumps(data))
                    with self.assertRaises(ValueError):
                        net.require_creds(path, "bob")

    def test_required_credentials(self):
        with tempfile.TemporaryDirectory() as d:
            paths = net.keygen(d)
            self.assertEqual(set(net.require_creds(paths["bob"], "bob")), {"broadcast", "beacon-bob"})
            with self.assertRaises(ValueError):
                net.require_creds(paths["alice"], "bob")  # another role's file
            data = json.loads(Path(paths["bob"]).read_text())
            del data["keys"]["broadcast"]
            Path(d, "nobcast.json").write_text(json.dumps(data))
            with self.assertRaises(ValueError) as cm:
                net.require_creds(Path(d, "nobcast.json"), "bob")
            self.assertIn("broadcast", str(cm.exception))
            data["keys"]["broadcast"] = "00" * 16  # 16 bytes
            Path(d, "short.json").write_text(json.dumps(data))
            with self.assertRaises(ValueError):
                net.require_creds(Path(d, "short.json"), "bob")
            # An honest participant with a credential gap refuses to start.
            proc = subprocess.run([sys.executable, str(SCRIPT), "participant", "--role", "bob",
                                   "--coordinator", "127.0.0.1:9", "--creds", str(Path(d, "nobcast.json")),
                                   "--key-file", "/dev/null", "--ledger", str(Path(d, "l"))],
                                  capture_output=True, text=True, timeout=60)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("lacks ['broadcast']", proc.stderr)

    def test_honest_storage_requires_broadcast_key(self):
        r, w = os.pipe()
        proc = subprocess.run([sys.executable, str(SCRIPT), "_storage", "--ready-fd", str(w), "--strategy", "honest",
                               "--transport", "multicast", "--group", f"{tb.DEFAULT_GROUP}:47999",
                               "--round", "00" * 16],
                              input=json.dumps({"key": secrets.token_hex(24), "auth": None}).encode(),
                              pass_fds=(w,), capture_output=True, timeout=60)
        os.close(w)
        os.close(r)
        self.assertEqual(proc.returncode, 5)
        self.assertIn(b"needs the broadcast credential", proc.stderr)

    def test_keygen_gives_each_role_only_its_keys(self):
        with tempfile.TemporaryDirectory() as d:
            paths = net.keygen(d)
            held = {role: set(net.load_creds(p)) for role, p in paths.items()}
            self.assertEqual(held, {"broadcaster": {"broadcast"},
                                    "coordinator": {"beacon-alice", "beacon-bob"},
                                    "alice": {"broadcast", "beacon-alice"},
                                    "bob": {"broadcast", "beacon-bob"}})
            for p in paths.values():
                self.assertEqual(stat.S_IMODE(os.stat(p).st_mode), 0o600)
            # The coordinator relays the ciphertext but cannot forge one.
            self.assertNotIn("alice-bob", held["coordinator"])


class SecretFiles(unittest.TestCase):
    """Credentials and sampling keys are private from the first byte and never written through."""

    @staticmethod
    def mode(p) -> int:
        return stat.S_IMODE(os.lstat(p).st_mode)

    def test_existing_permissive_files_are_refused_and_unchanged(self):
        with tempfile.TemporaryDirectory() as d:
            old = Path(d, "creds-alice.json")
            old.write_text("old")
            old.chmod(0o644)
            with self.assertRaises(FileExistsError):
                net.keygen(d)
            self.assertEqual((old.read_text(), self.mode(old)), ("old", 0o644))
            self.assertEqual(sorted(os.listdir(d)), ["creds-alice.json"])  # refused before writing anything
            keys = Path(d, "sampling.keys")
            keys.write_bytes(b"x")
            keys.chmod(0o644)
            with self.assertRaises(FileExistsError):
                net.write_secret(keys, bytes(48))
            self.assertEqual((keys.read_bytes(), self.mode(keys)), (b"x", 0o644))

    def test_symlinks_are_not_followed(self):
        with tempfile.TemporaryDirectory() as d:
            target = Path(d, "elsewhere")
            target.write_bytes(b"keep")
            target.chmod(0o644)
            link = Path(d, "sampling.keys")
            link.symlink_to(target)
            with self.assertRaises(FileExistsError):
                net.write_secret(link, bytes(48))
            dangling = Path(d, "dangling")
            dangling.symlink_to(Path(d, "missing"))
            with self.assertRaises(FileExistsError):
                net.write_secret(dangling, bytes(48))
            self.assertFalse(Path(d, "missing").exists())
            net.write_secret(link, bytes(48), replace=True)  # rotation replaces the link itself
            self.assertFalse(link.is_symlink())
            self.assertEqual((link.read_bytes(), self.mode(link)), (bytes(48), 0o600))
            self.assertEqual((target.read_bytes(), self.mode(target)), (b"keep", 0o644))

    def test_rotation_gives_fresh_private_files(self):
        with tempfile.TemporaryDirectory() as d:
            first = {r: p.read_bytes() for r, p in net.keygen(d).items()}
            for p in Path(d).iterdir():
                p.chmod(0o644)
            paths = net.keygen(d, replace=True)
            for role, p in paths.items():
                self.assertEqual(self.mode(p), 0o600)
                self.assertNotEqual(p.read_bytes(), first[role])
                net.require_creds(p, role)
            self.assertEqual(sorted(os.listdir(d)), sorted(p.name for p in paths.values()))

    def test_interrupted_rotation_keeps_the_old_file(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d, "sampling.keys")
            net.write_secret(path, b"old")
            real_write = os.write

            def fail_after_one_byte(fd, data):
                real_write(fd, bytes(data[:1]))
                raise OSError("disk full")

            with patch.object(net.os, "write", fail_after_one_byte), self.assertRaises(OSError):
                net.write_secret(path, bytes(48), replace=True)
            self.assertEqual((path.read_bytes(), self.mode(path)), (b"old", 0o600))
            self.assertEqual(os.listdir(d), ["sampling.keys"])  # no temporary file left behind
            with patch.object(net.os, "replace", side_effect=OSError("rename failed")), self.assertRaises(OSError):
                net.write_secret(path, bytes(48), replace=True)
            self.assertEqual((path.read_bytes(), os.listdir(d)), (b"old", ["sampling.keys"]))

    def test_keygen_command(self):
        with tempfile.TemporaryDirectory() as d:
            cmd = [sys.executable, str(SCRIPT), "keygen", "--out", d, "--keys", "2"]
            self.assertEqual(subprocess.run(cmd, capture_output=True, timeout=60).returncode, 0)
            keys = Path(d, "sampling.keys")
            first = keys.read_bytes()
            self.assertEqual((len(first), self.mode(keys)), (2 * tb.KEY_BYTES, 0o600))
            keys.chmod(0o644)
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("--rotate", proc.stderr)
            self.assertEqual((keys.read_bytes(), self.mode(keys)), (first, 0o644))
            proc = subprocess.run(cmd + ["--rotate"], capture_output=True, timeout=60)
            self.assertEqual(proc.returncode, 0)
            self.assertEqual(self.mode(keys), 0o600)
            self.assertNotEqual(keys.read_bytes(), first)
            for p in Path(d).iterdir():
                self.assertEqual(self.mode(p), 0o600, p.name)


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


class Journals(unittest.TestCase):
    def test_duplicate_events_fail_the_gate(self):
        reports = [{"results": {"bob": {"accepted": True}}, "alice_emissions": 1}]
        def run(journals):
            out = []
            tb.journal_checks(reports, journals, lambda n, ok, d="": out.append((n, ok, d)))
            return out
        good = {"alice": [{"event": "emit", "round": "r1"}], "bob": [{"event": "accept", "round": "r1"}]}
        self.assertTrue(all(ok for _, ok, _ in run(good)))
        twice = {"alice": good["alice"], "bob": good["bob"] * 2}  # e.g. before and after a restart
        result = run(twice)
        self.assertFalse(result[0][1])
        self.assertIn("DUPLICATES", result[0][2])
        self.assertFalse(result[1][1])  # and the journal disagrees with the one reported acceptance
        self.assertIsNone(run(None)[0][1])  # remote coordinator: untested, not passed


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


class TrialProvenance(unittest.TestCase):
    def test_untracked_files_and_missing_checkout(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(tb, "HERE", Path(directory)):
            with self.assertRaisesRegex(SystemExit, "Git checkout"):
                tb.trial_metadata(None)
            subprocess.run(["git", "init", "-q"], cwd=directory, check=True)
            subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                            "commit", "-qm", "fixture", "--allow-empty"], cwd=directory, check=True)
            self.assertFalse(tb.trial_metadata(None)["dirty_scripts"])
            Path(directory, "extra.txt").write_text("fixture")
            self.assertTrue(tb.trial_metadata(None)["dirty_scripts"])


class EndToEnd(unittest.TestCase):
    def assert_passes(self, *args):
        proc, report = run_testbed(*args)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertFalse([c for c in report["checks"] if c["ok"] is False])
        return report

    def test_live_rounds(self):
        report = self.assert_passes("--rounds", "3")
        self.assertEqual((report["key_mode"], report["transport"]), ("one-use", "multicast"))
        self.assertEqual([r["key_index"] for r in report["reports"]], [0, 1, 2])
        for r in report["reports"]:
            bob = r["results"]["bob"]
            self.assertEqual((bob["accepted"], bob["record_ok"]), (True, True))
            self.assertIsNone(bob["plaintext"])  # verdict only: no plaintext in telemetry by default
            self.assertEqual(r["alice"]["key_slot"], r["key_index"])  # slot bound into the ciphertext
            self.assertEqual(r["commits"]["alice"]["carried_bytes"], tb.HONEST_CARRY_BYTES)
            self.assertLessEqual(r["commits"]["recorder-bounded"]["carried_bytes"], tb.STORAGE_CAP)
            self.assertEqual(r["seed_source"], "fresh")
            self.assertEqual(r["results"]["recorder-bounded"]["replay_probe"], "none")
            self.assertEqual(r["results"]["recorder-bounded"]["recovery"], "after this round's commitment")
            self.assertNotIn("broadcast", r["alice"])  # the digest never goes on the wire
            self.assertEqual(r["broadcaster_retained_bytes"], 0)
        self.assertEqual(len({r["broadcast"] for r in report["reports"]}), 3)

    def test_tcp_transport(self):
        report = self.assert_passes("--rounds", "2", "--transport", "tcp")
        self.assertTrue(all(r["results"]["bob"]["record_ok"] for r in report["reports"]))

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
            self.assertTrue(r["results"]["recorder-control"]["record_ok"])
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
        published = json.loads((HERE / "testbed_vectors_v3.json").read_text())["vectors"]
        for r, v in zip(report["reports"], published):
            self.assertEqual(tb.sha256(bytes.fromhex(r["alice"]["ciphertext"])).hex(), v["ciphertext_sha256"])
            self.assertEqual(r["broadcast"], v["broadcast_sha256"])

    def test_fault_scenarios_fail_closed(self):
        for scenario in ("early-seed", "wrong-round-seed", "double-seed", "malformed-seed-tag", "truncate", "bob-loss",
                         "replay", "restart-alice", "restart-bob-reject", "replay-frame", "overflow", "slot-mismatch"):
            for transport in ("multicast", "tcp"):
                with self.subTest(scenario=scenario, transport=transport):
                    self.assert_passes("--scenario", scenario, "--transport", transport)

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

    def test_participants_refuse_duplicate_one_use_slots(self):
        """Without a key file at the coordinator, Alice and Bob enforce distinct one-use keys."""
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coord = f"127.0.0.1:{port}"
        group = f"{tb.DEFAULT_GROUP}:{random.randrange(41000, 49000)}"
        with tempfile.TemporaryDirectory() as d:
            py = [sys.executable, str(SCRIPT)]
            subprocess.run(py + ["keygen", "--out", d], check=True, capture_output=True)
            keys = Path(d) / "sampling.keys"
            a = secrets.token_bytes(24)
            keys.write_bytes(a + a)  # two one-use slots, one value
            out = Path(d) / "r.json"
            c = subprocess.Popen(py + ["coordinator", "--listen", coord, "--rounds", "2", "--group", group,
                                       "--creds", str(Path(d) / "creds-coordinator.json"), "--no-control",
                                       "--wait", "60", "--json", str(out)],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            roles = [py + ["broadcaster", "--coordinator", coord, "--creds", str(Path(d) / "creds-broadcaster.json")]]
            for name in ("alice", "bob"):
                roles.append(py + ["participant", "--role", name, "--coordinator", coord,
                                   "--creds", str(Path(d) / f"creds-{name}.json"),
                                   "--key-file", str(keys), "--ledger", str(Path(d) / name)])
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-bounded",
                               "--coordinator", coord])
            procs = [subprocess.Popen(cmd) for cmd in roles]
            c.communicate(timeout=300)
            for p in procs:
                p.wait(timeout=60)
            report = json.loads(out.read_text())
        for r in report["reports"]:
            for n in ("alice", "bob"):
                self.assertEqual(r["commits"][n]["reason"], "one-use key slot duplicates another slot")
            self.assertIsNone(r["alice"])
            self.assertFalse(r["results"]["bob"]["accepted"])

    def test_bad_slot_only_aborts_one_round(self):
        for transport in ("multicast", "tcp"):
            with self.subTest(transport=transport):
                report = self.assert_passes("--scenario", "invalid-slot", "--transport", transport)
                first, second = (r["results"]["bob"] for r in report["reports"])
                self.assertEqual(first["reason"], "invalid sampling-key slot")
                self.assertFalse(first["accepted"])
                self.assertTrue(second["record_ok"])
                self.assertEqual(first["pid"], second["pid"])

    def test_separately_started_roles(self):
        """The multi-host entry points with per-role credentials, exercised on loopback."""
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        coord = f"127.0.0.1:{port}"
        group = f"{tb.DEFAULT_GROUP}:{random.randrange(41000, 49000)}"
        with tempfile.TemporaryDirectory() as d:
            py = [sys.executable, str(SCRIPT)]
            subprocess.run(py + ["keygen", "--out", d, "--keys", "2"], check=True, capture_output=True)
            keys = str(Path(d) / "sampling.keys")
            c = subprocess.Popen(py + ["coordinator", "--listen", coord, "--rounds", "2", "--group", group,
                                       "--creds", str(Path(d) / "creds-coordinator.json"),
                                       "--trial-metadata", "--json", str(Path(d) / "run.json"),
                                       "--disclose-key-file", keys, "--wait", "60"],
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            roles = [py + ["broadcaster", "--coordinator", coord, "--creds",
                           str(Path(d) / "creds-broadcaster.json")]]
            for name in ("alice", "bob"):
                roles.append(py + ["participant", "--role", name, "--coordinator", coord,
                                   "--creds", str(Path(d) / f"creds-{name}.json"),
                                   "--key-file", keys, "--ledger", str(Path(d) / name)])
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-bounded",
                               "--coordinator", coord])
            roles.append(py + ["participant", "--role", "recorder", "--name", "recorder-control",
                               "--strategy", "full", "--coordinator", coord])
            procs = [subprocess.Popen(cmd + ["--trial-metadata"]) for cmd in roles]
            out, err = c.communicate(timeout=300)
            for p in procs:
                p.wait(timeout=60)
            self.assertEqual(c.returncode, 0, out + err)
            evidence = json.loads(Path(d, "run.json").read_text())
            journals = {role: tb.read_journal(Path(d, f"{role}.events")) for role in ("alice", "bob")}
            summary = lan.build_report(evidence, journals, "rehearsal")
            self.assertTrue(summary["passed"], summary["checks"])
            self.assertIsNone(evidence["reports"][0]["seed_ms_after_last_child_exit"])
            self.assertFalse(lan.build_report(evidence, journals, "physical-lan")["passed"])
            journals["bob"][0]["seed"] = "00" * 32
            self.assertFalse(lan.build_report(evidence, journals, "rehearsal")["checks"]["bob_journal"])
        self.assertIn("Bob recovered the fixed record in every round  (2/2 rounds)", out)

    def test_short_soak(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "soak.json"
            proc = subprocess.run([sys.executable, str(SCRIPT), "soak", "--rounds", "60", "--fault-rate", "0.8",
                                   "--kill-rate", "0.15", "--fault-seed", "7", "--json", str(out)],
                                  capture_output=True, text=True, timeout=600)
            report = json.loads(out.read_text())
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        summary = report["summary"]
        self.assertFalse([c for c in report["checks"] if c["ok"] is False])
        self.assertGreater(summary["delivered"], 0)
        self.assertGreater(summary["aborted"], 0)
        self.assertGreater(summary["kills"], 0)
        self.assertLessEqual(summary["honest_protocol_state_bytes"]["reorder_buffer_peak"], 17 * net.DG_PAYLOAD)
        names = {c["name"]: c for c in report["checks"]}
        control = names["full-recording control reconstructed the record in every eligible round"]
        self.assertTrue(control["ok"])
        self.assertRegex(control["detail"], r"^[1-9]\d*/[1-9]\d* eligible")
        self.assertTrue(names["journaled events: no round has two emissions or two acceptances (across restarts)"]["ok"])
        self.assertTrue(any(r.get("open_slots") for r in report["reports"]))  # slot faults were exercised

        # Losing the control must fail the check without shrinking its denominator.
        rows = report["reports"]
        eligible = next(r for r in rows if r["alice"] and r["alice"]["key_slot"] == r["key_index"])
        del eligible["commits"]["recorder-control"]
        _, checks = tb.soak_summary(rows, [], "one-use", verify_control=True)
        result = next(ok for name, ok, _ in checks if name == control["name"])
        self.assertIs(result, False)


@unittest.skipUnless(hasattr(os, "geteuid") and os.geteuid() == 0 and shutil.which("ip"),
                     "needs root and iproute2 (network namespaces)")
class NamespaceLab(unittest.TestCase):
    def test_roles_on_separate_network_stacks(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "netns.json"
            proc = subprocess.run(["bash", str(HERE / "netns_lab.sh"), "2"], capture_output=True, text=True,
                                  timeout=300, env=dict(os.environ, PSIC_NETNS_JSON=str(out)))
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            report = json.loads(out.read_text())
        self.assertTrue(all(r["results"]["bob"]["record_ok"] for r in report["reports"]))
        self.assertIn("alice 10.77.0.3, bob 10.77.0.4", proc.stdout)

    def test_concurrent_runs_do_not_collide(self):
        procs = [subprocess.Popen(["bash", str(HERE / "netns_lab.sh"), "1"], stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) for _ in range(2)]
        outs = [p.communicate(timeout=300)[0] for p in procs]
        self.assertEqual([p.returncode for p in procs], [0, 0], outs)
        runs = {line.split()[1] for o in outs for line in o.splitlines() if line.startswith("run ")}
        self.assertEqual(len(runs), 2)
        listed = subprocess.run(["ip", "netns", "list"], capture_output=True, text=True).stdout
        self.assertFalse([r for r in runs if f"psic-{r}-" in listed])  # each cleaned up only its own

if __name__ == "__main__":
    unittest.main()
