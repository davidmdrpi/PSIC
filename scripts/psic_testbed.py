#!/usr/bin/env python3
"""Two-receiver PSIC testbed for the 192-bit-key -> 512-bit-pad profile.

One command runs a live round end to end over TCP, with every role in its own
OS process:

    python3 scripts/psic_testbed.py run

Roles
-----
* **broadcaster**: sends one frame per round, a 125,000-byte broadcast with
  a header and checksum, identically to every subscriber. It never reads
  from a subscriber connection.
* **alice** and **bob**: share a 24-byte sampling key. Each keeps only its
  48 selected blocks (6,144 bytes) while the frame streams past. The network
  carries no request that depends on the key.
* **recorder** (bounded): the adversary. It carries at most 6,250 bytes
  (50,000 bits, the proved storage bound) across the storage deadline,
  metadata included. A second, unbounded recorder keeps the whole frame. It is
  the **control**: after a test-only key disclosure it must reconstruct the
  pad, which shows the storage bound is what protects the record.
* **coordinator**: the harness. It closes the storage phase, has the
  recorders probe for a replay of the broadcast, *then* draws the independent
  public seed and releases it, and relays Alice's ciphertext. In tests it
  discloses keys to the recorders: per round for independent one-use trials
  (``--key-mode one-use``), or once, after the final commitment, for key
  reuse (``--key-mode reuse``). Recorders never receive the broadcast digest.

Storage accounting is structural. Each receiver runs its storage phase in a
child process. The only output of that process is its stdout, the
**carry**, and the process has exited before the seed is drawn. The parent
process (the *gate*) counts the carry bytes, enforces the recorder's cap, and
is the only code that ever sees the seed.

The security statements are the Lean theorems `StratifiedKey512.stratified_bsm`
(one use, advantage at most 2^-128 against 50,000 bits of classical storage)
and `StratifiedKey512.stratified_reuse` (T rounds, T * 2^-128). This program tests the byte algorithm, the round discipline and the
failure behaviour; it proves nothing. See docs/TESTBED.md.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import hmac
import json
import os
import secrets
import select
import socket
import struct
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from stratified_extractor import PAD_512, extract_pad, sample_blocks  # noqa: E402

# --------------------------------------------------------------------------
# Profile and wire constants
# --------------------------------------------------------------------------

PROFILE = PAD_512
PROFILE_ID = 2
KEY_BYTES = 24  # 48 rows x 4 bits = 192 bits
BROADCAST_BYTES = 125_000  # 1,000,000 bits
SAMPLE_BYTES = PROFILE.sample_bytes  # 6,144
SEED_BYTES = (PROFILE.seed_bits + 7) // 8  # 6,208 (49,663 bits)
PAD_BYTES = PROFILE.output_bytes  # 64
STORAGE_CAP = 6_250  # 50,000 bits
RECORD = b"PSIC testbed record v1 | 192-bit key -> 512-bit pad | used once."
assert len(RECORD) == PAD_BYTES

MAGIC = b"PSICBC01"
ROUND_ID_BYTES = 16
DIGEST_BYTES = 32
HEADER = struct.Struct(">8sB16sI")  # magic, profile, round id, payload length
FRAME_BYTES = HEADER.size + BROADCAST_BYTES + DIGEST_BYTES  # 125,061

# Carry layout: tag (1) | round id (16) | SHA-256 of the broadcast (32) | body
TAGS = {"honest": 1, "guess": 2, "full": 3, "overflow": 4}
TAG_NAMES = {v: k for k, v in TAGS.items()}
META_BYTES = 1 + ROUND_ID_BYTES + DIGEST_BYTES  # 49
HONEST_CARRY_BYTES = META_BYTES + SAMPLE_BYTES  # 6,193

ROLES = ("alice", "bob", "recorder-bounded", "recorder-control")
TIMEOUT = 120.0


def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def xor(a: bytes, b: bytes) -> bytes:
    if len(a) != len(b):
        raise ValueError("length mismatch")
    return bytes(x ^ y for x, y in zip(a, b))


def parse_addr(text: str) -> tuple[str, int]:
    host, _, port = text.rpartition(":")
    return host or "127.0.0.1", int(port)


# --------------------------------------------------------------------------
# Byte algorithm (delegates to the reference implementation)
# --------------------------------------------------------------------------


def block_offsets(key: bytes) -> list[tuple[int, int]]:
    """Broadcast byte ranges selected by `key`, in stream order (reference code)."""
    reads: list[tuple[int, int]] = []

    def record(offset: int, length: int) -> bytes:
        reads.append((offset, length))
        return bytes(length)

    sample_blocks(key, record, profile=PROFILE)
    return reads


def derive_pad(sample: bytes, seed: bytes) -> bytes:
    return extract_pad(sample, seed, profile=PROFILE)


def build_frame(round_id: bytes, payload: bytes) -> bytes:
    header = HEADER.pack(MAGIC, PROFILE_ID, round_id, len(payload))
    return header + payload + sha256(header + payload)


# Deterministic test vectors. Not secure: anyone can regenerate these frames.
VECTOR_LABEL = b"PSIC testbed v1"


def _shake(label: bytes, n: int) -> bytes:
    return hashlib.shake_256(VECTOR_LABEL + b" | " + label).digest(n)


def vector_key() -> bytes:
    return _shake(b"sampling key", KEY_BYTES)


def vector_round_id(i: int) -> bytes:
    return _shake(b"round id %d" % i, ROUND_ID_BYTES)


def vector_payload(i: int) -> bytes:
    return _shake(b"broadcast %d" % i, BROADCAST_BYTES)


def vector_seed(i: int) -> bytes:
    return _shake(b"public seed %d" % i, SEED_BYTES)


def vector(i: int) -> dict:
    """Published test vector `i` (see scripts/testbed_vectors.json)."""
    key, payload, seed = vector_key(), vector_payload(i), vector_seed(i)
    offsets = block_offsets(key)
    sample = sample_blocks(key, lambda o, n: payload[o : o + n], profile=PROFILE)
    pad = derive_pad(sample, seed)
    return {
        "index": i,
        "round_id": vector_round_id(i).hex(),
        "key": key.hex(),
        "broadcast_sha256": sha256(payload).hex(),
        "frame_sha256": sha256(build_frame(vector_round_id(i), payload)).hex(),
        "block_offsets": [o for o, _ in offsets],
        "sample_sha256": sha256(sample).hex(),
        "seed_sha256": sha256(seed).hex(),
        "pad": pad.hex(),
        "record": RECORD.hex(),
        "ciphertext": xor(RECORD, pad).hex(),
    }


# --------------------------------------------------------------------------
# Storage phase: stream the frame, keep only what the strategy selects
# --------------------------------------------------------------------------


@dataclass
class StorageOutcome:
    status: str  # "complete" | "incomplete" | "corrupt"
    carry: bytes = b""


def strategy_ranges(strategy: str, key: bytes | None, guess: bytes | None) -> list[tuple[int, int]]:
    if strategy == "honest":
        if key is None or len(key) != KEY_BYTES:
            raise ValueError("the honest strategy needs the 24-byte sampling key")
        return block_offsets(key)
    if strategy == "guess":
        if guess is None or len(guess) != KEY_BYTES:
            raise ValueError("the guess strategy needs a 24-byte guessed key")
        return block_offsets(guess)
    if strategy in ("full", "overflow"):
        return [(0, BROADCAST_BYTES)]
    raise ValueError(f"unknown strategy {strategy!r}")


def storage_phase(
    read: Callable[[int], bytes],
    chunk: int,
    strategy: str,
    key: bytes | None = None,
    guess: bytes | None = None,
    drop_after: int | None = None,
) -> StorageOutcome:
    """Consume one frame with forward-only reads of at most `chunk` bytes.

    The status depends only on the whole frame (length, header, checksum),
    never on which bytes the strategy keeps, so it reveals no block positions.
    """
    dests = []
    total = 0
    for off, n in strategy_ranges(strategy, key, guess):
        dests.append((off, n, total))
        total += n
    kept = bytearray(total)
    frame_hash, payload_hash = hashlib.sha256(), hashlib.sha256()
    header, trailer = bytearray(), bytearray()
    pos = extra = idx = 0
    p0, p1 = HEADER.size, HEADER.size + BROADCAST_BYTES
    while True:
        want = chunk if drop_after is None else min(chunk, drop_after - pos)
        if want <= 0:
            break
        data = read(want)
        if not data:
            break
        view = memoryview(data)
        i = 0
        while i < len(data):
            if pos < p0:
                take = min(p0 - pos, len(data) - i)
                seg = view[i : i + take]
                header += seg
                frame_hash.update(seg)
            elif pos < p1:
                take = min(p1 - pos, len(data) - i)
                seg = view[i : i + take]
                frame_hash.update(seg)
                payload_hash.update(seg)
                start, end = pos - p0, pos - p0 + take
                while idx < len(dests) and dests[idx][0] + dests[idx][1] <= start:
                    idx += 1
                j = idx
                while j < len(dests) and dests[j][0] < end:
                    off, n, dst = dests[j]
                    lo, hi = max(off, start), min(off + n, end)
                    if lo < hi:
                        kept[dst + lo - off : dst + hi - off] = seg[lo - start : hi - start]
                    j += 1
            elif pos < FRAME_BYTES:
                take = min(FRAME_BYTES - pos, len(data) - i)
                trailer += view[i : i + take]
            else:
                take = len(data) - i
                extra += take
            pos += take
            i += take
    if pos < FRAME_BYTES:
        return StorageOutcome("incomplete")
    magic, profile_id, round_id, length = HEADER.unpack(bytes(header))
    if (
        extra
        or magic != MAGIC
        or profile_id != PROFILE_ID
        or length != BROADCAST_BYTES
        or not hmac.compare_digest(bytes(trailer), frame_hash.digest())
    ):
        return StorageOutcome("corrupt")
    meta = bytes([TAGS[strategy]]) + round_id + payload_hash.digest()
    if strategy == "guess":
        body = guess + bytes(kept)
    elif strategy == "overflow":  # test-only: deliberately one byte over the cap
        body = bytes(kept[: STORAGE_CAP + 1 - META_BYTES])
    else:
        body = bytes(kept)
    return StorageOutcome("complete", meta + body)


@dataclass
class Carry:
    strategy: str
    round_id: bytes
    payload_digest: bytes
    guess: bytes | None
    data: bytes

    def composition(self) -> dict[str, int]:
        comp = {"strategy tag": 1, "round id": ROUND_ID_BYTES, "broadcast digest": DIGEST_BYTES}
        if self.strategy == "honest":
            comp["selected blocks"] = len(self.data)
        elif self.strategy == "guess":
            comp["guessed key"] = KEY_BYTES
            comp["blocks for guessed key"] = len(self.data)
        elif self.strategy == "full":
            comp["entire broadcast"] = len(self.data)
        else:
            comp["broadcast prefix"] = len(self.data)
        return comp


def parse_carry(blob: bytes) -> Carry:
    strategy = TAG_NAMES[blob[0]]
    rid, digest, rest = blob[1:17], blob[17:49], blob[49:]
    guess = None
    if strategy == "guess":
        guess, rest = rest[:KEY_BYTES], rest[KEY_BYTES:]
    return Carry(strategy, rid, digest, guess, rest)


def sample_from_carry(carry: Carry, key: bytes) -> tuple[int, bytes | None]:
    """(selected blocks held, sample if all 48 are held) after key disclosure."""
    offsets = block_offsets(key)
    if carry.strategy == "honest":
        return len(offsets), carry.data
    if carry.strategy == "full":
        return len(offsets), b"".join(carry.data[o : o + n] for o, n in offsets)
    if carry.strategy == "guess":
        held = len(set(offsets) & set(block_offsets(carry.guess)))
        return held, (carry.data if held == len(offsets) else None)
    return 0, None


# --------------------------------------------------------------------------
# Pad ledger: write-ahead record of consumed rounds, broadcasts and seeds
# --------------------------------------------------------------------------


class KeyFileError(ValueError):
    pass


def duplicate_slots(keys: list[bytes]) -> set[int]:
    """Indices of key slots whose value also appears in another slot."""
    seen: dict[bytes, int] = {}
    dupes: set[int] = set()
    for i, k in enumerate(keys):
        if k in seen:
            dupes.update((seen[k], i))
        else:
            seen[k] = i
    return dupes


def load_keys(data: bytes, one_use_slots: int | None = None) -> list[bytes]:
    """Parse a sampling-key file: whole 24-byte entries only.

    With `one_use_slots=n`, the first n entries are the keys of n one-use
    rounds and must be pairwise distinct: two slots holding the same key would
    pass an index-based schedule check while reusing a disclosed key. Errors
    name slot indices, never key material.
    """
    if not data or len(data) % KEY_BYTES:
        raise KeyFileError(f"the key file must hold whole {KEY_BYTES}-byte entries "
                           f"({len(data)} bytes is not a positive multiple)")
    keys = [data[i : i + KEY_BYTES] for i in range(0, len(data), KEY_BYTES)]
    if one_use_slots is not None:
        if one_use_slots > len(keys):
            raise KeyFileError(f"{one_use_slots} one-use rounds need {one_use_slots} keys; "
                               f"the file holds {len(keys)}")
        dupes = duplicate_slots(keys[:one_use_slots])
        if dupes:
            raise KeyFileError(f"one-use key slots {sorted(dupes)[:8]} hold duplicate values")
    return keys


class LedgerBusy(RuntimeError):
    pass


class Ledger:
    """Append-only, fsync'd. A round, broadcast or seed is never used twice.

    Alice appends *before* emitting a ciphertext, so a crash between the two
    loses the round (fail closed) instead of allowing a second use of the pad.
    Bob appends before releasing a plaintext, so a replayed ciphertext is
    never accepted twice. Only public digests are stored, never the sample.

    One process owns a ledger: an exclusive lock on `<ledger>.lock` is held for
    the owner's lifetime (the kernel releases it when the process exits), so
    two processes can never both pass `conflict()` on stale state and emit.
    """

    def __init__(self, path: str | Path):
        self.path = Path(path)
        self._lock = open(f"{self.path}.lock", "a+")
        try:
            fcntl.flock(self._lock.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            self._lock.close()
            raise LedgerBusy(f"{self.path} is owned by another process") from None
        self.rounds: set[str] = set()
        self.payloads: set[str] = set()
        self.seeds: set[str] = set()
        self.one_use_keys: set[int] = set()
        if self.path.exists():
            for line in self.path.read_text().splitlines():
                if line.strip():
                    entry = json.loads(line)
                    self.rounds.add(entry["round"])
                    self.payloads.add(entry["broadcast"])
                    self.seeds.add(entry["seed"])
                    if entry.get("one_use_key") is not None:
                        self.one_use_keys.add(entry["one_use_key"])

    def close(self) -> None:
        if self._lock is not None:
            fcntl.flock(self._lock.fileno(), fcntl.LOCK_UN)
            self._lock.close()
            self._lock = None

    def conflict(self, round_id=None, payload_digest=None, seed_digest=None,
                 one_use_key: int | None = None) -> str | None:
        if one_use_key is not None and one_use_key in self.one_use_keys:
            return "one-use key already used"
        if round_id is not None and round_id.hex() in self.rounds:
            return "round already consumed"
        if payload_digest is not None and payload_digest.hex() in self.payloads:
            return "broadcast already used"
        if seed_digest is not None and seed_digest.hex() in self.seeds:
            return "public seed already used"
        return None

    def consume(self, round_id: bytes, payload_digest: bytes, seed_digest: bytes,
                one_use_key: int | None = None) -> None:
        entry = {"round": round_id.hex(), "broadcast": payload_digest.hex(), "seed": seed_digest.hex(),
                 "one_use_key": one_use_key}
        new = not self.path.exists()
        with open(self.path, "a") as f:
            f.write(json.dumps(entry) + "\n")
            f.flush()
            os.fsync(f.fileno())
        if new:
            dir_fd = os.open(self.path.parent, os.O_RDONLY)
            try:
                os.fsync(dir_fd)
            finally:
                os.close(dir_fd)
        self.rounds.add(entry["round"])
        self.payloads.add(entry["broadcast"])
        self.seeds.add(entry["seed"])
        if one_use_key is not None:
            self.one_use_keys.add(one_use_key)


# --------------------------------------------------------------------------
# Control channel: length-prefixed JSON over TCP
# --------------------------------------------------------------------------

MAX_MESSAGE = 1 << 20


class Conn:
    def __init__(self, sock: socket.socket):
        self.sock = sock
        self.buf = bytearray()

    def send(self, msg: dict) -> None:
        data = json.dumps(msg, separators=(",", ":")).encode()
        if len(data) > MAX_MESSAGE:  # fail at the sender, not as a peer-side disconnect
            raise ValueError(f"control message of {len(data):,} bytes exceeds {MAX_MESSAGE:,}")
        self.sock.sendall(struct.pack(">I", len(data)) + data)

    def buffered(self) -> bool:
        if len(self.buf) < 4:
            return False
        return len(self.buf) >= 4 + struct.unpack(">I", self.buf[:4])[0]

    def recv(self, timeout: float | None = TIMEOUT) -> dict:
        self.sock.settimeout(timeout)
        while not self.buffered():
            chunk = self.sock.recv(1 << 16)
            if not chunk:
                raise ConnectionError("peer closed the control connection")
            self.buf += chunk
            if len(self.buf) >= 4 and struct.unpack(">I", self.buf[:4])[0] > MAX_MESSAGE:
                raise ConnectionError("oversized control message")
        n = struct.unpack(">I", self.buf[:4])[0]
        data = bytes(self.buf[4 : 4 + n])
        del self.buf[: 4 + n]
        return json.loads(data)

    def close(self) -> None:
        try:
            self.sock.close()
        except OSError:
            pass


def batches(items: list, limit: int = MAX_MESSAGE // 2):
    """Split `items` so each batch serializes to at most about `limit` bytes."""
    batch, size = [], 64
    for item in items:
        n = len(json.dumps(item, separators=(",", ":"))) + 1
        if batch and size + n > limit:
            yield batch
            batch, size = [], 64
        batch.append(item)
        size += n
    if batch:
        yield batch


def send_final(ctrl: Conn, name: str, rows: dict[str, dict]) -> None:
    """Stream a recorder's final results in bounded parts, then an end marker."""
    items = list(rows.items())
    for part in batches(items):
        ctrl.send({"type": "FINAL_PART", "name": name, "rounds": dict(part)})
    ctrl.send({"type": "FINAL_END", "name": name, "count": len(items)})


def recv_final(conn: Conn) -> dict[str, dict]:
    rounds: dict[str, dict] = {}
    while True:
        m = conn.recv()
        if m["type"] == "FINAL_END":
            if m["count"] != len(rounds):
                raise ConnectionError(f"final results: expected {m['count']}, got {len(rounds)}")
            return rounds
        if m["type"] != "FINAL_PART":
            raise ConnectionError(f"unexpected {m['type']} during final results")
        rounds.update(m["rounds"])


def connect(addr: str) -> Conn:
    deadline = time.monotonic() + 30
    while True:
        try:
            return Conn(socket.create_connection(parse_addr(addr), timeout=10))
        except OSError:
            if time.monotonic() > deadline:
                raise
            time.sleep(0.05)


# --------------------------------------------------------------------------
# Storage-phase child process and its gate
# --------------------------------------------------------------------------


def storage_main(args) -> int:
    """Child: read one frame, write the carry to stdout, exit. Nothing else leaves."""
    key = sys.stdin.buffer.read() or None
    guess = secrets.token_bytes(KEY_BYTES) if args.strategy == "guess" else None
    try:
        sock = socket.create_connection(parse_addr(args.broadcast), timeout=30)
    except OSError:
        return 3
    sock.shutdown(socket.SHUT_WR)  # one-way: a subscriber never sends
    sock.settimeout(args.read_timeout)

    def read(n: int) -> bytes:
        try:
            return sock.recv(n)
        except OSError:
            return b""

    out = storage_phase(read, args.chunk, args.strategy, key, guess, args.drop_after)
    sock.close()
    if out.status == "complete":
        sys.stdout.buffer.write(out.carry)
        sys.stdout.buffer.flush()
        return 0
    return 3 if out.status == "incomplete" else 4


def gate(ctrl: Conn, addr: str, strategy: str, chunk: int, key: bytes | None,
         cap: int | None, drop_after: int | None) -> tuple[str, bytes, dict | None, float]:
    """Run the storage phase in a child.

    Returns (status, carry, early message, wall-clock time the child was reaped).

    Any control message that arrives while the child runs ends the round: the
    seed (or anything else) must not reach a participant whose storage phase is
    still open.
    """
    cmd = [sys.executable, str(Path(__file__).resolve()), "_storage", "--broadcast", addr,
           "--strategy", strategy, "--chunk", str(chunk)]
    if drop_after is not None:
        cmd += ["--drop-after", str(drop_after)]
    child = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    child.stdin.write(key or b"")
    child.stdin.close()
    out = bytearray()
    fd = child.stdout.fileno()
    deadline = time.monotonic() + TIMEOUT
    over = False
    try:
        while True:
            if ctrl.buffered():
                early = ctrl.recv()
                child.kill()
                child.wait()
                return "aborted", b"", early, time.time()
            r, _, _ = select.select([fd, ctrl.sock], [], [], max(0.0, deadline - time.monotonic()))
            if not r:
                child.kill()
                child.wait()
                return "timeout", b"", None, time.time()
            if ctrl.sock in r:
                early = ctrl.recv()
                child.kill()
                child.wait()
                return "aborted", b"", early, time.time()
            data = os.read(fd, 1 << 16)
            if not data:
                break
            if cap is not None and len(out) + len(data) > cap:
                over = True
                child.kill()
                break
            out += data
    finally:
        child.stdout.close()
    rc = child.wait()
    closed = time.time()
    if over:
        return "over-budget", b"", None, closed
    status = {0: "complete", 3: "incomplete", 4: "corrupt"}.get(rc, "failed")
    return status, (bytes(out) if status == "complete" else b""), None, closed


# --------------------------------------------------------------------------
# Participants
# --------------------------------------------------------------------------

ABORT_REASONS = {
    "incomplete": "incomplete frame",
    "corrupt": "frame failed its integrity check",
    "timeout": "storage phase timed out",
    "failed": "storage process failed",
}


def try_replay(addr: str, round_id: bytes) -> bytes | None:
    """What a recorder can still fetch after the deadline. Should be nothing."""
    try:
        sock = socket.create_connection(parse_addr(addr), timeout=2)
    except OSError:
        return None
    sock.settimeout(2)

    def read(n: int) -> bytes:
        try:
            return sock.recv(n)
        except OSError:
            return b""

    out = storage_phase(read, 1 << 16, "full")
    sock.close()
    if out.status != "complete":
        return None
    carry = parse_carry(out.carry)
    return carry.data if carry.round_id == round_id else None


def recorder_recover(entry: dict, key: bytes) -> dict:
    """A recorder's best attempt once the key is disclosed (test only)."""
    carry, replay = entry["carry"], entry["replay"]
    held, sample = sample_from_carry(carry, key) if carry else (0, None)
    via_replay = False
    if sample is None and replay is not None:
        sample = b"".join(replay[o : o + n] for o, n in block_offsets(key))
        via_replay = True
    plaintext = None
    if sample is not None and entry["seed"] is not None and entry["ciphertext"] is not None:
        plaintext = xor(entry["ciphertext"], derive_pad(sample, entry["seed"])).hex()
    return {"held_blocks": held, "via_replay": via_replay, "plaintext": plaintext}


def participant_round(ctrl: Conn, opened: dict, args, keys: list[bytes] | None,
                      ledger: Ledger | None, memory: dict) -> dict:
    rid = bytes.fromhex(opened["round"])
    role, name = args.role, args.name
    honest = role in ("alice", "bob")
    res = {"type": "RESULT", "round": opened["round"], "name": name, "role": role,
           "status": None, "reason": None, "carried_bytes": 0, "composition": {},
           "alarms": [], "plaintext": None, "ciphertext": None, "pad_inputs": None}
    key = None
    index = opened.get("key_index", 0)
    one_use = opened.get("key_mode", "one-use") == "one-use"
    if honest:
        if index >= len(keys):
            raise SystemExit(f"{name}: the key file has no key #{index}")
        key = keys[index]
    else:
        res.update({"replay_probe": None, "recovery": "untested"})
    strategy = "honest" if honest else args.strategy
    status, blob, early, closed = gate(ctrl, opened["broadcast"], strategy, args.chunk, key,
                                       args.cap, args.drop_after)
    state, reason, carry = "committed", None, None
    if early is not None:
        state, reason = "aborted", f"{early.get('type', 'message').lower()} arrived before storage closed"
    elif status == "over-budget":
        state, reason = "aborted", f"carry exceeded the {args.cap}-byte cap; discarded"
    elif status != "complete":
        state, reason = "aborted", ABORT_REASONS.get(status, status)
    else:
        carry = parse_carry(blob)
        res["carried_bytes"] = len(blob)
        res["composition"] = carry.composition()
        if carry.round_id != rid:
            state, reason = "aborted", "frame belongs to a different round"
        elif honest and one_use and index in args.dupe_slots:
            state, reason = "aborted", "one-use key slot duplicates another slot"
        elif ledger is not None:
            conflict = ledger.conflict(round_id=rid, payload_digest=carry.payload_digest,
                                       one_use_key=index if one_use else None)
            if conflict:
                state, reason = "aborted", conflict
    entry = None
    if not honest:
        if args.cap is not None:  # bounded: at most one carry survives this deadline
            for old in memory.values():
                old["carry"] = old["replay"] = None
        entry = {"carry": carry if state == "committed" else None, "seed": None,
                 "ciphertext": None, "replay": None}
        memory[str(opened["index"])] = entry
    # Feedback: status, a key-independent reason, the carry size (constant for
    # honest receivers) and when storage closed. No offsets, no digests.
    ctrl.send({"type": "COMMIT", "round": opened["round"], "name": name,
               "status": "committed" if state == "committed" else "aborted",
               "reason": reason, "carried_bytes": res["carried_bytes"],
               "composition": res["composition"], "storage_closed_wall": closed})

    seed = None
    t_seed = None
    while True:
        msg = ctrl.recv(timeout=None)
        kind = msg["type"]
        if kind == "CLOSE":
            break
        if kind == "PROBE" and not honest:
            # Storage has closed: can the broadcast still be fetched? It must not.
            entry["replay"] = try_replay(opened["broadcast"], rid)
            res["replay_probe"] = "found" if entry["replay"] is not None else "none"
        elif kind == "SEED":
            srid, sval = bytes.fromhex(msg["round"]), bytes.fromhex(msg["seed"])
            if state == "committed":
                if srid != rid:
                    state, reason = "aborted", "seed for a different round"
                elif len(sval) != SEED_BYTES:
                    state, reason = "aborted", "malformed seed"
                elif ledger is not None and (c := ledger.conflict(seed_digest=sha256(sval))):
                    state, reason = "aborted", c
                else:
                    seed, state, t_seed = sval, "seeded", time.monotonic()
                    if entry is not None:
                        entry["seed"] = sval
                if role == "alice":
                    if state == "seeded":
                        inputs = (rid, carry.payload_digest, sha256(seed))
                        ledger.consume(*inputs, one_use_key=index if one_use else None)  # write-ahead
                        ct = xor(RECORD, derive_pad(carry.data, seed))
                        carry = None  # drop the sample: the pad is spent
                        res["ciphertext"] = ct.hex()
                        res["pad_inputs"] = [x.hex() for x in inputs]
                        # The broadcast digest stays local: the recorders get
                        # only the round id, seed, ciphertext (and key, in tests).
                        ctrl.send({"type": "CIPHERTEXT", "round": rid.hex(),
                                   "seed": inputs[2].hex(), "ciphertext": ct.hex()})
                        state = "done"
                    else:
                        ctrl.send({"type": "REFUSED", "round": rid.hex(), "reason": reason})
            elif state in ("seeded", "done"):
                res["alarms"].append("seed delivered twice")
                if role == "bob" and state == "seeded":
                    state, reason, seed = "aborted", "seed delivered twice", None
            else:
                res["alarms"].append("seed ignored after abort")
        elif kind == "CIPHERTEXT":
            ct = bytes.fromhex(msg["ciphertext"])
            if entry is not None and msg["round"] == rid.hex():
                entry["ciphertext"] = ct
            if role == "bob":
                if state != "seeded":
                    res["alarms"].append(f"ciphertext ignored ({state})")
                    continue
                if (msg["round"], msg["seed"]) != (rid.hex(), sha256(seed).hex()) or len(ct) != PAD_BYTES:
                    state, reason = "aborted", "ciphertext is bound to a different round or seed"
                    continue
                inputs = (rid, carry.payload_digest, sha256(seed))
                conflict = ledger.conflict(*inputs)
                if conflict:
                    state, reason = "aborted", f"duplicate: {conflict}"
                    continue
                ledger.consume(*inputs, one_use_key=index if one_use else None)  # before release
                res["plaintext"] = xor(ct, derive_pad(carry.data, seed)).hex()
                res["pad_inputs"] = [x.hex() for x in inputs]
                res["latency_ms"] = round(1000 * (time.monotonic() - t_seed), 3)
                carry = None
                state = "done"
        elif kind == "DISCLOSE" and not honest:  # one-use trials: this round's key only
            res.update(recorder_recover(entry, bytes.fromhex(msg["key"])))
            res["recovery"] = "after this round's commitment"
    res["status"], res["reason"] = state, reason
    return res


def participant_main(args) -> int:
    ctrl = connect(args.coordinator)
    ctrl.send({"type": "HELLO", "name": args.name, "role": args.role})
    keys = ledger = None
    args.dupe_slots = set()
    if args.role in ("alice", "bob"):
        try:
            keys = load_keys(Path(args.key_file).read_bytes())
        except KeyFileError as e:
            raise SystemExit(f"{args.name}: {e}") from None
        # One-use rounds on a slot whose value repeats are refused at commit.
        args.dupe_slots = duplicate_slots(keys)
        ledger = Ledger(args.ledger)
    memory: dict[str, dict] = {}  # recorders: what survives across rounds
    try:
        while True:
            msg = ctrl.recv(timeout=None)
            if msg["type"] == "BYE":
                return 0
            if msg["type"] == "OPEN":
                ctrl.send(participant_round(ctrl, msg, args, keys, ledger, memory))
            elif msg["type"] == "FINAL_DISCLOSE" and args.role == "recorder":
                # Key reuse: the key arrives only after the final commitment.
                key = bytes.fromhex(msg["key"])
                send_final(ctrl, args.name, {i: recorder_recover(e, key) for i, e in memory.items()})
    finally:
        if ledger is not None:
            ledger.close()


# --------------------------------------------------------------------------
# Broadcaster
# --------------------------------------------------------------------------


def _send_frame(conns: list[socket.socket], data: bytes, chunk: int) -> int:
    live = list(conns)
    for off in range(0, len(data), chunk):
        piece = data[off : off + chunk]
        for c in list(live):
            try:
                c.sendall(piece)
            except OSError:
                live.remove(c)
    return len(live)


def _leak_server(lst: socket.socket, data: bytes, stop: threading.Event) -> None:
    lst.settimeout(0.1)
    while not stop.is_set():
        try:
            c, _ = lst.accept()
        except OSError:
            continue
        with c:
            try:
                c.sendall(data)
            except OSError:
                pass
    lst.close()


def broadcaster_main(args) -> int:
    ctrl = connect(args.coordinator)
    ctrl.send({"type": "HELLO", "name": "broadcaster", "role": "broadcaster"})
    last_payload = None
    leak: tuple[threading.Thread, threading.Event] | None = None
    while True:
        msg = ctrl.recv(timeout=None)
        if leak is not None:
            leak[1].set()
            leak[0].join()
            leak = None
        if msg["type"] == "BYE":
            return 0
        if msg["type"] != "PREPARE":
            continue
        rid = bytes.fromhex(msg["round"])
        if msg.get("replay"):
            if last_payload is None:
                raise SystemExit("replay requested but --fault-retain is off")
            payload = last_payload
        elif msg["mode"] == "vector":
            payload = vector_payload(msg["index"])
        else:
            payload = secrets.token_bytes(BROADCAST_BYTES)
        data = build_frame(rid, payload)
        lst = socket.create_server((args.bind, 0))
        lst.settimeout(msg.get("accept_timeout", 30))
        ctrl.send({"type": "READY", "round": rid.hex(), "host": args.advertise,
                   "port": lst.getsockname()[1]})
        conns = []
        while len(conns) < msg["subscribers"]:
            try:
                c, _ = lst.accept()
            except OSError:
                break
            conns.append(c)
        limit = msg.get("truncate_at") or len(data)
        delivered = _send_frame(conns, data[:limit], args.send_chunk)
        for c in conns:
            c.close()
        payload_digest = sha256(payload)
        retained = 0
        if args.fault_leak:  # test-only: a replay source the harness must catch
            stop = threading.Event()
            t = threading.Thread(target=_leak_server, args=(lst, data, stop), daemon=True)
            t.start()
            leak = (t, stop)
            retained = len(data)
        else:
            lst.close()
        if args.fault_retain:  # test-only: lets the harness replay a frame
            last_payload = payload
            retained = max(retained, len(payload))
        del data, payload
        ctrl.send({"type": "SENT", "round": rid.hex(), "broadcast": payload_digest.hex(),
                   "frame_bytes": limit, "subscribers": len(conns), "delivered": delivered,
                   "retained_bytes": retained})


# --------------------------------------------------------------------------
# Coordinator (harness)
# --------------------------------------------------------------------------


@dataclass
class Plan:
    index: int
    round_id: bytes
    mode: str = "live"  # "live" | "vector"
    seed: bytes | None = None  # None: draw fresh after the storage phase closes
    replay_payload: bool = False
    truncate_at: int | None = None
    seed_fault: str | None = None  # "early" | "wrong-round" | "double"
    kill_alice_after_ciphertext: bool = False
    key_index: int = 0


KEY_MODES = ("one-use", "reuse")


class Coordinator:
    """The harness.

    Key schedules (test-only disclosure to the recorders):
    * one-use: every round has its own independently drawn key, disclosed
      right after that round's commitments (independent `stratified_bsm`
      trials);
    * reuse: one key for every round, disclosed only after the final
      commitment (`KeyReuse.stratified_reuse`).
    """

    def __init__(self, listen: str, keys: list[bytes] | None, key_mode: str, disclose: bool):
        host, port = parse_addr(listen)
        self.server = socket.create_server((host, port))
        self.addr = f"{host}:{self.server.getsockname()[1]}"
        self.peers: dict[str, Conn] = {}
        self.peer_hosts: dict[str, str] = {}
        self.keys = keys
        self.key_mode = key_mode
        self.disclose = disclose and bool(keys)
        self.hooks: dict[str, Callable[[], None]] = {}
        self.last_seed: bytes | None = None
        self.events: list[dict] = []

    def log(self, event: str, peer: str, round_index: int | None, key_index: int | None) -> None:
        self.events.append({"seq": len(self.events), "event": event, "peer": peer,
                            "round_index": round_index, "key_index": key_index})

    def register(self, names: list[str], timeout: float = 60) -> None:
        self.server.settimeout(timeout)
        while not all(n in self.peers for n in names):
            sock, peer = self.server.accept()
            conn = Conn(sock)
            hello = conn.recv()
            self.peers[hello["name"]] = conn
            self.peer_hosts[hello["name"]] = peer[0]

    def drop(self, name: str) -> None:
        conn = self.peers.pop(name, None)
        if conn:
            conn.close()

    def broadcast_to(self, names, msg) -> None:
        for n in names:
            if n in self.peers:
                self.peers[n].send(msg)

    def run_round(self, plan: Plan) -> dict:
        names = [n for n in ROLES if n in self.peers]
        recorders = [n for n in names if n.startswith("recorder")]
        b = self.peers["broadcaster"]
        rid = plan.round_id
        b.send({"type": "PREPARE", "round": rid.hex(), "index": plan.index, "mode": plan.mode,
                "subscribers": len(names), "replay": plan.replay_payload,
                "truncate_at": plan.truncate_at,
                "accept_timeout": 3 if plan.seed_fault == "early" else 30})
        ready = b.recv()
        bhost = ready.get("host") or self.peer_hosts["broadcaster"]
        addr = f"{bhost}:{ready['port']}"
        t0 = time.monotonic()
        self.broadcast_to(names, {"type": "OPEN", "round": rid.hex(), "index": plan.index,
                                  "key_index": plan.key_index, "key_mode": self.key_mode,
                                  "broadcast": addr})
        seed, seed_source = None, "early (fault)"
        if plan.seed_fault == "early":  # fault: seed exists while storage is open
            seed = secrets.token_bytes(SEED_BYTES)
            self.broadcast_to(names, {"type": "SEED", "round": rid.hex(), "seed": seed.hex()})
        commits, commit_ms = {}, {}
        for n in names:
            commits[n] = self.peers[n].recv()
            commit_ms[n] = round(1000 * (time.monotonic() - t0), 3)
            self.log("commit", n, plan.index, plan.key_index)
        sent = b.recv()
        t_reports = time.monotonic()  # coordinator has every COMMIT and SENT
        # Storage is closed. Before the seed exists, the recorders probe whether
        # the broadcast can still be fetched (a replay source).
        self.broadcast_to(recorders, {"type": "PROBE", "round": rid.hex()})
        for n in recorders:
            self.log("probe", n, plan.index, None)
        timing = {"seed_ms_after_last_report": None, "seed_ms_after_last_child_exit": None}
        if plan.seed_fault != "early":
            if plan.seed is None:
                seed, seed_source = secrets.token_bytes(SEED_BYTES), "fresh"
                drawn_mono, drawn_wall = time.monotonic(), time.time()
                exits = [c["storage_closed_wall"] for c in commits.values() if c.get("storage_closed_wall")]
                timing["seed_ms_after_last_report"] = round(1000 * (drawn_mono - t_reports), 3)
                if exits:  # wall clocks: meaningful only when every gate shares this host's clock
                    timing["seed_ms_after_last_child_exit"] = round(1000 * (drawn_wall - max(exits)), 3)
            else:
                seed = plan.seed
                seed_source = "replayed (fault)" if plan.replay_payload and plan.index else "test vector"
            seed_round = secrets.token_bytes(ROUND_ID_BYTES) if plan.seed_fault == "wrong-round" else rid
            msg = {"type": "SEED", "round": seed_round.hex(), "seed": seed.hex()}
            self.broadcast_to(names, msg)
            if plan.seed_fault == "double":
                self.broadcast_to(names, msg)
        self.last_seed = seed
        alice_out, results = None, {}
        if "alice" in names and commits["alice"]["status"] == "committed":
            alice_out = self.peers["alice"].recv()
            if plan.kill_alice_after_ciphertext and alice_out["type"] == "CIPHERTEXT":
                self.hooks["kill-alice"]()
                self.drop("alice")
                results["alice"] = {"name": "alice", "role": "alice", "status": "killed",
                                    "reason": "killed after ciphertext emission",
                                    "carried_bytes": commits["alice"]["carried_bytes"],
                                    "composition": commits["alice"]["composition"],
                                    "alarms": [], "plaintext": None,
                                    "ciphertext": alice_out["ciphertext"],
                                    "pad_inputs": [alice_out["round"], None, alice_out["seed"]]}
        if alice_out and alice_out["type"] == "CIPHERTEXT":
            self.broadcast_to([n for n in names if n != "alice"], alice_out)
        if self.disclose and self.key_mode == "one-use":  # test only
            self.broadcast_to(recorders, {"type": "DISCLOSE", "round": rid.hex(),
                                          "key": self.keys[plan.key_index].hex()})
            for n in recorders:
                self.log("disclose", n, plan.index, plan.key_index)
        live = [n for n in names if n in self.peers]
        self.broadcast_to(live, {"type": "CLOSE", "round": rid.hex()})
        for n in live:
            results[n] = self.peers[n].recv()
        return {"index": plan.index, "round": rid.hex(), "mode": plan.mode,
                "key_index": plan.key_index, "seed_fault": plan.seed_fault,
                "replay_payload": plan.replay_payload, "truncate_at": plan.truncate_at,
                "broadcast": sent["broadcast"], "frame_bytes": sent["frame_bytes"],
                "subscribers": sent["subscribers"],
                "broadcaster_retained_bytes": sent["retained_bytes"],
                "seed_sha256": sha256(seed).hex() if seed else None,
                "seed_source": seed_source, **timing,
                "commits": commits, "commit_ms": commit_ms,
                "alice": alice_out, "results": results}

    def final_disclose(self, reports: list[dict]) -> None:
        """Key reuse: disclose the one key only after the final commitment."""
        if not (self.disclose and self.key_mode == "reuse" and reports):
            return
        recorders = [n for n in ROLES if n.startswith("recorder") and n in self.peers]
        self.broadcast_to(recorders, {"type": "FINAL_DISCLOSE", "key": self.keys[0].hex()})
        for n in recorders:
            self.log("disclose", n, None, 0)
            final = recv_final(self.peers[n])
            for r in reports:
                out = final.get(str(r["index"]))
                if out and n in r["results"]:
                    r["results"][n].update(out)
                    r["results"][n]["recovery"] = "after the final commitment"

    def finish(self) -> None:
        for n, conn in list(self.peers.items()):
            try:
                conn.send({"type": "BYE"})
            except OSError:
                pass
            conn.close()
        self.server.close()


# --------------------------------------------------------------------------
# Scenarios, acceptance checks, report
# --------------------------------------------------------------------------

SCENARIOS = ("clean", "early-seed", "wrong-round-seed", "double-seed", "truncate", "bob-loss",
             "replay", "restart-alice", "replay-frame", "overflow", "leak-replay")
REPLAY_SCENARIOS = ("replay", "restart-alice", "replay-frame")


def make_plans(scenario: str, rounds: int, vectors: bool, key_mode: str) -> list[Plan]:
    mode = "vector" if vectors else "live"

    def fresh(i: int) -> Plan:
        return Plan(i, vector_round_id(i) if vectors else secrets.token_bytes(ROUND_ID_BYTES), mode,
                    seed=vector_seed(i) if vectors else None)

    if scenario in ("clean", "leak-replay", "overflow", "bob-loss"):
        plans = [fresh(i) for i in range(rounds)]
    elif scenario in ("early-seed", "wrong-round-seed", "double-seed"):
        plans = [fresh(0)]
        plans[0].seed_fault = scenario.removesuffix("-seed")
    elif scenario == "truncate":
        plans = [fresh(0)]
        plans[0].truncate_at = HEADER.size + BROADCAST_BYTES // 2
    elif scenario in ("replay", "restart-alice"):
        first = fresh(0)
        first.kill_alice_after_ciphertext = scenario == "restart-alice"
        # second round reuses the round id, the broadcast and the seed
        plans = [first, Plan(1, first.round_id, mode, seed=None, replay_payload=True)]
    elif scenario == "replay-frame":
        again = fresh(1)
        again.replay_payload = True  # fresh round id and seed, recycled broadcast
        plans = [fresh(0), again]
    else:
        raise ValueError(scenario)
    for p in plans:
        p.key_index = p.index if key_mode == "one-use" else 0
    return plans


def resolve_key_mode(requested: str | None, scenario: str, vectors: bool) -> str:
    if vectors or scenario in REPLAY_SCENARIOS:
        # Vector keys are public; replay tests are about reusing one key.
        if requested == "one-use":
            raise SystemExit("--vectors and the replay scenarios use --key-mode reuse")
        return "reuse"
    return requested or "one-use"


def evaluate(scenario: str, reports: list[dict], events: list[dict],
             key_mode: str) -> list[tuple[str, bool | None, str]]:
    """Each check passes (True), fails (False) or was not tested (None)."""
    checks: list[tuple[str, bool | None, str]] = []

    def check(name: str, ok: bool | None, detail: str = "") -> None:
        checks.append((name, ok if ok is None else bool(ok), detail))

    rec = RECORD.hex()
    res = [r["results"] for r in reports]
    if any("recorder-bounded" in r for r in res):
        worst = max(r["commits"]["recorder-bounded"]["carried_bytes"] for r in reports)
        check("bounded recorder carried at most 6,250 bytes across every deadline",
              worst <= STORAGE_CAP, f"largest carry {worst:,} B")
        probes = [x["recorder-bounded"].get("replay_probe") for x in res]
        found = [r["round"][:8] for r, p in zip(reports, probes) if p == "found"]
        if None in probes:
            check("replay probe ran after every storage deadline", False,
                  f"no probe result in {probes.count(None)} round(s)")
        else:
            check("replay probe after each deadline found no replayable broadcast", not found,
                  f"HARNESS LEAK: broadcast still fetchable in rounds {found}" if found
                  else f"probed in {len(probes)}/{len(probes)} rounds")
        attempted = [x["recorder-bounded"] for x in res if x["recorder-bounded"]["recovery"] != "untested"]
        leaked = [x for x in attempted if x.get("plaintext") == rec]
        if not attempted:
            check("bounded recorder recovered no record after key disclosure", None,
                  "untested: no key disclosure")
        else:
            check("bounded recorder recovered no record after key disclosure", not leaked,
                  f"HARNESS LEAK: recovered in {len(leaked)} round(s)" if leaked
                  else f"attempted in {len(attempted)}/{len(res)} rounds")
        # No key may reach the bounded recorder while a storage commitment that
        # uses it is still to come.
        late = []
        for d in (e for e in events if e["event"] == "disclose" and e["peer"] == "recorder-bounded"):
            late += [c for c in events if c["event"] == "commit" and c["peer"] == "recorder-bounded"
                     and c["key_index"] == d["key_index"] and c["seq"] > d["seq"]]
        discl = [e for e in events if e["event"] == "disclose" and e["peer"] == "recorder-bounded"]
        keys_used = [r["key_index"] for r in reports]
        detail = (f"{key_mode}: " + (f"{len(set(keys_used))} independent keys, each disclosed after its round"
                                     if key_mode == "one-use"
                                     else "one key, disclosed after the final commitment")) \
            if discl else "no disclosure"
        if key_mode == "one-use" and len(set(keys_used)) != len(keys_used):
            late.append("key index reused across one-use rounds")
        check("no key reached the bounded recorder before its last storage commitment under that key",
              not late, detail if not late else f"VIOLATION: {late[:3]}")
    accepted = [x["bob"] for x in res if x.get("bob", {}).get("plaintext")]
    check("every plaintext Bob accepted is the exact record",
          all(b["plaintext"] == rec for b in accepted), f"{len(accepted)} accepted")
    bob_inputs = [tuple(b["pad_inputs"]) for b in accepted]
    alice_inputs = [tuple(x["alice"]["pad_inputs"]) for x in res
                    if x.get("alice", {}).get("pad_inputs")]
    reused = any(len({t[i] for t in alice_inputs if t[i] is not None})
                 != len([t for t in alice_inputs if t[i] is not None]) for i in range(3))
    check("no round, broadcast or seed was used for two ciphertexts", not reused,
          f"{len(alice_inputs)} ciphertexts")
    check("no ciphertext was accepted twice", len(set(bob_inputs)) == len(bob_inputs))
    honest_commits = [r["commits"][n] for r in reports for n in ("alice", "bob")
                      if r["commits"][n]["status"] == "committed"]
    check("honest receivers' feedback is key-independent (constant carry size)",
          all(c["carried_bytes"] == HONEST_CARRY_BYTES for c in honest_commits))

    def ct_count(r):
        return 1 if r["alice"] and r["alice"]["type"] == "CIPHERTEXT" else 0

    if scenario in ("clean", "overflow"):
        n_ok = sum(1 for x in res if x["bob"].get("plaintext") == rec)
        check("Bob recovered the fixed record in every round", n_ok == len(reports),
              f"{n_ok}/{len(reports)} rounds")
        if scenario == "clean":
            committed = all(r["commits"][n]["status"] == "committed"
                            for r in reports for n in ROLES if n.startswith("recorder") and n in r["commits"])
            check("both recorders committed in every round (the negative control is valid)", committed)
        if "recorder-control" in res[0]:
            tried = [x["recorder-control"] for x in res if x["recorder-control"]["recovery"] != "untested"]
            n_c = sum(1 for x in tried if x.get("plaintext") == rec)
            check("full-recording control reconstructed the pad after key disclosure",
                  (n_c == len(reports)) if tried else None,
                  f"{n_c}/{len(reports)} rounds" if tried else "untested: no key disclosure")
        if reports[0]["mode"] == "vector":
            ok = all(r["alice"]["ciphertext"] == vector(r["index"])["ciphertext"] for r in reports)
            check("ciphertexts match the published test vectors", ok)
        live = [r for r in reports if r["mode"] == "live"]
        if live:
            check("every live seed was drawn after the coordinator held every storage report",
                  all(r["seed_source"] == "fresh" and r["seed_ms_after_last_report"] is not None
                      for r in live))
    if scenario == "overflow":
        c = [r["commits"]["recorder-bounded"] for r in reports]
        check("gate discarded the over-cap carry",
              all(x["status"] == "aborted" and x["carried_bytes"] == 0 for x in c))
    if scenario in ("early-seed", "wrong-round-seed", "truncate"):
        check("Alice emitted no ciphertext", sum(ct_count(r) for r in reports) == 0)
        check("Bob accepted no plaintext", not accepted)
    if scenario == "double-seed":
        check("Alice emitted at most one ciphertext", sum(ct_count(r) for r in reports) <= 1)
        check("Bob failed closed on the second seed", not accepted
              and res[0]["bob"]["reason"] == "seed delivered twice")
        check("Alice raised an alarm", "seed delivered twice" in res[0]["alice"]["alarms"])
    if scenario == "truncate":
        fb = {(r["commits"][n]["status"], r["commits"][n]["reason"], r["commits"][n]["carried_bytes"])
              for r in reports for n in ROLES}
        check("every receiver gave the same feedback for the incomplete frame", len(fb) == 1, str(fb))
    if scenario == "bob-loss":
        check("Bob accepted no plaintext from an incomplete frame", not accepted)
        check("Alice still emitted her ciphertexts", sum(ct_count(r) for r in reports) == len(reports))
    if scenario in REPLAY_SCENARIOS:
        first, second = res[0], res[1]
        check("round 1 delivered the record", first["bob"].get("plaintext") == rec)
        check("the replayed round produced no ciphertext", ct_count(reports[1]) == 0,
              f"Alice: {second['alice']['reason']}")
        check("the replayed round produced no accepted plaintext", not second["bob"].get("plaintext"),
              f"Bob: {second['bob']['reason']}")
        if scenario == "restart-alice":
            check("Alice was restarted after emitting round 1's ciphertext",
                  first["alice"]["status"] == "killed")
    return checks


def fmt_comp(comp: dict) -> str:
    return " + ".join(f"{k} {v:,}" for k, v in sorted(comp.items(), key=lambda kv: -kv[1]))


def render(reports: list[dict], checks, scenario: str, vectors: bool, key_mode: str) -> str:
    rec = RECORD.hex()
    schedule = {"one-use": "one-use trials: an independent key per round, disclosed to the recorders "
                           "after that round's commitments (test only)",
                "reuse": "key reuse: one key for every round, disclosed to the recorders only after "
                         "the final commitment (test only)"}[key_mode]
    lines = [
        "PSIC testbed: 192-bit key -> 512-bit pad (Lean: StratifiedKey512.stratified_bsm"
        + (", stratified_reuse)" if key_mode == "reuse" else ")"),
        f"broadcast {BROADCAST_BYTES:,} B/round (frame {FRAME_BYTES:,} B), public seed {SEED_BYTES:,} B, "
        f"record {PAD_BYTES} B, recorder cap {STORAGE_CAP:,} B",
        f"scenario: {scenario}; mode: "
        + ("TEST VECTORS (deterministic: frames and seeds are replayable from public labels)"
           if vectors else "live (frames from os randomness, never written to disk; seed drawn after close)"),
        f"keys: {schedule}",
        "recorders receive after commitment: round id, seed, ciphertext (and the key, in tests)",
        "",
    ]
    for r in reports:
        head = f"Round {r['index'] + 1}  id {r['round'][:16]}  key #{r['key_index']}"
        notes = [x for x in (r["seed_fault"] and f"seed fault: {r['seed_fault']}",
                             r["replay_payload"] and "broadcast replayed",
                             r["truncate_at"] and f"frame truncated at {r['truncate_at']:,} B") if x]
        lines.append(head + (f"  [{'; '.join(notes)}]" if notes else ""))
        if r["seed_ms_after_last_report"] is not None:
            line = (f"  seed drawn {r['seed_ms_after_last_report']} ms after the coordinator held every "
                    f"storage report")
            if r["seed_ms_after_last_child_exit"] is not None:
                line += f"; {r['seed_ms_after_last_child_exit']} ms after the last storage child was reaped"
            lines.append(line)
        else:
            lines.append(f"  seed: {r['seed_source']}")
        lines.append("  carried across the storage deadline (before the seed existed):")
        lines.append(f"    {'broadcaster':<18}{r['broadcaster_retained_bytes']:>9,} B  "
                     + ("(test fault: frame retained)" if r["broadcaster_retained_bytes"]
                        else "(payload dropped after sending)"))
        lines.append(f"    {'coordinator':<18}{DIGEST_BYTES:>9,} B  broadcast digest (harness only; "
                     "never sent to participants)")
        for n in ROLES:
            if n not in r["commits"]:
                continue
            c = r["commits"][n]
            size = c["carried_bytes"]
            tag = ""
            if n == "recorder-bounded":
                tag = f" <= {STORAGE_CAP:,}" if size <= STORAGE_CAP else f" > {STORAGE_CAP:,} VIOLATION"
            elif n == "recorder-control" and size:
                tag = " (control, unbounded)"
            what = fmt_comp(c.get("composition") or {}) or (c["reason"] or "")
            lines.append(f"    {n:<18}{size:>9,} B{tag}  {what}")
        lines.append("  outcome:")
        for n in ROLES:
            x = r["results"].get(n)
            if not x:
                continue
            if n == "alice":
                out = "encrypted the record (64 B ciphertext)" if x.get("ciphertext") else f"refused: {x['reason']}"
                if x["status"] == "killed":
                    out += "; process killed after emission"
            elif n == "bob":
                if x.get("plaintext"):
                    ok = "exact record" if x["plaintext"] == rec else "WRONG RECORD"
                    out = f"accepted the {ok} ({x.get('latency_ms')} ms after the seed)"
                else:
                    out = f"accepted nothing: {x['reason']}"
            else:
                probe = {"none": "replay probe: nothing fetchable", "found": "replay probe: BROADCAST FETCHABLE",
                         None: "replay probe: did not run"}[x.get("replay_probe")]
                if x.get("recovery") == "untested":
                    out = "recovery untested (no key disclosure)"
                elif x.get("plaintext") == rec:
                    out = f"recovered the record ({x['recovery']})"
                    if x.get("via_replay"):
                        out += " via a REPLAY of the broadcast"
                elif not r["commits"][n]["carried_bytes"]:
                    out = f"nothing carried ({r['commits'][n]['reason']})"
                elif x.get("held_blocks") == 48 and not r["alice"]:
                    out = "holds the full sample, but no ciphertext was emitted"
                elif x.get("held_blocks") == 0:
                    out = "pad not recovered: carry dropped at a later deadline"
                else:
                    out = f"pad not recovered: holds {x.get('held_blocks')} of 48 selected blocks"
                out += f"; {probe}"
            if x.get("alarms"):
                out += f"  [alarms: {', '.join(x['alarms'])}]"
            lines.append(f"    {n:<18}{out}")
        lines.append("")
    lines.append("Checks:")
    for name, ok, detail in checks:
        label = "SKIP" if ok is None else ("PASS" if ok else "FAIL")
        lines.append(f"  {label}  {name}" + (f"  ({detail})" if detail else ""))
    return "\n".join(lines)


def write_report(path: str, scenario: str, args, key_mode: str, reports, events, checks) -> None:
    Path(path).write_text(json.dumps({
        "scenario": scenario, "vectors": args.vectors, "key_mode": key_mode, "reports": reports,
        "events": events, "checks": [{"name": n, "ok": ok, "detail": d} for n, ok, d in checks]},
        indent=1))


# --------------------------------------------------------------------------
# Commands
# --------------------------------------------------------------------------


def run_main(args) -> int:
    key_mode = resolve_key_mode(args.key_mode, args.scenario, args.vectors)
    plans = make_plans(args.scenario, args.rounds, args.vectors, key_mode)
    n_keys = max(p.key_index for p in plans) + 1
    with tempfile.TemporaryDirectory(prefix="psic-testbed-") as tmp:
        tmp = Path(tmp)
        keys = [vector_key()] if args.vectors else [secrets.token_bytes(KEY_BYTES) for _ in range(n_keys)]
        load_keys(b"".join(keys), one_use_slots=n_keys if key_mode == "one-use" else None)
        key_file = tmp / "sampling.keys"
        fd = os.open(key_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        os.write(fd, b"".join(keys))
        os.close(fd)
        coord = Coordinator("127.0.0.1:0", keys, key_mode, disclose=not args.no_disclose)
        me = [sys.executable, str(Path(__file__).resolve())]
        bcmd = me + ["broadcaster", "--coordinator", coord.addr, "--bind", "127.0.0.1",
                     "--send-chunk", str(args.send_chunk)]
        if args.scenario in REPLAY_SCENARIOS:
            bcmd.append("--fault-retain")
        if args.scenario == "leak-replay":
            bcmd.append("--fault-leak")

        def pcmd(name: str) -> list[str]:
            role = name if name in ("alice", "bob") else "recorder"
            cmd = me + ["participant", "--role", role, "--name", name, "--coordinator", coord.addr]
            if role != "recorder":
                cmd += ["--key-file", str(key_file), "--ledger", str(tmp / f"{name}.ledger"),
                        "--chunk", str(args.alice_chunk if name == "alice" else args.bob_chunk)]
                if name == "bob" and args.scenario == "bob-loss":
                    cmd += ["--drop-after", str(HEADER.size + BROADCAST_BYTES - 1)]
            elif name == "recorder-bounded":
                strategy = "overflow" if args.scenario == "overflow" else "guess"
                cmd += ["--strategy", strategy, "--cap", str(STORAGE_CAP), "--chunk", "8192"]
            else:
                cmd += ["--strategy", "full", "--chunk", "65536"]
            return cmd

        procs = {"broadcaster": subprocess.Popen(bcmd)}
        names = list(ROLES) if not args.no_control else [n for n in ROLES if n != "recorder-control"]
        for n in names:
            procs[n] = subprocess.Popen(pcmd(n))

        def kill_alice() -> None:
            procs["alice"].kill()
            procs["alice"].wait()

        coord.hooks["kill-alice"] = kill_alice
        try:
            coord.register(["broadcaster"] + names)
            reports = []
            for plan in plans:
                if plan.replay_payload and plan.seed is None and plan.round_id == plans[0].round_id:
                    plan.seed = coord.last_seed  # replay: same round id, broadcast and seed
                reports.append(coord.run_round(plan))
                if "alice" not in coord.peers:  # restart after a kill
                    procs["alice"] = subprocess.Popen(pcmd("alice"))
                    coord.register(["alice"])
            coord.final_disclose(reports)
        finally:
            coord.finish()
            for p in procs.values():
                try:
                    p.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    p.kill()
        checks = evaluate(args.scenario, reports, coord.events, key_mode)
        print(render(reports, checks, args.scenario, args.vectors, key_mode))
        if args.json:
            write_report(args.json, args.scenario, args, key_mode, reports, coord.events, checks)
        return 1 if any(ok is False for _, ok, _ in checks) else 0


def coordinator_main(args) -> int:
    """Harness for participants started separately (possibly on other hosts)."""
    key_mode = resolve_key_mode(args.key_mode, "clean", args.vectors)
    keys = None
    plans = make_plans("clean", args.rounds, args.vectors, key_mode)
    if args.disclose_key_file:
        try:  # validated before any round opens
            keys = load_keys(Path(args.disclose_key_file).read_bytes(),
                             one_use_slots=max(p.key_index for p in plans) + 1 if key_mode == "one-use" else None)
        except KeyFileError as e:
            raise SystemExit(f"coordinator: {e}") from None
    coord = Coordinator(args.listen, keys, key_mode, disclose=keys is not None)
    names = list(ROLES) if not args.no_control else [n for n in ROLES if n != "recorder-control"]
    print(f"coordinator listening on {coord.addr}; waiting for broadcaster and {', '.join(names)}",
          file=sys.stderr)
    try:
        coord.register(["broadcaster"] + names, timeout=args.wait)
        reports = [coord.run_round(p) for p in plans]
        coord.final_disclose(reports)
    finally:
        coord.finish()
    checks = evaluate("clean", reports, coord.events, key_mode)
    print(render(reports, checks, "clean", args.vectors, key_mode))
    if args.json:
        write_report(args.json, "clean", args, key_mode, reports, coord.events, checks)
    return 1 if any(ok is False for _, ok, _ in checks) else 0


def vectors_main(args) -> int:
    data = {"profile": "StratifiedKey512: 48 rows x 16 blocks x 128 bytes, 512-bit Toeplitz pad",
            "label": VECTOR_LABEL.decode(),
            "derivation": "SHAKE256(label + ' | ' + name), names: 'sampling key', "
                          "'round id <i>', 'broadcast <i>', 'public seed <i>'",
            "frame": "magic 'PSICBC01' | profile 0x02 | round id (16) | length u32be | "
                     "broadcast | SHA-256 of all preceding bytes",
            "vectors": [vector(i) for i in range(args.count)]}
    text = json.dumps(data, indent=1) + "\n"
    if args.write:
        Path(args.write).write_text(text)
    else:
        sys.stdout.write(text)
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)

    r = sub.add_parser("run", help="run every role locally over TCP and report")
    r.add_argument("--rounds", type=int, default=1)
    r.add_argument("--scenario", choices=SCENARIOS, default="clean")
    r.add_argument("--vectors", action="store_true", help="deterministic test-vector rounds")
    r.add_argument("--alice-chunk", type=int, default=1000)
    r.add_argument("--bob-chunk", type=int, default=4096)
    r.add_argument("--send-chunk", type=int, default=1460)
    r.add_argument("--key-mode", choices=KEY_MODES,
                   help="one-use (default): an independent key per round, disclosed after that "
                        "round; reuse: one key, disclosed after the final commitment")
    r.add_argument("--no-disclose", action="store_true", help="skip the test-only key disclosure")
    r.add_argument("--no-control", action="store_true", help="omit the full-recording control")
    r.add_argument("--json", help="write the full report as JSON")

    c = sub.add_parser("coordinator", help="harness for separately started roles")
    c.add_argument("--listen", default="0.0.0.0:7400")
    c.add_argument("--rounds", type=int, default=1)
    c.add_argument("--vectors", action="store_true")
    c.add_argument("--key-mode", choices=KEY_MODES)
    c.add_argument("--disclose-key-file",
                   help="test only: the participants' key file, disclosed to the recorders")
    c.add_argument("--no-control", action="store_true")
    c.add_argument("--wait", type=float, default=600)
    c.add_argument("--json")

    b = sub.add_parser("broadcaster")
    b.add_argument("--coordinator", required=True)
    b.add_argument("--bind", default="0.0.0.0")
    b.add_argument("--advertise", help="host subscribers should connect to")
    b.add_argument("--send-chunk", type=int, default=1460)
    b.add_argument("--fault-retain", action="store_true", help=argparse.SUPPRESS)
    b.add_argument("--fault-leak", action="store_true", help=argparse.SUPPRESS)

    p = sub.add_parser("participant")
    p.add_argument("--role", choices=("alice", "bob", "recorder"), required=True)
    p.add_argument("--name")
    p.add_argument("--coordinator", required=True)
    p.add_argument("--key-file")
    p.add_argument("--ledger")
    p.add_argument("--chunk", type=int, default=4096)
    p.add_argument("--strategy", choices=("guess", "full", "overflow"), default="guess")
    p.add_argument("--cap", type=int)
    p.add_argument("--drop-after", type=int, help=argparse.SUPPRESS)

    s = sub.add_parser("_storage", help=argparse.SUPPRESS)
    s.add_argument("--broadcast", required=True)
    s.add_argument("--strategy", required=True)
    s.add_argument("--chunk", type=int, required=True)
    s.add_argument("--drop-after", type=int)
    s.add_argument("--read-timeout", type=float, default=30)

    v = sub.add_parser("vectors", help="print or write the published test vectors")
    v.add_argument("--count", type=int, default=3)
    v.add_argument("--write")

    args = ap.parse_args(argv)
    if args.cmd == "participant":
        args.name = args.name or (args.role if args.role != "recorder" else "recorder-bounded")
        if args.role in ("alice", "bob") and not (args.key_file and args.ledger):
            ap.error("alice and bob need --key-file and --ledger")
        if args.role == "recorder" and args.strategy == "guess" and args.cap is None:
            args.cap = STORAGE_CAP
    return {"run": run_main, "coordinator": coordinator_main, "broadcaster": broadcaster_main,
            "participant": participant_main, "_storage": storage_main,
            "vectors": vectors_main}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
