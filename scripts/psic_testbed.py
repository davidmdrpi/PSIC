#!/usr/bin/env python3
"""Two-receiver PSIC testbed for the 192-bit sampling key and 768-bit record pad.

One command runs live rounds end to end, every role in its own OS process:

    python3 scripts/psic_testbed.py run              # a few rounds, with a report
    python3 scripts/psic_testbed.py soak --rounds N  # adversarial network, restarts

Roles
-----
* **broadcaster**: sends one 125,000-byte broadcast per round on a one-way
  link: UDP multicast (default) or a TCP fan-out. Every datagram (or frame)
  carries an HMAC tag under the broadcast credential. It never reads from a
  receiver.
* **alice** and **bob**: share the sampling key(s). Each keeps only its 48
  selected blocks (6,144 bytes) while the broadcast streams past; nothing
  they send depends on the key.
* **recorder** (bounded): the adversary. It carries at most 6,250 bytes
  (50,000 bits, the proved storage bound) across the storage deadline,
  metadata included. A second, unbounded recorder is the **control**: after a
  test-only key disclosure it must reconstruct the pad.
* **coordinator**: the harness and the network. It closes the storage phase,
  has the recorders probe for a replay, *then* draws the public seed and sends
  it as an authenticated beacon, and relays Alice's authenticated ciphertext
  to Bob. In `soak` it is also the network adversary: it drops, duplicates,
  tampers with, reorders and replays seeds and ciphertexts, injects datagram
  loss, duplication, reordering and tampering on each receiver's path, and
  kills and restarts Alice and Bob.

Storage accounting is structural. Each receiver runs its storage phase in a
child process. Its stdout (the **carry**) and a one-byte join signal are the
only outputs, and the child has exited before the seed is drawn. The parent
(the *gate*) counts those bytes, enforces the recorder's cap, and is the only
code that sees the seed.

Broadcast and seed authentication use independent HMAC credentials. The
ciphertext uses a one-use polynomial MAC. PSIC.RecordMAC.accepted_substitution
bounds one verification under classical bounded storage. See docs/TESTBED.md.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import hmac
import json
import os
import random
import resource
import secrets
import select
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import psic_net as net  # noqa: E402
import record_mac
from stratified_extractor import PAD_768, extract_pad, sample_blocks  # noqa: E402

# --------------------------------------------------------------------------
# Profile and wire constants
# --------------------------------------------------------------------------

PROFILE = PAD_768
PROFILE_ID = 3
KEY_BYTES = 24  # 48 rows x 4 bits = 192 bits
BROADCAST_BYTES = 125_000  # 1,000,000 bits
SAMPLE_BYTES = PROFILE.sample_bytes  # 6,144
SEED_BYTES = (PROFILE.seed_bits + 7) // 8  # 6,240 (49,919 bits)
RECORD_BYTES = record_mac.RECORD_BYTES
STORAGE_CAP = 6_250  # 50,000 bits
RECORD = b"PSIC testbed record v1 | 192-bit key -> 512-bit pad | used once."
assert len(RECORD) == RECORD_BYTES

MAGIC = b"PSICBC01"
ROUND_ID_BYTES = 16
DIGEST_BYTES = 32
HEADER = struct.Struct(">8sB16sI")  # magic, profile, round id, payload length
# TCP frame: header | broadcast | SHA-256(header | broadcast) | HMAC tag
FRAME_PREFIX_BYTES = HEADER.size + BROADCAST_BYTES + DIGEST_BYTES  # 125,061
FRAME_BYTES = FRAME_PREFIX_BYTES + net.TAG_BYTES  # 125,093
DATAGRAMS = net.dg_count(BROADCAST_BYTES)  # 105

# Carry layout: tag (1) | round id (16) | SHA-256 of the broadcast (32) | body
TAGS = {"honest": 1, "guess": 2, "full": 3, "overflow": 4}
TAG_NAMES = {v: k for k, v in TAGS.items()}
META_BYTES = 1 + ROUND_ID_BYTES + DIGEST_BYTES  # 49
HONEST_CARRY_BYTES = META_BYTES + SAMPLE_BYTES  # 6,193
JOIN_SIGNAL_BYTES = 1  # the storage child's "joined" byte, counted for recorders

ROLES = ("alice", "bob", "recorder-bounded", "recorder-control")
HONEST = ("alice", "bob")
TIMEOUT = 120.0
DEFAULT_GROUP = "239.255.80.73"


def sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def xor(a: bytes, b: bytes) -> bytes:
    if len(a) != len(b):
        raise ValueError("length mismatch")
    return bytes(x ^ y for x, y in zip(a, b))


def parse_addr(text: str) -> tuple[str, int]:
    host, _, port = text.rpartition(":")
    return host or "127.0.0.1", int(port)


def mem_kib() -> dict[str, int]:
    """This process's own peak and current resident memory.

    `ru_maxrss` survives exec, so a process forked from a large parent reports
    the parent's size; /proc's VmHWM is per address space and resets on exec.
    """
    out = {}
    try:
        for line in Path("/proc/self/status").read_text().splitlines():
            key, _, val = line.partition(":")
            if key in ("VmHWM", "VmRSS"):
                out["peak" if key == "VmHWM" else "rss"] = int(val.split()[0])
    except OSError:
        out["peak"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return out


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


def frame_prefix(round_id: bytes, payload: bytes) -> bytes:
    header = HEADER.pack(MAGIC, PROFILE_ID, round_id, len(payload))
    return header + payload + sha256(header + payload)


def frame_mac(key: bytes):
    return hmac.new(key, net.LABEL + b"|frame|", hashlib.sha256)


def build_frame(round_id: bytes, payload: bytes, auth_key: bytes | None = None) -> bytes:
    prefix = frame_prefix(round_id, payload)
    if auth_key is None:
        return prefix + bytes(net.TAG_BYTES)
    mac = frame_mac(auth_key)
    mac.update(prefix)
    return prefix + mac.digest()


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
    """Public verification digests for deterministic profile-3 vector i."""
    key, payload, seed = vector_key(), vector_payload(i), vector_seed(i)
    sample = sample_blocks(key, lambda o, n: payload[o:o+n], profile=PROFILE)
    pad = derive_pad(sample, seed)
    ct = xor(RECORD, pad[:RECORD_BYTES])
    msg = dict(type="CIPHERTEXT", profile=PROFILE_ID, round=vector_round_id(i).hex(),
               key_slot=0, key_epoch="0", key_mode="reuse", ciphertext=ct.hex())
    tag = bytes.fromhex(record_mac.record_tag(pad[RECORD_BYTES:], msg, seed))
    return {
        "index": i,
        "broadcast_sha256": sha256(payload).hex(),
        "ciphertext_sha256": sha256(ct).hex(),
        "tag_sha256": sha256(tag).hex(),
    }


# --------------------------------------------------------------------------
# Storage phase: keep only what the strategy selects
# --------------------------------------------------------------------------


@dataclass
class StorageOutcome:
    status: str  # "complete" | "incomplete" | "corrupt"
    carry: bytes = b""
    stats: dict = field(default_factory=dict)


def strategy_ranges(strategy: str, key: bytes | None, guess: bytes | None) -> list[tuple[int, int]]:
    if strategy == "discard":
        return []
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


class Keeper:
    """Keeps the strategy's byte ranges of the in-order broadcast stream."""

    def __init__(self, strategy: str, key: bytes | None = None, guess: bytes | None = None):
        self.strategy, self.guess = strategy, guess
        self.dests = []
        total = 0
        for off, n in strategy_ranges(strategy, key, guess):
            self.dests.append((off, n, total))
            total += n
        self.kept = bytearray(total)
        self.hash = hashlib.sha256()
        self.pos = self.idx = 0

    def feed(self, seg) -> None:
        self.hash.update(seg)
        start, end = self.pos, self.pos + len(seg)
        dests = self.dests
        while self.idx < len(dests) and dests[self.idx][0] + dests[self.idx][1] <= start:
            self.idx += 1
        j = self.idx
        while j < len(dests) and dests[j][0] < end:
            off, n, dst = dests[j]
            lo, hi = max(off, start), min(off + n, end)
            if lo < hi:
                self.kept[dst + lo - off : dst + hi - off] = seg[lo - start : hi - start]
            j += 1
        self.pos = end

    def carry(self, round_id: bytes) -> bytes:
        if self.strategy == "discard":
            return b""
        meta = bytes([TAGS[self.strategy]]) + round_id + self.hash.digest()
        if self.strategy == "guess":
            body = self.guess + bytes(self.kept)
        elif self.strategy == "overflow":  # test-only: deliberately one byte over the cap
            body = bytes(self.kept[: STORAGE_CAP + 1 - META_BYTES])
        else:
            body = bytes(self.kept)
        return meta + body


def storage_phase(
    read: Callable[[int], bytes],
    chunk: int,
    strategy: str,
    key: bytes | None = None,
    guess: bytes | None = None,
    drop_after: int | None = None,
    auth_key: bytes | None = None,
) -> StorageOutcome:
    """TCP transport: consume one frame with forward-only reads of at most `chunk` bytes.

    The status depends only on the whole frame (length, header, checksum and,
    with `auth_key`, its tag), never on which bytes the strategy keeps, so it
    reveals no block positions.
    """
    keeper = Keeper(strategy, key, guess)
    frame_hash = hashlib.sha256()
    mac = frame_mac(auth_key) if auth_key is not None else None
    header, checksum, tag = bytearray(), bytearray(), bytearray()
    pos = extra = 0
    p0, p1, p2 = HEADER.size, HEADER.size + BROADCAST_BYTES, FRAME_PREFIX_BYTES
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
                keeper.feed(seg)
            elif pos < p2:
                take = min(p2 - pos, len(data) - i)
                seg = view[i : i + take]
                checksum += seg
            elif pos < FRAME_BYTES:
                take = min(FRAME_BYTES - pos, len(data) - i)
                tag += view[i : i + take]
                seg = None
            else:
                take = len(data) - i
                extra += take
                seg = None
            if mac is not None and pos < p2:
                mac.update(view[i : i + take])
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
        or not hmac.compare_digest(bytes(checksum), frame_hash.digest())
        or (mac is not None and not hmac.compare_digest(bytes(tag), mac.digest()))
    ):
        return StorageOutcome("corrupt")
    return StorageOutcome("complete", keeper.carry(round_id))


def datagram_storage_phase(
    recv: Callable[[float], bytes | None],
    round_id: bytes,
    strategy: str,
    key: bytes | None = None,
    guess: bytes | None = None,
    auth_key: bytes | None = None,
    faults: net.DatagramFaults | None = None,
    window: float = 5.0,
    idle: float = 0.5,
    reorder_window: int = 16,
) -> StorageOutcome:
    """Multicast transport: verify, reorder and consume the round's datagrams.

    A datagram that fails its tag, belongs to another round or is malformed is
    dropped and counted; a missing one leaves the broadcast incomplete. A gap
    that stays open while more than `reorder_window` later datagrams arrive
    ends the phase at once (fail closed), which bounds the reorder buffer to
    about `reorder_window` x 1,200 bytes. The status depends only on which
    datagrams arrived intact, never on the key.
    """
    faults = faults or net.DatagramFaults(None)
    keeper = Keeper(strategy, key, guess)
    pending: dict[int, bytes] = {}
    nxt = 0
    stats = {"received": 0, "accepted": 0, "bad_tag": 0, "foreign": 0, "duplicate": 0,
             "out_of_order": 0, "reorder_peak_bytes": 0, "equivocation": 0, "gap_abort": 0}
    deadline, last = time.monotonic() + window, None

    def handle(data: bytes) -> None:
        nonlocal nxt
        stats["received"] += 1
        dg = net.parse_datagram(data, PROFILE_ID, BROADCAST_BYTES, auth_key)
        if dg is None or dg.round_id != round_id:
            stats["foreign"] += 1
            return
        if auth_key is not None and not dg.authentic:
            stats["bad_tag"] += 1
            return
        if dg.index < nxt or dg.index in pending:
            stats["duplicate"] += 1
            if dg.index in pending and pending[dg.index] != dg.payload:
                stats["equivocation"] += 1
            return
        if dg.index != nxt:
            stats["out_of_order"] += 1
        pending[dg.index] = dg.payload
        stats["accepted"] += 1
        stats["reorder_peak_bytes"] = max(stats["reorder_peak_bytes"], sum(map(len, pending.values())))
        while nxt in pending:
            keeper.feed(pending.pop(nxt))
            nxt += 1
        if len(pending) > reorder_window:
            stats["gap_abort"] = 1

    while nxt < DATAGRAMS and not stats["gap_abort"]:
        now = time.monotonic()
        limit = deadline if last is None else min(deadline, last + idle)
        if now >= limit:
            held = faults.flush()
            if not held:
                break
            for d in held:
                handle(d)
            continue
        data = recv(limit - now)
        if data is None:
            for d in faults.flush():
                handle(d)
            continue
        last = time.monotonic()
        for d in faults.apply(data):
            handle(d)
            if stats["gap_abort"]:
                break
    stats.update({f"net_{k}": v for k, v in faults.counts.items()})
    if nxt < DATAGRAMS:
        return StorageOutcome("incomplete", stats=stats)
    if stats["equivocation"]:
        return StorageOutcome("corrupt", stats=stats)
    return StorageOutcome("complete", keeper.carry(round_id), stats)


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
        # Control messages are small and latency-sensitive: without this, Nagle's
        # algorithm and delayed ACKs hold a second small write for tens of ms.
        if sock.family in (socket.AF_INET, socket.AF_INET6):
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)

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
    """Child: receive one broadcast, write the carry to stdout, exit.

    Besides the carry, the child writes one byte ("joined") to the ready pipe
    and, for honest receivers only, a line of reception statistics at exit.
    """
    secrets_in = json.loads(sys.stdin.buffer.read() or b"{}")
    key = bytes.fromhex(secrets_in["key"]) if secrets_in.get("key") else None
    auth = bytes.fromhex(secrets_in["auth"]) if secrets_in.get("auth") else None
    guess = secrets.token_bytes(KEY_BYTES) if args.strategy == "guess" else None
    if args.strategy in ("honest", "discard") and auth is None:
        print("storage: an honest receiver needs the broadcast credential", file=sys.stderr)
        return 5  # unauthenticated parsing is for recorders only
    ready = os.fdopen(args.ready_fd, "wb", buffering=0)
    if args.transport == "multicast":
        sock = net.multicast_receiver(args.group, args.iface)
        ready.write(b"J")
        rid = bytes.fromhex(args.round)

        def recv(timeout: float) -> bytes | None:
            sock.settimeout(max(timeout, 0.001))
            try:
                return sock.recv(65536)
            except OSError:
                return None

        out = datagram_storage_phase(recv, rid, args.strategy, key, guess, auth,
                                     net.DatagramFaults(json.loads(args.faults) if args.faults else None),
                                     window=args.window, idle=args.idle)
    else:
        try:
            sock = socket.create_connection(parse_addr(args.broadcast), timeout=30)
        except OSError:
            return 3
        sock.shutdown(socket.SHUT_WR)  # one-way: a subscriber never sends
        sock.settimeout(args.read_timeout)
        ready.write(b"J")

        def read(n: int) -> bytes:
            try:
                return sock.recv(n)
            except OSError:
                return b""

        out = storage_phase(read, args.chunk, args.strategy, key, guess, args.drop_after, auth)
    sock.close()
    if args.stats:
        ready.write(json.dumps(dict(out.stats, child_peak_kib=mem_kib().get("peak"))).encode())
    ready.close()
    if out.status == "complete":
        sys.stdout.buffer.write(out.carry)
        sys.stdout.buffer.flush()
        return 0
    return 3 if out.status == "incomplete" else 4


@dataclass
class GateResult:
    status: str
    carry: bytes = b""
    early: dict | None = None
    closed: float = 0.0
    side_bytes: int = 0
    stats: dict = field(default_factory=dict)


def gate(ctrl: Conn, child_args: list[str], child_secrets: dict, cap: int | None,
         on_join: Callable[[], None], count_side: bool) -> GateResult:
    """Run the storage phase in a child process and account for its output.

    Any control message that arrives while the child runs ends the round: the
    seed (or anything else) must not reach a participant whose storage phase is
    still open. With `count_side`, every byte the child writes (carry and join
    signal) counts toward `cap`.
    """
    r_fd, w_fd = os.pipe()
    cmd = [sys.executable, str(Path(__file__).resolve()), "_storage", "--ready-fd", str(w_fd)] + child_args
    child = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, pass_fds=(w_fd,))
    os.close(w_fd)
    child.stdin.write(json.dumps(child_secrets).encode())
    child.stdin.close()
    out, side = bytearray(), bytearray()
    out_fd = child.stdout.fileno()
    open_fds = {out_fd, r_fd}
    deadline = time.monotonic() + TIMEOUT
    joined = over = False

    def stop(status: str, early: dict | None = None) -> GateResult:
        child.kill()
        child.wait()
        return GateResult(status, early=early, closed=time.time())

    try:
        while open_fds:
            if ctrl.buffered():
                return stop("aborted", ctrl.recv())
            r, _, _ = select.select(list(open_fds) + [ctrl.sock], [], [],
                                    max(0.0, deadline - time.monotonic()))
            if not r:
                return stop("timeout")
            if ctrl.sock in r:
                return stop("aborted", ctrl.recv())
            for fd in r:
                if fd == ctrl.sock:
                    continue
                data = os.read(fd, 1 << 16)
                if not data:
                    open_fds.discard(fd)
                    continue
                (out if fd == out_fd else side).extend(data)
                if fd == r_fd and not joined:
                    joined = True
                    on_join()
                counted = len(out) + (len(side) if count_side else 0)
                if cap is not None and counted > cap:
                    over = True
                    child.kill()
                    open_fds.clear()
                    break
    finally:
        child.stdout.close()
        os.close(r_fd)
    rc = child.wait()
    closed = time.time()
    if over:
        return GateResult("over-budget", closed=closed)
    stats = {}
    if not count_side and len(side) > 1:
        try:
            stats = json.loads(bytes(side[1:]))
        except ValueError:
            stats = {}
    status = {0: "complete", 3: "incomplete", 4: "corrupt"}.get(rc, "failed")
    return GateResult(status, bytes(out) if status == "complete" else b"", None, closed,
                      len(side) if count_side else 0, stats)


# --------------------------------------------------------------------------
# Participants
# --------------------------------------------------------------------------

ABORT_REASONS = {
    "incomplete": "incomplete broadcast",
    "corrupt": "broadcast failed its integrity check",
    "timeout": "storage phase timed out",
    "failed": "storage process failed",
}


def probe_phase(recv: Callable[[float], bytes | None], rid: bytes, listen: float) -> StorageOutcome:
    """Collect one complete copy of round `rid` from whatever arrives, in any order."""
    return datagram_storage_phase(recv, rid, "full", window=listen, idle=listen, reorder_window=DATAGRAMS)


def try_replay(opened: dict, iface: str, rid: bytes, listen: float = 0.15) -> bytes | None:
    """What a recorder can still fetch after the deadline. Should be nothing.

    The probe is the adversary's best effort: it may join in the middle of a
    repeated broadcast, so it gets an unbounded reorder window (the 16-datagram
    limit protects honest receivers' memory, not the adversary's).
    """
    if opened["transport"] == "multicast":
        try:
            sock = net.multicast_receiver(opened["group"], iface)
        except OSError:
            return None

        def recv(timeout: float) -> bytes | None:
            sock.settimeout(max(timeout, 0.001))
            try:
                return sock.recv(65536)
            except OSError:
                return None

        out = probe_phase(recv, rid, listen)
        sock.close()
    else:
        try:
            sock = socket.create_connection(parse_addr(opened["broadcast"]), timeout=2)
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
    return carry.data if carry.round_id == rid else None


def verdict(d: dict, keep_plaintext: bool) -> dict:
    """Replace a plaintext by a local check against the expected test record.

    The harness learns whether a record was accepted and whether it was the
    exact record; the plaintext itself leaves the process only with
    --telemetry-plaintext (lab diagnostics).
    """
    out = dict(d)
    pt = d.get("plaintext")
    out["accepted"] = pt is not None
    out["record_ok"] = (pt == RECORD.hex()) if pt is not None else None
    if not keep_plaintext:
        out["plaintext"] = None
    return out


def journal(path: str | None, event: str, round_hex: str, seed_digest: str) -> None:
    """Append-only, fsync'd log of emissions and acceptances (independent of the ledger)."""
    if not path:
        return
    line = json.dumps({"event": event, "round": round_hex, "seed": seed_digest, "pid": os.getpid()})
    with open(path, "a") as f:
        f.write(line + "\n")
        f.flush()
        os.fsync(f.fileno())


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
        plaintext = xor(entry["ciphertext"], derive_pad(sample, entry["seed"])[:RECORD_BYTES]).hex()
    return {"held_blocks": held, "via_replay": via_replay, "plaintext": plaintext}


def participant_round(ctrl: Conn, opened: dict, args, keys: list[bytes] | None,
                      ledger: Ledger | None, creds: dict[str, bytes], memory: dict) -> dict:
    rid = bytes.fromhex(opened["round"])
    role, name = args.role, args.name
    honest = role in HONEST
    res = {"type": "RESULT", "round": opened["round"], "name": name, "role": role,
           "status": None, "reason": None, "carried_bytes": 0, "composition": {},
           "alarms": [], "plaintext": None, "ciphertext": None, "pad_inputs": None,
           "key_slot": opened.get("key_index", 0), "events": {"emit": 0, "accept": 0}}
    key = None
    index = opened.get("key_index")
    key_mode = opened["key_mode"]
    one_use = key_mode == "one-use"
    if honest:
        if type(index) is int and 0 <= index < len(keys):
            key = keys[index]
    else:
        res.update({"replay_probe": None, "recovery": "untested"})
    strategy = "honest" if honest else args.strategy
    if honest and key is None:
        # Join and drain both transports so peers can finish this round.
        strategy = "discard"
    child_args = ["--strategy", strategy, "--transport", opened["transport"]]
    if opened["transport"] == "multicast":
        child_args += ["--group", opened["group"], "--iface", args.iface, "--round", opened["round"],
                       "--window", str(opened.get("window", 5.0))]
        if opened.get("net_faults"):
            child_args += ["--faults", json.dumps(opened["net_faults"])]
    else:
        child_args += ["--broadcast", opened["broadcast"], "--chunk", str(args.chunk)]
        if args.drop_after is not None:
            child_args += ["--drop-after", str(args.drop_after)]
    if honest:
        child_args.append("--stats")
    child_secrets = {"key": key.hex() if key else None,
                     "auth": creds["broadcast"].hex() if honest else None}
    g = gate(ctrl, child_args, child_secrets, args.cap,
             lambda: ctrl.send({"type": "JOINED", "round": opened["round"], "name": name}),
             count_side=not honest)
    state, reason, carry = "committed", None, None
    if g.early is not None:
        state, reason = "aborted", f"{g.early.get('type', 'message').lower()} arrived before storage closed"
    elif strategy == "discard":
        state, reason = "aborted", "invalid sampling-key slot"
    elif g.status == "over-budget":
        state, reason = "aborted", f"carry exceeded the {args.cap}-byte cap; discarded"
    elif g.status != "complete":
        state, reason = "aborted", ABORT_REASONS.get(g.status, g.status)
    else:
        carry = parse_carry(g.carry)
        res["carried_bytes"] = len(g.carry) + g.side_bytes
        res["composition"] = carry.composition()
        if g.side_bytes:
            res["composition"]["join signal"] = g.side_bytes
        if carry.round_id != rid:
            state, reason = "aborted", "broadcast belongs to a different round"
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
    # honest receivers), reception statistics and when storage closed. No
    # offsets, no digests.
    ctrl.send({"type": "COMMIT", "round": opened["round"], "name": name,
               "status": "committed" if state == "committed" else "aborted",
               "reason": reason, "carried_bytes": res["carried_bytes"],
               "composition": res["composition"], "storage_closed_wall": g.closed,
               "net": g.stats})

    seed = None
    t_seed = t_ct = None
    pending_ct: dict | None = None
    seed_ctx = f"seed beacon->{role}"

    def snapshot() -> dict:
        res["pid"] = os.getpid()
        out = verdict(res, args.telemetry_plaintext)
        out["status"], out["reason"] = state, reason
        m = mem_kib()
        out["gate_peak_kib"], out["gate_rss_kib"] = m.get("peak"), m.get("rss")
        out["child_peak_kib"] = g.stats.get("child_peak_kib")
        return out

    def accept_ciphertext(msg: dict) -> None:
        nonlocal state, reason, carry
        inputs = (rid, carry.payload_digest, sha256(seed))
        conflict = ledger.conflict(*inputs)
        if conflict:
            state, reason = "aborted", f"duplicate: {conflict}"
            return
        # A failed attempt also spends the slot across restarts.
        ledger.consume(*inputs, one_use_key=index if one_use else None)
        pad = derive_pad(carry.data, seed)
        carry = None
        if msg.get("seed") != inputs[2].hex() or not record_mac.verifies(pad[RECORD_BYTES:], msg, seed):
            state, reason = "aborted", "ciphertext rejected: bad tag or seed"
            res["alarms"].append(reason)
            return
        plaintext = xor(bytes.fromhex(msg["ciphertext"]), pad[:RECORD_BYTES]).hex()
        journal(args.journal, "accept", rid.hex(), inputs[2].hex())
        res["events"]["accept"] += 1
        res["plaintext"] = plaintext
        res["pad_inputs"] = [x.hex() for x in inputs]
        now = time.monotonic()
        res["latency_ms"] = round(1000 * (now - t_seed), 3)  # seed arrival -> accepted
        res["ct_to_accept_ms"] = round(1000 * (now - (t_ct or now)), 3)
        state = "done"

    while True:
        msg = ctrl.recv(timeout=None)
        kind = msg["type"]
        if kind == "CLOSE":
            break
        if kind == "SYNC":  # lab plane: everything sent before this has been processed
            ctrl.send({"type": "SYNCED", "round": opened["round"], "name": name, "snapshot": snapshot()})
        elif kind == "PROBE" and not honest:
            # Storage has closed: can the broadcast still be fetched? It must not.
            entry["replay"] = try_replay(opened, args.iface, rid)
            res["replay_probe"] = "found" if entry["replay"] is not None else "none"
        elif kind == "SEED":
            if honest and not net.opens(msg, creds.get(f"beacon-{role}"), seed_ctx, net.SEED_FIELDS):
                res["alarms"].append("seed rejected: bad tag")
                continue
            try:
                srid, sval = bytes.fromhex(msg["round"]), bytes.fromhex(msg["seed"])
            except (KeyError, ValueError):
                res["alarms"].append("malformed seed ignored")
                continue
            if srid != rid or len(sval) != SEED_BYTES or msg.get("profile") != PROFILE_ID:
                res["alarms"].append("seed for another round ignored")
                continue
            if honest and not net.matches_schedule(msg, index, args.key_epoch, key_mode):
                # The beacon authenticated another key slot than the one this
                # receiver committed under: its sample is not this round's.
                res["alarms"].append("authenticated seed names another key schedule")
                if state in ("committed", "seeded"):
                    state, reason, seed = "aborted", "authenticated seed for a different key schedule", None
                continue
            if state == "committed":
                if ledger is not None and (c := ledger.conflict(seed_digest=sha256(sval))):
                    state, reason = "aborted", c
                    continue
                seed, state, t_seed = sval, "seeded", time.monotonic()
                if entry is not None:
                    entry["seed"] = sval
                if role == "alice":
                    inputs = (rid, carry.payload_digest, sha256(seed))
                    ledger.consume(*inputs, one_use_key=index if one_use else None)  # write-ahead
                    pad = derive_pad(carry.data, seed)
                    ct = xor(RECORD, pad[:RECORD_BYTES])
                    carry = None  # drop the sample: the pad is spent
                    res["pad_inputs"] = [x.hex() for x in inputs]
                    # The broadcast digest stays local: recorders get only the
                    # round id, seed, ciphertext (and key, in tests).
                    out = {"type": "CIPHERTEXT", "profile": PROFILE_ID, "round": rid.hex(),
                           "seed": inputs[2].hex(), "ciphertext": ct.hex(),
                           "key_slot": index, "key_epoch": args.key_epoch, "key_mode": key_mode}
                    try:
                        out["tag"] = record_mac.record_tag(pad[RECORD_BYTES:], out, seed)
                    except ValueError as exc:
                        state, reason = "aborted", str(exc)
                        continue
                    res["ciphertext"] = ct.hex()
                    journal(args.journal, "emit", rid.hex(), inputs[2].hex())
                    res["events"]["emit"] += 1
                    ctrl.send(out)
                    state = "done"
                elif role == "bob" and pending_ct is not None:
                    accept_ciphertext(pending_ct)
                    pending_ct = None
            elif state in ("seeded", "done"):
                res["alarms"].append("seed delivered twice")
                if role == "bob" and state == "seeded":
                    state, reason, seed = "aborted", "seed delivered twice", None
            else:
                res["alarms"].append("seed ignored after abort")
        elif kind == "CIPHERTEXT":
            if not honest:
                if msg.get("round") == rid.hex():
                    try:
                        entry["ciphertext"] = bytes.fromhex(msg["ciphertext"])
                    except (KeyError, ValueError):
                        pass
                continue
            if role != "bob":
                continue
            if msg.get("round") != rid.hex() or msg.get("profile") != PROFILE_ID:
                res["alarms"].append("ciphertext for another round ignored")
                continue
            if not net.matches_schedule(msg, index, args.key_epoch, key_mode):
                res["alarms"].append("ciphertext names another key schedule")
                if state in ("committed", "seeded"):
                    state, reason = "aborted", "ciphertext for a different key schedule"
                continue
            if state == "committed":  # arrived before the seed: hold it
                if pending_ct is None:
                    pending_ct, t_ct = msg, time.monotonic()
                elif pending_ct != msg:
                    state, reason = "aborted", "two different ciphertext candidates"
                continue
            if state == "seeded":
                t_ct = time.monotonic()
                accept_ciphertext(msg)
            elif state == "done":
                res["alarms"].append("duplicate ciphertext ignored")
            else:
                res["alarms"].append(f"ciphertext ignored ({state})")
        elif kind == "DISCLOSE" and not honest:  # one-use trials: this round's key only
            res.update(recorder_recover(entry, bytes.fromhex(msg["key"])))  # verdict() in snapshot
            res["recovery"] = "after this round's commitment"
            memory.pop(str(opened["index"]), None)  # one-use: nothing later needs this round
    return snapshot()


def trial_metadata(args) -> dict:
    """Identify the checkout and networking settings used by this role."""
    try:
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=HERE,
                                         stderr=subprocess.PIPE, text=True).strip()
        changes = subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=all", "--", "."],
            cwd=HERE, stderr=subprocess.PIPE)
    except (FileNotFoundError, subprocess.CalledProcessError):
        raise SystemExit("--trial-metadata needs a readable Git checkout and git on PATH") from None
    return {"host": socket.gethostname(), "commit": commit, "dirty_scripts": bool(changes),
            "interface_ipv4": getattr(args, "iface", None), "pace_us": getattr(args, "pace_us", None)}


def participant_main(args) -> int:
    keys = ledger = None
    args.dupe_slots = set()
    creds: dict[str, bytes] = {}
    if args.role in HONEST:
        try:
            creds = net.require_creds(args.creds, args.role)
        except (ValueError, OSError) as e:
            raise SystemExit(f"{args.name}: {e}") from None
    ctrl = connect(args.coordinator)
    ctrl.send({"type": "HELLO", "name": args.name, "role": args.role,
               "trial": trial_metadata(args) if args.trial_metadata else None})
    if args.role in HONEST:
        try:
            keys = load_keys(Path(args.key_file).read_bytes())
        except KeyFileError as e:
            raise SystemExit(f"{args.name}: {e}") from None
        # One-use rounds on a slot whose value repeats are refused at commit.
        args.dupe_slots = duplicate_slots(keys)
        if any(k in keys for k in creds.values()):
            raise SystemExit("credentials must be independent of the sampling key")
        ledger = Ledger(args.ledger)
    memory: dict[str, dict] = {}  # recorders: what survives across rounds
    try:
        while True:
            msg = ctrl.recv(timeout=None)
            if msg["type"] == "BYE":
                return 0
            if msg["type"] == "OPEN":
                ctrl.send(participant_round(ctrl, msg, args, keys, ledger, creds, memory))
            elif msg["type"] == "FINAL_DISCLOSE" and args.role == "recorder":
                # Key reuse: the key arrives only after the final commitment.
                key = bytes.fromhex(msg["key"])
                send_final(ctrl, args.name, {i: verdict(recorder_recover(e, key), args.telemetry_plaintext)
                                             for i, e in memory.items()})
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


def _send_datagrams(sock: socket.socket, group: tuple[str, int], dgrams: list[bytes], pace_us: int) -> None:
    for d in dgrams:
        sock.sendto(d, group)
        if pace_us:
            time.sleep(pace_us / 1e6)


def broadcaster_main(args) -> int:
    try:
        auth = net.require_creds(args.creds, "broadcaster")["broadcast"]
    except (ValueError, OSError) as e:
        raise SystemExit(f"broadcaster: {e}") from None
    ctrl = connect(args.coordinator)
    ctrl.send({"type": "HELLO", "name": "broadcaster", "role": "broadcaster",
               "trial": trial_metadata(args) if args.trial_metadata else None})
    mcast = net.multicast_sender(args.iface) if args.iface else None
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
        truncate = msg.get("truncate_payload")
        if msg["transport"] == "multicast":
            group = net.parse_group(msg["group"])
            dgrams = net.make_datagrams(PROFILE_ID, rid, payload, auth)
            if truncate:
                dgrams = [d for i, d in enumerate(dgrams) if i * net.DG_PAYLOAD < truncate]
            ctrl.send({"type": "READY", "round": rid.hex()})
            go = ctrl.recv(timeout=None)
            assert go["type"] == "GO"
            _send_datagrams(mcast, group, dgrams, args.pace_us)
            sent_bytes, subscribers, delivered = sum(map(len, dgrams)), None, None
            if args.fault_leak:  # test-only: keep repeating the broadcast after the deadline
                stop = threading.Event()

                def repeat(dg=dgrams, ev=stop, grp=group):
                    while not ev.wait(0.02):
                        _send_datagrams(mcast, grp, dg, 0)

                t = threading.Thread(target=repeat, daemon=True)
                t.start()
                leak = (t, stop)
        else:
            data = build_frame(rid, payload, auth)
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
                c.settimeout(30)
                conns.append(c)
            go = ctrl.recv(timeout=None)
            assert go["type"] == "GO"
            limit = HEADER.size + truncate if truncate else len(data)
            delivered = _send_frame(conns, data[:limit], args.send_chunk)
            for c in conns:
                c.close()
            sent_bytes, subscribers = limit, len(conns)
            if args.fault_leak:
                stop = threading.Event()

                def serve(ls=lst, frame=data, ev=stop):
                    ls.settimeout(0.05)
                    while not ev.is_set():
                        try:
                            c2, _ = ls.accept()
                        except OSError:
                            continue
                        with c2:
                            try:
                                c2.sendall(frame)
                            except OSError:
                                pass
                    ls.close()

                t = threading.Thread(target=serve, daemon=True)
                t.start()
                leak = (t, stop)
            else:
                lst.close()
        retained = BROADCAST_BYTES if args.fault_leak else 0
        if args.fault_retain:  # test-only: lets the harness replay a broadcast
            last_payload = payload
            retained = BROADCAST_BYTES
        payload_digest = sha256(payload)
        del payload
        ctrl.send({"type": "SENT", "round": rid.hex(), "broadcast": payload_digest.hex(),
                   "sent_bytes": sent_bytes, "subscribers": subscribers, "delivered": delivered,
                   "retained_bytes": retained})


# --------------------------------------------------------------------------
# Coordinator: harness, seed beacon, relay and network adversary
# --------------------------------------------------------------------------


@dataclass
class Plan:
    index: int
    round_id: bytes
    mode: str = "live"  # "live" | "vector"
    seed: bytes | None = None  # None: draw fresh after the storage phase closes
    replay_payload: bool = False
    truncate_payload: int | None = None
    seed_fault: str | None = None  # "early" | "wrong-round" | "double" | "malformed-tag"
    kill: tuple[str, str] | None = None  # (victim, point)
    key_index: int = 0
    faults: dict = field(default_factory=dict)  # soak: network adversary actions
    # Key-slot disagreement (fault): {receiver: slot} sent in that receiver's OPEN;
    # with beacon_follows_open the beacon also seals that receiver's seed with it.
    open_slots: dict = field(default_factory=dict)
    beacon_follows_open: bool = False


KEY_MODES = ("one-use", "reuse")
SEED_ACTIONS = ("drop", "tamper", "dup", "replay-old", "delay")
CT_ACTIONS = ("drop", "tamper", "dup", "replay-old", "forge")
BENIGN = {"seed": {"replay-old", "delay"}, "ct": {"dup", "replay-old"},
          "dgram": {"dup", "reorder"}}


# Tags that are not the canonical 64 lowercase hex digits; none may raise.
MALFORMED_TAGS = ("\u00e9" * 64, "\u00e9", "A" * 64, "0" * 63, "0" * 65, " " * 64, 7, None, ["00"] * 32,
                  {"tag": "00"})


def _flip_hex(text: str, rng: random.Random) -> str:
    i = rng.randrange(len(text))
    c = "0" if text[i] != "0" else "1"
    return text[:i] + c + text[i + 1 :]


class Coordinator:
    """The harness, the seed beacon, the ciphertext relay and the network adversary.

    Key schedules (test-only disclosure to the recorders):
    * one-use: every round has its own independently drawn key, disclosed
      right after that round's commitments (independent `RecordMAC.record_bsm`
      trials);
    * reuse: one key for every round, disclosed only after the final
      commitment (`RecordMAC.record_reuse`).
    """

    def __init__(self, listen: str, keys: list[bytes] | None, key_mode: str, disclose: bool,
                 creds: dict[str, bytes], transport: str, group: str, key_epoch: str = "0"):
        host, port = parse_addr(listen)
        self.server = socket.create_server((host, port))
        self.addr = f"{host}:{self.server.getsockname()[1]}"
        self.peers: dict[str, Conn] = {}
        self.peer_hosts: dict[str, str] = {}
        self.trial_hosts: dict[str, dict] = {}
        self.keys = keys
        self.key_mode = key_mode
        self.disclose = disclose and bool(keys)
        self.creds = creds
        self.key_epoch = key_epoch
        self.transport = transport
        self.group = group
        self.hooks: dict[str, Callable[[str], None]] = {}
        self.last_seed: bytes | None = None
        self.prev: dict[str, dict] = {}  # last authentic seed per receiver, last ciphertext
        self.events: list[dict] = []
        self.rng = random.Random()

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
            if hello.get("trial"):
                self.trial_hosts[hello["name"]] = dict(hello["trial"], management_peer=peer[0])

    def drop(self, name: str) -> None:
        conn = self.peers.pop(name, None)
        if conn:
            conn.close()

    def send(self, name: str, msg: dict) -> None:
        if name in self.peers:
            self.peers[name].send(msg)

    def broadcast_to(self, names, msg) -> None:
        for n in names:
            self.send(n, msg)

    def seed_for(self, name: str, round_id: bytes, seed: bytes, slot: int) -> dict:
        msg = {"type": "SEED", "profile": PROFILE_ID, "round": round_id.hex(), "seed": seed.hex(),
               "key_slot": slot, "key_epoch": self.key_epoch, "key_mode": self.key_mode}
        if name in HONEST:
            msg = net.seal(msg, self.creds[f"beacon-{name}"], f"seed beacon->{name}", net.SEED_FIELDS)
        return msg

    def kill(self, name: str, point: str, results: dict, last: dict | None) -> None:
        self.hooks["kill"](name)
        self.drop(name)
        snap = dict(last or {"name": name, "role": name, "alarms": [], "plaintext": None,
                             "accepted": False, "record_ok": None, "events": {"emit": 0, "accept": 0},
                             "ciphertext": None, "pad_inputs": None, "carried_bytes": 0,
                             "composition": {}})
        snap["status"], snap["reason"] = "killed", f"killed {point}"
        results[name] = snap

    def sync(self, name: str, collect: list | None = None) -> dict | None:
        """Lab plane: returns once `name` has processed everything sent so far."""
        if name not in self.peers:
            return None
        self.send(name, {"type": "SYNC"})
        while True:
            m = self.peers[name].recv()
            if m["type"] == "SYNCED":
                return m["snapshot"]
            if collect is not None:
                collect.append(m)

    def run_round(self, plan: Plan) -> dict:
        names = [n for n in ROLES if n in self.peers]
        recorders = [n for n in names if n.startswith("recorder")]
        f = plan.faults
        rng = random.Random(f.get("rng", plan.index))
        b = self.peers["broadcaster"]
        rid = plan.round_id
        b.send({"type": "PREPARE", "round": rid.hex(), "index": plan.index, "mode": plan.mode,
                "transport": self.transport, "group": self.group,
                "subscribers": len(names), "replay": plan.replay_payload,
                "truncate_payload": plan.truncate_payload,
                "accept_timeout": 3 if plan.seed_fault == "early" else 30})
        ready = b.recv()
        addr = None
        if self.transport == "tcp":
            addr = f"{ready.get('host') or self.peer_hosts['broadcaster']}:{ready['port']}"
        t0 = time.monotonic()
        for n in names:
            self.send(n, {"type": "OPEN", "round": rid.hex(), "index": plan.index,
                          "key_index": plan.open_slots.get(n, plan.key_index), "key_mode": self.key_mode,
                          "transport": self.transport,
                          "broadcast": addr, "group": self.group,
                          "net_faults": f.get("dgram", {}).get(n)})
        seed, seed_source = None, "early (fault)"
        if plan.seed_fault == "early":  # fault: seed exists while storage is open
            seed = secrets.token_bytes(SEED_BYTES)
            for n in names:
                self.send(n, self.seed_for(n, rid, seed, plan.key_index))
        commits, commit_ms, joined, arrived = {}, {}, [], {}
        for n in names:
            m = self.peers[n].recv()
            if m["type"] == "JOINED":
                joined.append(n)
            else:
                commits[n], arrived[n] = m, time.time()
                commit_ms[n] = round(1000 * (time.monotonic() - t0), 3)
        b.send({"type": "GO"})
        for n in joined:
            commits[n], arrived[n] = self.peers[n].recv(), time.time()
            commit_ms[n] = round(1000 * (time.monotonic() - t0), 3)
        for n in names:
            self.log("commit", n, plan.index, plan.key_index)
        sent = b.recv()
        arrived["broadcaster"] = time.time()
        t_reports = time.monotonic()  # coordinator has every COMMIT and SENT
        # Storage is closed. Before the seed exists, the recorders probe whether
        # the broadcast can still be fetched (a replay source).
        self.broadcast_to(recorders, {"type": "PROBE", "round": rid.hex()})
        for n in recorders:
            self.log("probe", n, plan.index, None)
        results: dict[str, dict] = {}
        snaps: dict[str, dict] = {}
        if plan.kill and plan.kill[1] == "after-commit":
            self.kill(plan.kill[0], "after its storage commitment", results, None)
        timing = {"seed_ms_after_last_report": None, "seed_ms_after_last_child_exit": None}
        delayed: list[dict] = []
        actions = {"seed": {}, "ct": None}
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
            for n in names:
                if n not in self.peers:
                    continue
                seed_round = secrets.token_bytes(ROUND_ID_BYTES) if plan.seed_fault == "wrong-round" else rid
                slot = plan.open_slots.get(n, plan.key_index) if plan.beacon_follows_open else plan.key_index
                msg = self.seed_for(n, seed_round, seed, slot)
                act = f.get("seed", {}).get(n) if n in HONEST else None
                actions["seed"][n] = act
                out = [msg]
                if act == "drop":
                    out = []
                elif act == "tamper":
                    out = [dict(msg, seed=_flip_hex(msg["seed"], rng))]
                elif act == "dup":
                    out = [msg, msg]
                elif act == "replay-old" and n in self.prev:
                    out = [self.prev[n], msg]
                elif act == "delay":
                    delayed.append(msg)
                    out = []
                if plan.seed_fault == "double":
                    out = out + [msg]
                if plan.seed_fault == "malformed-tag" and n in HONEST:
                    # Malformed tags first, then the valid seed: each must be an ordinary rejection.
                    out = [dict(msg, tag=bad) for bad in MALFORMED_TAGS] + out
                for m in out:
                    self.send(n, m)
                if n in HONEST:
                    self.prev[n] = msg
        self.last_seed = seed
        alice_msgs: list[dict] = []
        if "alice" in self.peers and commits.get("alice", {}).get("status") == "committed":
            snaps["alice"] = self.sync("alice", alice_msgs)
        cts = [m for m in alice_msgs if m["type"] == "CIPHERTEXT"]
        alice_out = cts[0] if cts else None  # every emission is counted below; a second one fails the run
        if plan.kill and plan.kill == ("alice", "after-emit") and "alice" in self.peers:
            self.kill("alice", "after emitting its ciphertext", results, snaps.get("alice"))
        # Relay: recorders see Alice's message as sent; Bob's copy passes the adversary.
        if alice_out:
            self.broadcast_to(recorders, alice_out)
        act = f.get("ct")
        actions["ct"] = act
        to_bob: list[dict] = []
        if alice_out:
            to_bob = [alice_out]
            if act == "drop":
                to_bob = []
            elif act == "tamper":
                to_bob = [dict(alice_out, ciphertext=_flip_hex(alice_out["ciphertext"], rng))]
            elif act == "dup":
                to_bob = [alice_out, alice_out]
            elif act == "replay-old" and "ct" in self.prev:
                to_bob = [self.prev["ct"], alice_out]
        if act == "forge" and alice_out:
            # Present a wrong tag for this context before its valid copy.
            to_bob.insert(0, dict(alice_out, tag=_flip_hex(alice_out["tag"], rng)))
        for m in to_bob:
            self.send("bob", m)
        for m in delayed:  # Bob's seed after the ciphertext (reordering)
            self.send("bob", m)
        if alice_out:
            self.prev["ct"] = alice_out
        if plan.kill and plan.kill == ("bob", "after-accept") and "bob" in self.peers:
            snaps["bob"] = self.sync("bob")
            self.kill("bob", "after processing the ciphertext", results, snaps["bob"])
        if self.disclose and self.key_mode == "one-use":  # test only
            self.broadcast_to(recorders, {"type": "DISCLOSE", "round": rid.hex(),
                                          "key": self.keys[plan.key_index].hex()})
            for n in recorders:
                self.log("disclose", n, plan.index, plan.key_index)
        live = [n for n in names if n in self.peers]
        self.broadcast_to(live, {"type": "CLOSE", "round": rid.hex()})
        for n in live:
            results[n] = self.peers[n].recv()
        return {"index": plan.index, "round": rid.hex(), "mode": plan.mode, "transport": self.transport,
                "key_index": plan.key_index, "seed_fault": plan.seed_fault,
                "replay_payload": plan.replay_payload, "truncate_payload": plan.truncate_payload,
                "faults": f, "kill": plan.kill, "alice_emissions": len(cts),
                "open_slots": plan.open_slots, "beacon_follows_open": plan.beacon_follows_open,
                "actions": actions, "broadcast": sent["broadcast"], "sent_bytes": sent["sent_bytes"],
                "broadcaster_retained_bytes": sent["retained_bytes"],
                "seed_sha256": sha256(seed).hex() if seed else None,
                "seed_source": seed_source, **timing,
                "commits": commits, "commit_ms": commit_ms, "arrived_wall": arrived,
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
# Scenarios and soak plans
# --------------------------------------------------------------------------

SCENARIOS = ("clean", "early-seed", "wrong-round-seed", "double-seed", "malformed-seed-tag", "truncate", "bob-loss",
             "replay", "restart-alice", "restart-bob-reject", "replay-frame", "overflow", "leak-replay", "slot-mismatch", "invalid-slot")
REPLAY_SCENARIOS = ("replay", "restart-alice", "restart-bob-reject", "replay-frame")


def make_plans(scenario: str, rounds: int, vectors: bool, key_mode: str) -> list[Plan]:
    mode = "vector" if vectors else "live"

    def fresh(i: int) -> Plan:
        return Plan(i, vector_round_id(i) if vectors else secrets.token_bytes(ROUND_ID_BYTES), mode,
                    seed=vector_seed(i) if vectors else None)

    if scenario in ("clean", "leak-replay", "overflow", "bob-loss"):
        plans = [fresh(i) for i in range(rounds)]
        if scenario == "bob-loss":  # Bob's path loses the last datagram (or frame byte)
            for p in plans:
                p.faults = {"dgram": {"bob": {"drop_arrivals": [DATAGRAMS - 1]}}}
    elif scenario in ("early-seed", "wrong-round-seed", "double-seed"):
        plans = [fresh(0)]
        plans[0].seed_fault = scenario.removesuffix("-seed")
    elif scenario == "malformed-seed-tag":
        plans = [fresh(0), fresh(1)]  # round 1 is clean: the same processes must still serve it
        plans[0].seed_fault = "malformed-tag"
    elif scenario == "truncate":
        plans = [fresh(0)]
        plans[0].truncate_payload = BROADCAST_BYTES // 2
    elif scenario in ("replay", "restart-alice", "restart-bob-reject"):
        first = fresh(0)
        if scenario == "restart-alice":
            first.kill = ("alice", "after-emit")
        if scenario == "restart-bob-reject":
            first.faults = {"ct": "forge"}
            first.kill = ("bob", "after-accept")
        # second round reuses the round id, the broadcast and the seed
        plans = [first, Plan(1, first.round_id, mode, seed=None, replay_payload=True)]
    elif scenario == "replay-frame":
        again = fresh(1)
        again.replay_payload = True  # fresh round id and seed, recycled broadcast
        plans = [fresh(0), again]
    elif scenario == "invalid-slot":
        plans = [fresh(0), fresh(1)]
        plans[0].open_slots["bob"] = -1
    elif scenario == "slot-mismatch":
        # A receiver's OPEN names a spare slot (3) instead of the round's. Round 1:
        # the beacon seals the true slot (Bob's seed check fails). Round 2: the
        # beacon follows Bob's OPEN (his ciphertext check fails). Round 3: Alice is
        # the victim and the beacon follows her OPEN (Bob rejects her ciphertext).
        plans = [fresh(0), fresh(1), fresh(2)]
        for p, victim, follow in zip(plans, ("bob", "bob", "alice"), (False, True, True)):
            p.open_slots, p.beacon_follows_open = {victim: 3}, follow
    else:
        raise ValueError(scenario)
    for p in plans:
        p.key_index = p.index if key_mode == "one-use" else 0
    return plans


def make_soak_plans(rounds: int, rng: random.Random, fault_rate: float, kill_rate: float) -> list[Plan]:
    """Each round: no fault, or one or two network faults, and sometimes a kill."""
    kinds = ["dgram-loss", "dgram-tamper", "dgram-dup", "dgram-reorder",
             *(f"seed-{a}" for a in SEED_ACTIONS), *(f"ct-{a}" for a in CT_ACTIONS),
             "slot-honest", "slot-consistent"]
    kills = [("alice", "after-commit"), ("alice", "after-emit"), ("bob", "after-commit"),
             ("bob", "after-accept")]
    plans = []
    for i in range(rounds):
        p = Plan(i, secrets.token_bytes(ROUND_ID_BYTES), key_index=i)
        f: dict = {"rng": rng.randrange(1 << 30)}
        if rng.random() < fault_rate:
            for kind in rng.sample(kinds, rng.choice((1, 1, 2))):
                where, _, what = kind.partition("-")
                if where == "dgram":
                    victim = rng.choice(HONEST)
                    rate = {"loss": 0.01, "tamper": 0.01, "dup": 0.05, "reorder": 0.05}[what]
                    f.setdefault("dgram", {})[victim] = {"seed": rng.randrange(1 << 30), what: rate}
                elif where == "seed":
                    victim = "bob" if what == "delay" else rng.choice(HONEST)
                    f.setdefault("seed", {})[victim] = what
                elif where == "slot":  # OPEN names the spare slot `rounds` for one receiver
                    p.open_slots = {rng.choice(HONEST): rounds}
                    p.beacon_follows_open = what == "consistent"
                else:
                    f["ct"] = what
        if rng.random() < kill_rate:
            p.kill = rng.choice(kills)
        p.faults = f
        plans.append(p)
    return plans


def benign(report: dict) -> bool:
    """Rounds whose faults must not prevent delivery (the liveness half of the gate)."""
    if report["kill"] or report.get("open_slots"):
        return False
    f = report["faults"]
    for victim_spec in f.get("dgram", {}).values():
        if any(k in victim_spec for k in ("loss", "tamper", "drop_arrivals")):
            return False
    if any(a not in BENIGN["seed"] for a in f.get("seed", {}).values()):
        return False
    if f.get("ct") and f["ct"] not in BENIGN["ct"]:
        return False
    return not (report["seed_fault"] or report["truncate_payload"] or report["replay_payload"])


def resolve_key_mode(requested: str | None, scenario: str, vectors: bool) -> str:
    if vectors or scenario in REPLAY_SCENARIOS:
        # Vector keys are public; replay tests are about reusing one key.
        if requested == "one-use":
            raise SystemExit("--vectors and the replay scenarios use --key-mode reuse")
        return "reuse"
    return requested or "one-use"


# --------------------------------------------------------------------------
# Acceptance checks
# --------------------------------------------------------------------------


def integrity_checks(reports: list[dict], check) -> None:
    """Zero silently corrupted and zero duplicate accepted records, across restarts."""
    rec = RECORD.hex()
    accepted = [r["results"]["bob"] for r in reports if r["results"].get("bob", {}).get("accepted")]
    bad = [b for b in accepted if not b.get("record_ok")]
    check("zero silently corrupted records: every plaintext Bob accepted is the exact record",
          not bad, f"{len(accepted)} accepted, {len(bad)} wrong")
    rounds = [b["pad_inputs"][0] for b in accepted]
    pads = [tuple(b["pad_inputs"]) for b in accepted]
    check("zero duplicate accepted records (no round or pad accepted twice)",
          len(set(rounds)) == len(rounds) and len(set(pads)) == len(pads),
          f"{len(accepted)} acceptances, {len(set(rounds))} distinct rounds")
    alice_inputs = []
    for r in reports:
        a = r["results"].get("alice", {})
        if a.get("pad_inputs"):
            alice_inputs.append(tuple(a["pad_inputs"]))
    reused = any(len({t[i] for t in alice_inputs if t[i] is not None})
                 != len([t for t in alice_inputs if t[i] is not None]) for i in range(3))
    check("no round, broadcast or seed was used for two ciphertexts", not reused,
          f"{len(alice_inputs)} ciphertexts")
    relayed = [r.get("alice_emissions", 0) for r in reports]
    local = [max(r["results"][n].get("events", {}).get(e, 0) for n, e in (("alice", "emit"), ("bob", "accept"))
                 if n in r["results"]) for r in reports if any(n in r["results"] for n in HONEST)]
    check("no round had two emissions (relay count) or two acceptances (per-process count)",
          max(relayed, default=0) <= 1 and max(local, default=0) <= 1,
          f"{sum(relayed)} ciphertexts relayed")


def journal_checks(reports: list[dict], journals: dict | None, check) -> None:
    """Count emissions and acceptances from Alice's and Bob's own fsync'd journals.

    The journals survive kills and restarts, so a second release in any round,
    by any incarnation of a receiver, is counted even if no report shows it.
    """
    if journals is None:
        check("journaled events: no round has two emissions or two acceptances", None,
              "untested: the receivers' journals are not available to this coordinator")
        return
    emits = Counter(e["round"] for e in journals.get("alice", []) if e.get("event") == "emit")
    accepts = Counter(e["round"] for e in journals.get("bob", []) if e.get("event") == "accept")
    dup = [r[:8] for r, n in (emits + accepts).items() if (emits[r] > 1 or accepts[r] > 1)]
    check("journaled events: no round has two emissions or two acceptances (across restarts)",
          not dup, f"{sum(emits.values())} emissions, {sum(accepts.values())} acceptances journaled"
          + (f"; DUPLICATES in rounds {dup[:5]}" if dup else ""))
    reported = sum(1 for r in reports if r["results"].get("bob", {}).get("accepted"))
    relayed = sum(r.get("alice_emissions", 0) for r in reports)
    check("journals agree with the harness (acceptances reported, emissions relayed)",
          reported == sum(accepts.values()) and relayed == sum(emits.values()),
          f"acceptances {sum(accepts.values())} journaled / {reported} reported; "
          f"emissions {sum(emits.values())} journaled / {relayed} relayed")


def read_journal(path: Path) -> list[dict]:
    events = []
    if path.exists():
        for line in path.read_text().splitlines():
            try:
                events.append(json.loads(line))
            except ValueError:
                events.append({"event": "unparseable"})  # a torn last line after a kill
    return events


def evaluate(scenario: str, reports: list[dict], events: list[dict],
             key_mode: str, journals: dict | None = None) -> list[tuple[str, bool | None, str]]:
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
        leaked = [x for x in attempted if x.get("record_ok")]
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
    integrity_checks(reports, check)
    if scenario != "soak":
        journal_checks(reports, journals, check)
    honest_commits = [r["commits"][n] for r in reports for n in HONEST
                      if r["commits"].get(n, {}).get("status") == "committed"]
    check("honest receivers' feedback is key-independent (constant carry size)",
          all(c["carried_bytes"] == HONEST_CARRY_BYTES for c in honest_commits))

    def ct_count(r):
        return 1 if r["alice"] else 0

    accepted = [x["bob"] for x in res if x.get("bob", {}).get("accepted")]
    if scenario in ("clean", "overflow"):
        n_ok = sum(1 for x in res if x["bob"].get("record_ok"))
        check("Bob recovered the fixed record in every round", n_ok == len(reports),
              f"{n_ok}/{len(reports)} rounds")
        if scenario == "clean":
            committed = all(r["commits"][n]["status"] == "committed"
                            for r in reports for n in ROLES if n.startswith("recorder") and n in r["commits"])
            check("both recorders committed in every round (the negative control is valid)", committed)
        if "recorder-control" in res[0]:
            tried = [x["recorder-control"] for x in res if x["recorder-control"]["recovery"] != "untested"]
            n_c = sum(1 for x in tried if x.get("record_ok"))
            check("full-recording control reconstructed the pad after key disclosure",
                  (n_c == len(reports)) if tried else None,
                  f"{n_c}/{len(reports)} rounds" if tried else "untested: no key disclosure")
        if reports[0]["mode"] == "vector":
            ok = all(sha256(bytes.fromhex(r["alice"]["ciphertext"])).hex() == vector(r["index"])["ciphertext_sha256"] for r in reports)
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
        check("every receiver gave the same feedback for the incomplete broadcast", len(fb) == 1, str(fb))
    if scenario == "bob-loss":
        check("Bob accepted no plaintext from an incomplete broadcast", not accepted)
        check("Alice still emitted her ciphertexts", sum(ct_count(r) for r in reports) == len(reports))
    if scenario in REPLAY_SCENARIOS:
        first, second = res[0], res[1]
        if scenario != "restart-bob-reject":
            check("round 1 delivered the record", bool(first["bob"].get("record_ok")))
        check("the replayed round produced no ciphertext", ct_count(reports[1]) == 0,
              f"Alice: {second['alice']['reason']}")
        check("the replayed round produced no accepted plaintext", not second["bob"].get("accepted"),
              f"Bob: {second['bob']['reason']}")
        if scenario == "restart-alice":
            check("Alice was restarted after emitting round 1's ciphertext",
                  first["alice"]["status"] == "killed")
    if scenario == "restart-bob-reject":
        check("Bob refused the valid copy after the failed attempt", not accepted
              and "ciphertext rejected: bad tag or seed" in res[0]["bob"]["alarms"])
        check("Bob reloaded the consumed round after restart",
              res[0]["bob"]["status"] == "killed" and res[1]["bob"]["reason"] == "round already consumed")
    if scenario == "malformed-seed-tag":
        for n in ("alice", "bob"):
            first, second = res[0][n], res[1][n]
            rejected = first["alarms"].count("seed rejected: bad tag")
            check(f"{n} rejected every malformed seed tag without failing", rejected == len(MALFORMED_TAGS),
                  f"{rejected}/{len(MALFORMED_TAGS)} rejections")
            check(f"the same {n} process served both rounds", first.get("pid") == second.get("pid"))
        check("both rounds delivered the record", all(r["bob"].get("record_ok") for r in res))
    if scenario == "invalid-slot":
        before, after = (r["bob"] for r in res)
        check("invalid slot refused without storing or accepting", before["reason"] == "invalid sampling-key slot"
              and before["carried_bytes"] == 0 and not before["accepted"])
        check("same Bob recovered the next round", before["pid"] == after["pid"] and after["record_ok"])
    if scenario == "slot-mismatch":
        expect = ["authenticated seed for a different key schedule",
                  "ciphertext for a different key schedule",
                  "ciphertext for a different key schedule"]
        got = [x["bob"]["reason"] for x in res]
        check("Bob accepted nothing when a receiver committed under another key slot", not accepted)
        check("each disagreement was caught by the authenticated slot binding", got == expect, str(got))
    return checks


def pct(values: list[float], q: float) -> float | None:
    if not values:
        return None
    values = sorted(values)
    return round(values[min(len(values) - 1, int(q * len(values)))], 3)


def soak_summary(reports: list[dict], events: list[dict], key_mode: str,
                 journals: dict | None = None, *, verify_control: bool) -> tuple[dict, list]:
    checks: list[tuple[str, bool | None, str]] = []

    def check(name: str, ok: bool | None, detail: str = "") -> None:
        checks.append((name, ok if ok is None else bool(ok), detail))

    integrity_checks(reports, check)
    journal_checks(reports, journals, check)
    delivered = [r for r in reports if r["results"].get("bob", {}).get("record_ok")]
    ben = [r for r in reports if benign(r)]
    ben_ok = [r for r in ben if r in delivered]
    check("every round with only benign faults delivered the record (liveness)",
          len(ben_ok) == len(ben), f"{len(ben_ok)}/{len(ben)} benign rounds")
    full = evaluate("soak", reports, events, key_mode)
    for name, ok, detail in full:
        if name.startswith(("bounded recorder", "replay probe", "no key reached")):
            checks.append((name, ok, detail))
    if verify_control:
        # The full recorder receives the original transcript, even when Bob's delivery fails.
        eligible = [r for r in reports if r["alice"] and r["alice"].get("key_slot") == r["key_index"]]
        results = [r["results"].get("recorder-control", {}) for r in eligible]
        missing = sum(1 for x in results if x.get("recovery", "untested") == "untested")
        ok = sum(1 for r, x in zip(eligible, results)
                 if r["commits"].get("recorder-control", {}).get("status") == "committed" and x.get("record_ok"))
        check("full-recording control reconstructed the record in every eligible round",
              (ok == len(eligible) and not missing) if eligible else None,
              f"{ok}/{len(eligible)} eligible rounds (Alice emitted under the round's key)"
              + (f"; {missing} results missing" if missing else ""))
    else:
        check("full-recording control reconstructed the record in every eligible round",
              None, "control or disclosure disabled")
    causes = Counter()
    for r in reports:
        if r in delivered:
            continue
        bob = r["results"].get("bob", {})
        alice = r["results"].get("alice", {})
        if r["kill"] and r["kill"][1] == "after-commit":  # later kills cannot block delivery alone
            causes[f"kill {r['kill'][0]} {r['kill'][1]}"] += 1
        elif r["commits"].get("alice", {}).get("status") != "committed":
            causes[f"alice: {r['commits'].get('alice', {}).get('reason')}"] += 1
        elif r["commits"].get("bob", {}).get("status") != "committed":
            causes[f"bob: {r['commits'].get('bob', {}).get('reason')}"] += 1
        elif not alice.get("ciphertext"):
            causes["alice: no valid seed" + (f" ({r['actions']['seed'].get('alice')})"
                                             if r["actions"]["seed"].get("alice") else "")] += 1
        else:
            causes[f"bob: {bob.get('reason') or 'no valid ciphertext or seed'}"
                   + (f" (ct {r['actions']['ct']})" if r["actions"]["ct"] else "")
                   + (f" (seed {r['actions']['seed'].get('bob')})" if r["actions"]["seed"].get("bob") else "")] += 1
    lat = [r["results"]["bob"]["latency_ms"] for r in delivered if "latency_ms" in r["results"]["bob"]]
    seedt = [r["seed_ms_after_last_report"] for r in reports if r["seed_ms_after_last_report"] is not None]
    exitt = [r["seed_ms_after_last_child_exit"] for r in reports if r["seed_ms_after_last_child_exit"] is not None]
    def peak(n: str, key: str) -> int:
        return max((r["results"][n].get(key) or 0 for r in reports if n in r["results"]), default=0)

    mem = {n: peak(n, "gate_peak_kib") for n in ROLES}
    cmem = {n: peak(n, "child_peak_kib") for n in HONEST}
    first_last = {n: [next((r["results"][n].get("gate_rss_kib") for r in reports if n in r["results"]), None),
                      next((r["results"][n].get("gate_rss_kib") for r in reversed(reports)
                            if n in r["results"]), None)] for n in ROLES}
    reorder = max((r["commits"].get(n, {}).get("net", {}).get("reorder_peak_bytes", 0)
                   for r in reports for n in HONEST), default=0)
    summary = {
        "rounds": len(reports),
        "delivered": len(delivered),
        "aborted": len(reports) - len(delivered),
        "abort_rate": round((len(reports) - len(delivered)) / max(1, len(reports)), 4),
        "benign_rounds": len(ben),
        "kills": sum(1 for r in reports if r["kill"]),
        "abort_causes": dict(causes.most_common()),
        "bob_seed_to_accept_ms": {"p50": pct(lat, 0.5), "p95": pct(lat, 0.95), "max": pct(lat, 1.0)},
        "seed_ms_after_last_report": {"p50": pct(seedt, 0.5), "p95": pct(seedt, 0.95), "max": pct(seedt, 1.0)},
        "seed_ms_after_last_child_exit": {"p50": pct(exitt, 0.5), "p95": pct(exitt, 0.95),
                                          "max": pct(exitt, 1.0)},
        "gate_peak_kib": mem,
        "gate_rss_first_last_kib": first_last,
        "honest_storage_child_peak_kib": cmem,
        "honest_protocol_state_bytes": {"carry": HONEST_CARRY_BYTES, "reorder_buffer_peak": reorder},
    }
    return summary, checks


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------


def fmt_comp(comp: dict) -> str:
    return " + ".join(f"{k} {v:,}" for k, v in sorted(comp.items(), key=lambda kv: -kv[1]))


def render_checks(checks) -> list[str]:
    lines = ["Checks:"]
    for name, ok, detail in checks:
        label = "SKIP" if ok is None else ("PASS" if ok else "FAIL")
        lines.append(f"  {label}  {name}" + (f"  ({detail})" if detail else ""))
    return lines


def render(reports: list[dict], checks, scenario: str, vectors: bool, key_mode: str) -> str:
    rec = RECORD.hex()
    schedule = {"one-use": "one-use trials: an independent key per round, disclosed to the recorders "
                           "after that round's commitments (test only)",
                "reuse": "key reuse: one key for every round, disclosed to the recorders only after "
                         "the final commitment (test only)"}[key_mode]
    transport = reports[0]["transport"] if reports else "?"
    lines = [
        "PSIC testbed: 192-bit key -> 768 extracted bits (Lean: StratifiedKey768.stratified_extractsQ"
        + ")",
        f"broadcast {BROADCAST_BYTES:,} B/round over "
        + (f"UDP multicast ({DATAGRAMS} authenticated datagrams)" if transport == "multicast"
           else f"TCP fan-out (frame {FRAME_BYTES:,} B, authenticated)")
        + f", public seed {SEED_BYTES:,} B, record {RECORD_BYTES} B, recorder cap {STORAGE_CAP:,} B",
        f"scenario: {scenario}; mode: "
        + ("TEST VECTORS (deterministic: broadcasts and seeds are replayable from public labels)"
           if vectors else "live (broadcasts from os randomness, never written to disk; seed drawn after close)"),
        f"keys: {schedule}",
        "broadcast and seed: HMAC; ciphertext: one-time masked polynomial tag",
        "recorders receive after commitment: round id, seed, ciphertext (and the key, in tests)",
        "",
    ]
    for r in reports:
        head = f"Round {r['index'] + 1}  id {r['round'][:16]}  key #{r['key_index']}"
        notes = [x for x in (r["seed_fault"] and f"seed fault: {r['seed_fault']}",
                             r["replay_payload"] and "broadcast replayed",
                             r["truncate_payload"] and f"broadcast truncated at {r['truncate_payload']:,} B",
                             r["kill"] and f"kill {r['kill'][0]} {r['kill'][1]}") if x]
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
                     + ("(test fault: broadcast retained)" if r["broadcaster_retained_bytes"]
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
                out = "encrypted the record (64 B ciphertext)" if x.get("ciphertext") else \
                    f"no ciphertext: {x['reason'] or 'no valid seed'}"
                if x["status"] == "killed":
                    out += f"; {x['reason']}"
            elif n == "bob":
                if x.get("accepted"):
                    ok = "exact record" if x.get("record_ok") else "WRONG RECORD"
                    out = f"accepted the {ok} ({x.get('latency_ms')} ms after the seed)"
                else:
                    out = f"accepted nothing: {x['reason'] or 'no valid ciphertext'}"
            else:
                probe = {"none": "replay probe: nothing fetchable", "found": "replay probe: BROADCAST FETCHABLE",
                         None: "replay probe: did not run"}[x.get("replay_probe")]
                if x.get("recovery") == "untested":
                    out = "recovery untested (no key disclosure)"
                elif x.get("record_ok"):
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
    lines += render_checks(checks)
    return "\n".join(lines)


def render_soak(summary: dict, checks, transport: str) -> str:
    s = summary
    lines = [
        f"PSIC testbed soak: {s['rounds']:,} rounds over {transport}, adversarial network, restarts",
        f"  delivered {s['delivered']:,}; aborted {s['aborted']:,} (abort rate {100 * s['abort_rate']:.2f}%); "
        f"benign-fault rounds {s['benign_rounds']:,}; kills {s['kills']:,}",
        "  abort causes:",
    ]
    for cause, n in list(s["abort_causes"].items())[:20]:
        lines.append(f"    {n:>6,}  {cause}")
    lt, st, et = s["bob_seed_to_accept_ms"], s["seed_ms_after_last_report"], s["seed_ms_after_last_child_exit"]
    lines += [
        f"  valid-message latency (Bob, seed arrival -> accepted record): p50 {lt['p50']} ms, "
        f"p95 {lt['p95']} ms, max {lt['max']} ms",
        f"  seed release after the coordinator held every storage report: p50 {st['p50']} ms, "
        f"p95 {st['p95']} ms, max {st['max']} ms",
        f"  seed release after the last storage child was reaped (wall clock, same host): "
        f"p50 {et['p50']} ms, p95 {et['p95']} ms, max {et['max']} ms",
        "  receiver memory, peak RSS (KiB): gate " + ", ".join(f"{k} {v:,}" for k, v in s["gate_peak_kib"].items() if v)
        + "; honest storage child " + ", ".join(f"{k} {v:,}" for k, v in s["honest_storage_child_peak_kib"].items() if v),
        "  gate RSS first -> last round (KiB): " + ", ".join(
            f"{k} {a:,} -> {b:,}" for k, (a, b) in s["gate_rss_first_last_kib"].items() if a and b),
        f"  honest protocol state: carry {s['honest_protocol_state_bytes']['carry']:,} B; "
        f"reorder buffer peak {s['honest_protocol_state_bytes']['reorder_buffer_peak']:,} B",
        "",
    ]
    return "\n".join(lines + render_checks(checks))


def write_json(path: str, data: dict) -> None:
    Path(path).write_text(json.dumps(data, indent=1))


# --------------------------------------------------------------------------
# Commands
# --------------------------------------------------------------------------


class LocalLab:
    """Every role as a local process; the coordinator runs in this process."""

    def __init__(self, args, tmp: Path, keys: list[bytes], key_mode: str, recorders: tuple[str, ...]):
        self.args, self.tmp = args, tmp
        cred_paths = net.keygen(tmp / "creds")
        self.cred_paths = cred_paths
        self.key_file = tmp / "sampling.keys"
        net.write_secret(self.key_file, b"".join(keys))
        group = f"{args.group}:{args.port or random.randrange(41000, 49000)}"
        self.coord = Coordinator("127.0.0.1:0", keys, key_mode, disclose=not args.no_disclose,
                                 creds=net.require_creds(cred_paths["coordinator"], "coordinator"),
                                 transport=args.transport, group=group)
        self.me = [sys.executable, str(Path(__file__).resolve())]
        self.names = ["alice", "bob", *recorders]
        bcmd = self.me + ["broadcaster", "--coordinator", self.coord.addr, "--bind", "127.0.0.1",
                          "--iface", "127.0.0.1", "--send-chunk", str(args.send_chunk),
                          "--creds", str(cred_paths["broadcaster"])]
        if getattr(args, "scenario", None) in REPLAY_SCENARIOS:
            bcmd.append("--fault-retain")
        if getattr(args, "scenario", None) == "leak-replay":
            bcmd.append("--fault-leak")
        self.procs = {"broadcaster": subprocess.Popen(bcmd)}
        for n in self.names:
            self.procs[n] = subprocess.Popen(self.pcmd(n))
        self.coord.hooks["kill"] = self.kill
        self.coord.register(["broadcaster"] + self.names)

    def pcmd(self, name: str) -> list[str]:
        args = self.args
        role = name if name in HONEST else "recorder"
        cmd = self.me + ["participant", "--role", role, "--name", name, "--coordinator", self.coord.addr,
                         "--iface", "127.0.0.1"]
        if role != "recorder":
            cmd += ["--key-file", str(self.key_file), "--ledger", str(self.tmp / f"{name}.ledger"),
                    "--journal", str(self.tmp / f"{name}.events"), "--creds", str(self.cred_paths[name]),
                    "--chunk", str(args.alice_chunk if name == "alice" else args.bob_chunk)]
            if name == "bob" and getattr(args, "scenario", None) == "bob-loss" and args.transport == "tcp":
                cmd += ["--drop-after", str(HEADER.size + BROADCAST_BYTES - 1)]
        elif name == "recorder-bounded":
            strategy = "overflow" if getattr(args, "scenario", None) == "overflow" else "guess"
            cmd += ["--strategy", strategy, "--cap", str(STORAGE_CAP), "--chunk", "8192"]
        else:
            cmd += ["--strategy", "full", "--chunk", "65536"]
        return cmd

    def kill(self, name: str) -> None:
        self.procs[name].kill()
        self.procs[name].wait()

    def journals(self) -> dict[str, list[dict]]:
        return {n: read_journal(self.tmp / f"{n}.events") for n in HONEST}

    def restart_missing(self) -> None:
        missing = [n for n in self.names if n not in self.coord.peers]
        for n in missing:
            self.procs[n] = subprocess.Popen(self.pcmd(n))
        if missing:
            self.coord.register(missing)

    def close(self) -> None:
        self.coord.finish()
        for p in self.procs.values():
            try:
                p.wait(timeout=30)
            except subprocess.TimeoutExpired:
                p.kill()


def run_main(args) -> int:
    key_mode = resolve_key_mode(args.key_mode, args.scenario, args.vectors)
    plans = make_plans(args.scenario, args.rounds, args.vectors, key_mode)
    if args.transport == "tcp" and args.scenario == "bob-loss":
        for p in plans:
            p.faults = {}
    n_keys = max(max([p.key_index, *p.open_slots.values()]) for p in plans) + 1  # incl. spare slots
    keys = [vector_key()] if args.vectors else [secrets.token_bytes(KEY_BYTES) for _ in range(n_keys)]
    load_keys(b"".join(keys), one_use_slots=n_keys if key_mode == "one-use" else None)
    recorders = ("recorder-bounded",) if args.no_control else ("recorder-bounded", "recorder-control")
    with tempfile.TemporaryDirectory(prefix="psic-testbed-") as tmp:
        lab = LocalLab(args, Path(tmp), keys, key_mode, recorders)
        try:
            reports = []
            for plan in plans:
                if plan.replay_payload and plan.seed is None and plan.round_id == plans[0].round_id:
                    plan.seed = lab.coord.last_seed  # replay: same round id, broadcast and seed
                reports.append(lab.coord.run_round(plan))
                lab.restart_missing()
            lab.coord.final_disclose(reports)
        finally:
            lab.close()
        journals = lab.journals()
    checks = evaluate(args.scenario, reports, lab.coord.events, key_mode, journals)
    print(render(reports, checks, args.scenario, args.vectors, key_mode))
    if args.json:
        write_json(args.json, {"scenario": args.scenario, "vectors": args.vectors, "key_mode": key_mode,
                               "transport": args.transport, "reports": reports, "events": lab.coord.events,
                               "checks": [{"name": n, "ok": ok, "detail": d} for n, ok, d in checks]})
    return 1 if any(ok is False for _, ok, _ in checks) else 0


def soak_main(args) -> int:
    rng = random.Random(args.fault_seed)
    plans = make_soak_plans(args.rounds, rng, args.fault_rate, args.kill_rate)
    keys = [secrets.token_bytes(KEY_BYTES) for _ in range(len(plans) + 1)]  # + one spare slot
    load_keys(b"".join(keys), one_use_slots=len(keys))
    args.scenario = "soak"
    recorders = () if args.no_recorders else ("recorder-bounded", "recorder-control")
    t0 = time.monotonic()
    reports = []
    with tempfile.TemporaryDirectory(prefix="psic-soak-") as tmp:
        lab = LocalLab(args, Path(tmp), keys, "one-use", recorders)
        try:
            for i, plan in enumerate(plans):
                reports.append(lab.coord.run_round(plan))
                lab.restart_missing()
                if args.progress and (i + 1) % args.progress == 0:
                    ok = sum(1 for r in reports if r["results"].get("bob", {}).get("record_ok"))
                    print(f"  {i + 1:,}/{len(plans):,} rounds, {ok:,} delivered, "
                          f"{time.monotonic() - t0:.0f} s", file=sys.stderr, flush=True)
        finally:
            lab.close()
        journals = lab.journals()
    summary, checks = soak_summary(reports, lab.coord.events, "one-use", journals,
                                   verify_control=bool(recorders) and not args.no_disclose)
    summary["wall_seconds"] = round(time.monotonic() - t0, 1)
    summary["fault_seed"] = args.fault_seed
    print(render_soak(summary, checks, args.transport))
    if args.json:
        slim = [{k: v for k, v in r.items() if k not in ("commits",)} | {
            "commit_status": {n: (c["status"], c["reason"]) for n, c in r["commits"].items()}}
            for r in reports] if args.rounds > 500 else reports
        write_json(args.json, {"summary": summary, "checks": [{"name": n, "ok": ok, "detail": d}
                                                               for n, ok, d in checks],
                               "reports": slim})
    return 1 if any(ok is False for _, ok, _ in checks) else 0


def coordinator_main(args) -> int:
    """Harness for participants started separately (other hosts or namespaces)."""
    key_mode = resolve_key_mode(args.key_mode, "clean", args.vectors)
    keys = None
    plans = make_plans("clean", args.rounds, args.vectors, key_mode)
    if args.disclose_key_file:
        try:  # validated before any round opens
            keys = load_keys(Path(args.disclose_key_file).read_bytes(),
                             one_use_slots=max(p.key_index for p in plans) + 1 if key_mode == "one-use" else None)
        except KeyFileError as e:
            raise SystemExit(f"coordinator: {e}") from None
    try:
        creds = net.require_creds(args.creds, "coordinator")
    except (ValueError, OSError) as e:
        raise SystemExit(f"coordinator: {e}") from None
    coord = Coordinator(args.listen, keys, key_mode, disclose=keys is not None, creds=creds,
                        transport=args.transport, group=args.group, key_epoch=args.key_epoch)
    names = list(ROLES) if not args.no_control else [n for n in ROLES if n != "recorder-control"]
    print(f"coordinator listening on {coord.addr}; waiting for broadcaster and {', '.join(names)}",
          file=sys.stderr)
    try:
        coord.register(["broadcaster"] + names, timeout=args.wait)
        reports = [coord.run_round(p) for p in plans]
        coord.final_disclose(reports)
        for report in reports:
            # The standalone coordinator and storage gates may have unrelated clocks.
            report["seed_ms_after_last_child_exit"] = None
    finally:
        coord.finish()
    checks = evaluate("clean", reports, coord.events, key_mode)
    print(render(reports, checks, "clean", args.vectors, key_mode))
    if args.json:
        metadata = {}
        if args.trial_metadata:
            metadata = {"hosts": dict(coord.trial_hosts, coordinator=trial_metadata(args)),
                        "listen": args.listen, "group": args.group, "requested_rounds": args.rounds}
        write_json(args.json, {"key_mode": key_mode, "transport": args.transport, "trial": metadata, "reports": reports,
                               "events": coord.events,
                               "checks": [{"name": n, "ok": ok, "detail": d} for n, ok, d in checks]})
    return 1 if any(ok is False for _, ok, _ in checks) else 0


def vectors_main(args) -> int:
    data = {"profile": "StratifiedKey768: 48 rows x 16 blocks x 128 bytes, 768-bit Toeplitz pad",
            "label": VECTOR_LABEL.decode(),
            "derivation": "SHAKE256(label + ' | ' + name), names: 'sampling key', "
                          "'round id <i>', 'broadcast <i>', 'public seed <i>'",
            "frame": "magic 'PSICBC01' | profile 0x03 | round id (16) | length u32be | "
                     "broadcast | SHA-256 of all preceding bytes",
            "vectors": [vector(i) for i in range(args.count)]}
    text = json.dumps(data, indent=1) + "\n"
    if args.write:
        Path(args.write).write_text(text)
    else:
        sys.stdout.write(text)
    return 0


def keygen_main(args) -> int:
    out = Path(args.out)
    key_path = out / "sampling.keys"
    if args.keys and os.path.lexists(key_path) and not args.rotate:  # refuse before writing anything
        raise SystemExit(f"{key_path} already exists (pass --rotate to replace it)")
    try:
        paths = net.keygen(out, replace=args.rotate)
    except FileExistsError as exc:
        raise SystemExit(f"{exc}") from None
    for role, p in paths.items():
        print(f"{role:<12} {p}")
    if args.keys:
        net.write_secret(key_path, b"".join(secrets.token_bytes(KEY_BYTES) for _ in range(args.keys)),
                         replace=args.rotate)
        print(f"{'sampling':<12} {key_path} ({args.keys} keys; alice and bob only)")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)

    def lab_options(p):
        p.add_argument("--transport", choices=("multicast", "tcp"), default="multicast")
        p.add_argument("--group", default=DEFAULT_GROUP, help="multicast group address")
        p.add_argument("--port", type=int, help="multicast port (default: random per run)")
        p.add_argument("--alice-chunk", type=int, default=1000)
        p.add_argument("--bob-chunk", type=int, default=4096)
        p.add_argument("--send-chunk", type=int, default=1460)
        p.add_argument("--no-disclose", action="store_true", help="skip the test-only key disclosure")
        p.add_argument("--json", help="write the full report as JSON")

    r = sub.add_parser("run", help="run every role locally and report each round")
    r.add_argument("--rounds", type=int, default=1)
    r.add_argument("--scenario", choices=SCENARIOS, default="clean")
    r.add_argument("--vectors", action="store_true", help="deterministic test-vector rounds")
    r.add_argument("--key-mode", choices=KEY_MODES,
                   help="one-use (default): an independent key per round, disclosed after that "
                        "round; reuse: one key, disclosed after the final commitment")
    r.add_argument("--no-control", action="store_true", help="omit the full-recording control")
    lab_options(r)

    k = sub.add_parser("soak", help="many rounds against an adversarial network, with restarts")
    k.add_argument("--rounds", type=int, default=1000)
    k.add_argument("--fault-rate", type=float, default=0.5, help="fraction of rounds with network faults")
    k.add_argument("--kill-rate", type=float, default=0.05, help="fraction of rounds with a kill")
    k.add_argument("--fault-seed", type=int, default=1)
    k.add_argument("--no-recorders", action="store_true")
    k.add_argument("--progress", type=int, default=0, help="print progress every N rounds")
    lab_options(k)

    c = sub.add_parser("coordinator", help="harness for separately started roles")
    c.add_argument("--listen", default="0.0.0.0:7400")
    c.add_argument("--rounds", type=int, default=1)
    c.add_argument("--vectors", action="store_true")
    c.add_argument("--transport", choices=("multicast", "tcp"), default="multicast")
    c.add_argument("--group", default=f"{DEFAULT_GROUP}:47300")
    c.add_argument("--creds", required=True, help="creds-coordinator.json")
    c.add_argument("--key-mode", choices=KEY_MODES)
    c.add_argument("--key-epoch", default="0", help="provisioning epoch bound into seed tags")
    c.add_argument("--disclose-key-file",
                   help="test only: the participants' key file, disclosed to the recorders")
    c.add_argument("--no-control", action="store_true")
    c.add_argument("--wait", type=float, default=600)
    c.add_argument("--json")

    b = sub.add_parser("broadcaster")
    b.add_argument("--coordinator", required=True)
    b.add_argument("--creds", required=True, help="creds-broadcaster.json")
    b.add_argument("--iface", default="127.0.0.1", help="multicast interface address")
    b.add_argument("--bind", default="0.0.0.0")
    b.add_argument("--advertise", help="TCP transport: host subscribers should connect to")
    b.add_argument("--send-chunk", type=int, default=1460)
    b.add_argument("--pace-us", type=int, default=0, help="microseconds between datagrams")
    b.add_argument("--fault-retain", action="store_true", help=argparse.SUPPRESS)
    b.add_argument("--fault-leak", action="store_true", help=argparse.SUPPRESS)

    p = sub.add_parser("participant")
    p.add_argument("--role", choices=("alice", "bob", "recorder"), required=True)
    p.add_argument("--name")
    p.add_argument("--coordinator", required=True)
    p.add_argument("--iface", default="127.0.0.1", help="multicast interface address")
    p.add_argument("--key-file")
    p.add_argument("--ledger")
    p.add_argument("--creds", help="creds-<role>.json (alice and bob)")
    p.add_argument("--chunk", type=int, default=4096)
    p.add_argument("--strategy", choices=("guess", "full", "overflow"), default="guess")
    p.add_argument("--cap", type=int)
    p.add_argument("--key-epoch", default="0", help="provisioning epoch of the key file (bound into tags)")
    p.add_argument("--journal", help="emission/acceptance journal (default: <ledger>.events)")
    p.add_argument("--telemetry-plaintext", action="store_true",
                   help="lab only: include recovered plaintexts in reports to the coordinator")
    p.add_argument("--drop-after", type=int, help=argparse.SUPPRESS)

    for role_parser in (b, c, p):
        role_parser.add_argument("--trial-metadata", action="store_true",
                                 help="report host, interface settings and Git revision on the management connection")

    s = sub.add_parser("_storage", help=argparse.SUPPRESS)
    s.add_argument("--ready-fd", type=int, required=True)
    s.add_argument("--strategy", required=True)
    s.add_argument("--transport", default="tcp")
    s.add_argument("--broadcast")
    s.add_argument("--group")
    s.add_argument("--iface", default="127.0.0.1")
    s.add_argument("--round")
    s.add_argument("--window", type=float, default=5.0)
    s.add_argument("--idle", type=float, default=0.5)
    s.add_argument("--faults")
    s.add_argument("--stats", action="store_true")
    s.add_argument("--chunk", type=int, default=4096)
    s.add_argument("--drop-after", type=int)
    s.add_argument("--read-timeout", type=float, default=30)

    v = sub.add_parser("vectors", help="print or write the published test vectors")
    v.add_argument("--count", type=int, default=3)
    v.add_argument("--write")

    g = sub.add_parser("keygen", help="write per-role credential files (and optionally sampling keys)")
    g.add_argument("--out", required=True)
    g.add_argument("--keys", type=int, default=0, help="also write N sampling keys for alice and bob")
    g.add_argument("--rotate", action="store_true",
                   help="replace existing files (atomically, from fresh 0600 files); refused by default")

    args = ap.parse_args(argv)
    if hasattr(args, "key_epoch") and len(args.key_epoch.encode("utf-8")) > 255:
        ap.error("--key-epoch exceeds 255 UTF-8 bytes")
    if args.cmd == "participant":
        args.name = args.name or (args.role if args.role != "recorder" else "recorder-bounded")
        if args.role in HONEST and not (args.key_file and args.ledger and args.creds):
            ap.error("alice and bob need --key-file, --ledger and --creds")
        if args.role == "recorder" and args.strategy == "guess" and args.cap is None:
            args.cap = STORAGE_CAP
        if args.role in HONEST and args.journal is None:
            args.journal = f"{args.ledger}.events"
    return {"run": run_main, "soak": soak_main, "coordinator": coordinator_main,
            "broadcaster": broadcaster_main, "participant": participant_main,
            "_storage": storage_main, "vectors": vectors_main, "keygen": keygen_main}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
