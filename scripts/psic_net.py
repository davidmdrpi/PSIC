"""Network layer for the PSIC testbed: credentials, message authentication,
the one-way multicast broadcast, and a network-fault model.

Credentials are independent of the sampling key. Every honest message that
matters after storage closes is authenticated with HMAC-SHA256 under a key
the recorders do not hold:

    link            holders                       authenticates
    broadcast       broadcaster, alice, bob       every broadcast datagram / frame
    beacon-alice    coordinator, alice            the public seed sent to Alice
    beacon-bob      coordinator, bob              the public seed sent to Bob
    alice-bob       alice, bob                    the ciphertext, end to end

The coordinator relays the ciphertext but does not hold `alice-bob`, so it can
drop or replay a ciphertext but cannot forge or alter one. Integrity is
computational (HMAC); confidentiality remains the information-theoretic
statement of the Lean theorems. Tags are functions of public data and keys
independent of the broadcast's use, and broadcast tags are sent during the
storage phase, where a recorder must store them like any other broadcast byte.
"""

from __future__ import annotations

import hashlib
import hmac
import json
import os
import random
import secrets
import socket
import struct
from dataclasses import dataclass
from pathlib import Path

LABEL = b"PSIC-testbed/2"
LINKS = {
    "broadcast": ("broadcaster", "alice", "bob"),
    "beacon-alice": ("coordinator", "alice"),
    "beacon-bob": ("coordinator", "bob"),
    "alice-bob": ("alice", "bob"),
}
CRED_ROLES = ("broadcaster", "coordinator", "alice", "bob")
TAG_BYTES = 32


# --------------------------------------------------------------------------
# Credentials
# --------------------------------------------------------------------------


def keygen(directory: str | Path) -> dict[str, Path]:
    """Write `creds-<role>.json` (mode 0600) holding only that role's keys."""
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    keys = {link: secrets.token_bytes(32) for link in LINKS}
    if len(set(keys.values())) != len(keys):
        raise RuntimeError("key collision")
    paths = {}
    for role in CRED_ROLES:
        mine = {link: k.hex() for link, k in keys.items() if role in LINKS[link]}
        path = directory / f"creds-{role}.json"
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
        with os.fdopen(fd, "w") as f:
            json.dump({"role": role, "keys": mine}, f)
        paths[role] = path
    return paths


def require_creds(path: str | Path | None, role: str) -> dict[str, bytes]:
    """Load `role`'s credentials and insist on every link that role holds, at 32 bytes.

    Honest roles must never fall back to unauthenticated parsing because a
    credential is missing; that path is reserved for recorders.
    """
    if path is None:
        raise ValueError(f"{role}: a credentials file is required")
    data = json.loads(Path(path).read_text())
    if not isinstance(data, dict) or not isinstance(data.get("keys"), dict):
        raise ValueError(f"{role}: invalid credentials file")
    if role not in CRED_ROLES or data.get("role") != role:
        raise ValueError(f"{path} holds credentials for {data.get('role')!r}, not {role!r}")
    try:
        keys = {link: bytes.fromhex(k) for link, k in data["keys"].items()}
    except (ValueError, TypeError):
        raise ValueError(f"{role}: invalid credential encoding") from None
    needed = {link for link, holders in LINKS.items() if role in holders}
    missing = sorted(needed - set(keys))
    if missing:
        raise ValueError(f"{role}: credentials file lacks {missing}")
    short = sorted(link for link in needed if len(keys[link]) != 32)
    if short:
        raise ValueError(f"{role}: credentials {short} are not 32-byte keys")
    if keys.keys() != needed:
        raise ValueError(f"{role}: credentials file contains unexpected links")
    if len(set(keys.values())) != len(keys):
        raise ValueError(f"{role}: links require distinct credentials")
    return keys


def load_creds(path: str | Path | None) -> dict[str, bytes]:
    if path is None:
        return {}
    data = json.loads(Path(path).read_text())
    return {link: bytes.fromhex(k) for link, k in data["keys"].items()}


# --------------------------------------------------------------------------
# Message authentication
# --------------------------------------------------------------------------


def _canonical(context: str, fields: dict) -> bytes:
    body = json.dumps(fields, sort_keys=True, separators=(",", ":")).encode()
    return LABEL + b"|" + context.encode() + b"|" + body


def tag(key: bytes, context: str, fields: dict) -> str:
    return hmac.new(key, _canonical(context, fields), hashlib.sha256).hexdigest()


def verify(key: bytes | None, context: str, fields: dict, claimed: str | None) -> bool:
    if key is None or not isinstance(claimed, str):
        return False
    return hmac.compare_digest(tag(key, context, fields), claimed)


# The sampling-key slot (and provisioning epoch) the round uses is bound into
# both tags, so a receiver that committed under another slot fails closed.
SEED_FIELDS = ("profile", "round", "seed", "key_slot", "key_epoch", "key_mode")
CT_FIELDS = ("profile", "round", "seed", "ciphertext", "key_slot", "key_epoch", "key_mode")  # "seed": its SHA-256


def matches_schedule(msg: dict, slot: int, epoch: str, mode: str) -> bool:
    """Check the authenticated schedule against the local storage commitment."""
    return (type(msg.get("key_slot")) is int and msg["key_slot"] == slot
            and msg.get("key_epoch") == epoch and msg.get("key_mode") == mode)


def seal(msg: dict, key: bytes, context: str, fields: tuple[str, ...]) -> dict:
    out = dict(msg)
    out["tag"] = tag(key, context, {f: msg[f] for f in fields})
    return out


def opens(msg: dict, key: bytes | None, context: str, fields: tuple[str, ...]) -> bool:
    try:
        bound = {f: msg[f] for f in fields}
    except KeyError:
        return False
    return verify(key, context, bound, msg.get("tag"))


# --------------------------------------------------------------------------
# Broadcast datagrams
# --------------------------------------------------------------------------

DG_MAGIC = b"PSICDG02"
DG_HEADER = struct.Struct(">8sB16sHHIH")  # magic, profile, round, index, count, offset, length
DG_PAYLOAD = 1200


def dg_count(total: int) -> int:
    return (total + DG_PAYLOAD - 1) // DG_PAYLOAD


def dg_tag(key: bytes, header: bytes, payload: bytes) -> bytes:
    return hmac.new(key, LABEL + b"|broadcast|" + header + payload, hashlib.sha256).digest()


def make_datagrams(profile: int, round_id: bytes, payload: bytes, key: bytes) -> list[bytes]:
    count = dg_count(len(payload))
    out = []
    for i in range(count):
        part = payload[i * DG_PAYLOAD : (i + 1) * DG_PAYLOAD]
        header = DG_HEADER.pack(DG_MAGIC, profile, round_id, i, count, i * DG_PAYLOAD, len(part))
        out.append(header + part + dg_tag(key, header, part))
    return out


@dataclass
class Datagram:
    round_id: bytes
    index: int
    count: int
    offset: int
    payload: bytes
    authentic: bool


def parse_datagram(data: bytes, profile: int, total: int, key: bytes | None) -> Datagram | None:
    """None if the datagram is malformed for this profile; `authentic` if the tag verifies."""
    if len(data) < DG_HEADER.size + TAG_BYTES:
        return None
    header = data[: DG_HEADER.size]
    magic, prof, rid, index, count, offset, length = DG_HEADER.unpack(header)
    if magic != DG_MAGIC or prof != profile or count != dg_count(total) or index >= count:
        return None
    expected = min(DG_PAYLOAD, total - index * DG_PAYLOAD)
    if offset != index * DG_PAYLOAD or length != expected or len(data) != DG_HEADER.size + length + TAG_BYTES:
        return None
    payload = data[DG_HEADER.size : DG_HEADER.size + length]
    authentic = key is not None and hmac.compare_digest(data[-TAG_BYTES:], dg_tag(key, header, payload))
    return Datagram(rid, index, count, offset, payload, authentic)


# --------------------------------------------------------------------------
# Multicast sockets
# --------------------------------------------------------------------------


def parse_group(text: str) -> tuple[str, int]:
    host, _, port = text.rpartition(":")
    return host, int(port)


def multicast_receiver(group: str, iface: str, rcvbuf: int = 4 << 20) -> socket.socket:
    host, port = parse_group(group)
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, rcvbuf)
    s.bind(("", port))
    mreq = struct.pack("4s4s", socket.inet_aton(host), socket.inet_aton(iface))
    s.setsockopt(socket.IPPROTO_IP, socket.IP_ADD_MEMBERSHIP, mreq)
    return s


def multicast_sender(iface: str, ttl: int = 1) -> socket.socket:
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM, socket.IPPROTO_UDP)
    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_IF, socket.inet_aton(iface))
    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_TTL, ttl)
    s.setsockopt(socket.IPPROTO_IP, socket.IP_MULTICAST_LOOP, 1)
    s.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 4 << 20)
    return s


# --------------------------------------------------------------------------
# Network faults (what the network does, not what a receiver does)
# --------------------------------------------------------------------------


class DatagramFaults:
    """Per-receiver path faults applied to arriving datagrams before the receiver sees them."""

    def __init__(self, spec: dict | None):
        spec = spec or {}
        self.rng = random.Random(spec.get("seed", 0))
        self.loss = spec.get("loss", 0.0)
        self.dup = spec.get("dup", 0.0)
        self.tamper = spec.get("tamper", 0.0)
        self.reorder = spec.get("reorder", 0.0)
        self.drop_arrivals = set(spec.get("drop_arrivals", ()))  # deterministic loss
        self.arrivals = 0
        self.held: list[bytes] = []
        self.counts = {"lost": 0, "duplicated": 0, "tampered": 0, "reordered": 0}

    def apply(self, data: bytes) -> list[bytes]:
        self.arrivals += 1
        if self.arrivals - 1 in self.drop_arrivals or self.rng.random() < self.loss:
            self.counts["lost"] += 1
            return self._release([])
        if self.rng.random() < self.tamper:
            self.counts["tampered"] += 1
            b = bytearray(data)
            pos = self.rng.randrange(len(b))
            b[pos] ^= 1 << self.rng.randrange(8)
            data = bytes(b)
        out = [data]
        if self.rng.random() < self.dup:
            self.counts["duplicated"] += 1
            out.append(data)
        if self.rng.random() < self.reorder:
            self.counts["reordered"] += 1
            self.held.extend(out)  # delivered after the next datagram
            return []
        return self._release(out)

    def _release(self, out: list[bytes]) -> list[bytes]:
        if self.held and out:
            out = out + self.held
            self.held = []
        return out

    def flush(self) -> list[bytes]:
        out, self.held = self.held, []
        return out
