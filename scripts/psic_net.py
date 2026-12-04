"""Network layer for the PSIC testbed: credentials, message authentication,
the one-way multicast broadcast, and a network-fault model.

Credentials are independent of the sampling key. Every honest message that
matters after storage closes is authenticated with HMAC-SHA256 under a key
the recorders do not hold:

    link            holders                       authenticates
    broadcast       broadcaster, alice, bob       every broadcast datagram / frame
    beacon-alice    coordinator, alice            the public seed sent to Alice
    beacon-bob      coordinator, bob              the public seed sent to Bob

The ciphertext uses fresh extracted polynomial-MAC material in profile 3.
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
}
CRED_ROLES = ("broadcaster", "coordinator", "alice", "bob")
TAG_BYTES = 32


# --------------------------------------------------------------------------
# Credentials
# --------------------------------------------------------------------------


def write_secret(path: str | Path, data: bytes, *, replace: bool = False) -> Path:
    """Write secret bytes to a file that is private (0600) from its first byte.

    By default the file must not exist (O_EXCL), so a precreated, copied or
    restored file with wider permissions is never reused, and a symlink is never
    followed. With replace=True the bytes go to a fresh 0600 temporary file in
    the same directory, which is fsynced and renamed over `path`: the rename
    replaces a symlink itself, not its target, and an interrupted rotation leaves
    either the old file or the new one, never a partial or permissive one.
    """
    path = Path(path)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    target = path.with_name(f".{path.name}.{secrets.token_hex(8)}.tmp") if replace else path
    fd = os.open(target, flags, 0o600)
    try:
        os.fchmod(fd, 0o600)  # independent of umask and of how the file was created
        view = memoryview(data)
        while view:
            view = view[os.write(fd, view):]
        os.fsync(fd)
    except BaseException:
        os.close(fd)
        os.unlink(target)
        raise
    os.close(fd)
    if replace:
        try:
            os.replace(target, path)
        except BaseException:
            os.unlink(target)
            raise
    dir_fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(dir_fd)
    finally:
        os.close(dir_fd)
    return path


def keygen(directory: str | Path, *, replace: bool = False) -> dict[str, Path]:
    """Write `creds-<role>.json` (mode 0600) holding only that role's keys.

    Existing credential files are refused unless replace=True (rotation); see
    write_secret. The check runs before any file is written, so a refusal
    leaves the directory unchanged.
    """
    directory = Path(directory)
    directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    targets = {role: directory / f"creds-{role}.json" for role in CRED_ROLES}
    present = [str(p) for p in targets.values() if os.path.lexists(p)]
    if present and not replace:
        raise FileExistsError(f"credentials already exist (rotate explicitly to replace): {', '.join(present)}")
    keys = {link: secrets.token_bytes(32) for link in LINKS}
    if len(set(keys.values())) != len(keys):
        raise RuntimeError("key collision")
    for role, path in targets.items():
        mine = {link: k.hex() for link, k in keys.items() if role in LINKS[link]}
        write_secret(path, json.dumps({"role": role, "keys": mine}).encode(), replace=replace)
    return targets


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
    # Profile 2 role files may also contain the retired ciphertext credential.
    if role in ("alice", "bob"):
        keys.pop("alice-bob", None)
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


_HEX = frozenset("0123456789abcdef")


def verify(key: bytes | None, context: str, fields: dict, claimed: object) -> bool:
    """True only for the canonical tag: exactly 64 lowercase hex digits.

    Anything else (another type, length or alphabet, including non-ASCII text,
    which hmac.compare_digest refuses with TypeError) is a normal rejection.
    """
    if key is None or not isinstance(claimed, str) or len(claimed) != 2 * TAG_BYTES:
        return False
    if not _HEX.issuperset(claimed):  # the format is public; only the comparison must be constant-time
        return False
    try:
        return hmac.compare_digest(tag(key, context, fields).encode(), claimed.encode("ascii"))
    except (TypeError, ValueError):
        return False


# The sampling-key slot (and provisioning epoch) the round uses is bound into
# both tags, so a receiver that committed under another slot fails closed.
SEED_FIELDS = ("profile", "round", "seed", "key_slot", "key_epoch", "key_mode")


def matches_schedule(msg: dict, slot: int, epoch: str, mode: str) -> bool:
    """Check the authenticated schedule against the local storage commitment."""
    return (type(msg.get("key_slot")) is int and msg["key_slot"] == slot
            and msg.get("key_epoch") == epoch and msg.get("key_mode") == mode)


def seal(msg: dict, key: bytes, context: str, fields: tuple[str, ...]) -> dict:
    out = dict(msg)
    out["tag"] = tag(key, context, {f: msg[f] for f in fields})
    return out


def opens(msg: dict, key: bytes | None, context: str, fields: tuple[str, ...]) -> bool:
    """Authenticate a control message; malformed input is rejected, never raised."""
    if not isinstance(msg, dict):
        return False
    try:
        bound = {f: msg[f] for f in fields}
        return verify(key, context, bound, msg.get("tag"))
    except (KeyError, TypeError, ValueError):  # e.g. a field JSON cannot re-encode
        return False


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
