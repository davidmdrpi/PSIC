"""One-use polynomial tag for PSIC profile 3. Field words are big-endian and polynomial digits are little-endian."""

import secrets

PRIME = (1 << 127) - 1
DOMAIN = b"PSIC/record/alice-to-bob/v3"
SEED_BYTES = 6240
RECORD_BYTES = 64
CHUNK = 15
MAX_DEGREE = (len(DOMAIN) + 1 + 16 + 8 + 1 + 1 + 255 + SEED_BYTES + RECORD_BYTES + 1 + CHUNK - 1) // CHUNK


def field_key(raw: bytes) -> int:
    """Every field element has two preimages among the accepted 128-bit words."""
    word = int.from_bytes(raw, "big")
    if len(raw) != 16 or word >= 2 * PRIME:
        raise ValueError("unusable one-time field key")
    return word % PRIME


def record_tag(material: bytes, msg: dict, seed: bytes) -> str:
    """Authenticate the complete local seed and a bounded, injectively framed record."""
    if len(material) != 32 or len(seed) != SEED_BYTES:
        raise ValueError("incorrect key or seed size")
    point, mask = field_key(material[:16]), field_key(material[16:])
    if type(msg["profile"]) is not int or msg["profile"] != 3 or msg["type"] != "CIPHERTEXT":
        raise ValueError("wrong record profile or type")
    slot = msg["key_slot"]
    if type(slot) is not int or not 0 <= slot < 2**64:
        raise ValueError("invalid key slot")
    epoch = msg["key_epoch"]
    if not isinstance(epoch, str):
        raise ValueError("invalid epoch")
    epoch = epoch.encode("utf-8")
    mode = {"one-use": 0, "reuse": 1}[msg["key_mode"]]
    rid = bytes.fromhex(msg["round"])
    ct = bytes.fromhex(msg["ciphertext"])
    if (len(epoch) > 255 or len(rid) != 16 or len(ct) != RECORD_BYTES
            or msg["round"] != rid.hex() or msg["ciphertext"] != ct.hex()):
        raise ValueError("invalid record encoding")
    data = (DOMAIN + bytes([msg["profile"]]) + rid + slot.to_bytes(8, "big")
            + bytes([mode, len(epoch)]) + epoch + seed + ct + b"\x01")
    # Little-endian base-2^120 digits. The terminal 1 preserves the byte length.
    # Horner evaluation assigns digit i to X^(i+1). The constant is the fresh mask.
    acc = 0
    for start in reversed(range(0, len(data), CHUNK)):
        digit = int.from_bytes(data[start:start + CHUNK], "little")
        acc = (acc + digit) * point % PRIME
    return ((acc + mask) % PRIME).to_bytes(16, "big").hex()


def verifies(material: bytes, msg: dict, seed: bytes) -> bool:
    try:
        return secrets.compare_digest(record_tag(material, msg, seed), msg["tag"])
    except (ValueError, TypeError, KeyError):
        return False
