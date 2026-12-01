"""Reference implementation and integer certificate for the one-use extractor."""

from collections.abc import Callable
from math import comb


ROWS = 40
COLUMNS = 32
BLOCK_BYTES = 96
SAMPLE_BYTES = ROWS * BLOCK_BYTES
OUTPUT_BITS = 256
SEED_BITS = 8 * SAMPLE_BYTES + OUTPUT_BITS - 1


def sample_blocks(secret: bytes, read_at: Callable[[int, int], bytes]) -> bytes:
    """Read one block per row, in stream order. Offsets and lengths are bytes."""
    if len(secret) != 25:
        raise ValueError("the secret must contain exactly 200 bits")
    packed_columns = int.from_bytes(secret, "little")
    sample = bytearray()
    for row in range(ROWS):
        column = (packed_columns >> (5 * row)) & (COLUMNS - 1)
        offset = (row * COLUMNS + column) * BLOCK_BYTES
        block = read_at(offset, BLOCK_BYTES)
        if len(block) != BLOCK_BYTES:
            raise ValueError("incomplete broadcast block")
        sample.extend(block)
    return bytes(sample)


def extract_pad(sample: bytes, public_seed: bytes) -> bytes:
    """Supply fresh independent public randomness after storage has closed."""
    if len(sample) != SAMPLE_BYTES or len(public_seed) != (SEED_BITS + 7) // 8:
        raise ValueError("incorrect sample or public seed length")
    # The high padding bit of the last seed byte is outside the matrix.
    diagonals = int.from_bytes(public_seed, "little") & ((1 << SEED_BITS) - 1)
    bits = int.from_bytes(sample, "little")
    pad = 0
    for row in range(OUTPUT_BITS):
        selected = bits & (diagonals >> (OUTPUT_BITS - 1 - row))
        pad |= (selected.bit_count() % 2) << row
    return pad.to_bytes(OUTPUT_BITS // 8, "little")


def verify_certificate() -> None:
    """Bound each of the three extractor errors by 2^-132 using integers."""
    blocks = ROWS * COLUMNS
    block_bits = 8 * BLOCK_BYTES
    high_probability_bits = 272
    bad_count = 108
    source_deficit = 50_000 + 130

    # At least bad_count high-probability block values on a source path.
    if comb(blocks, bad_count) << (source_deficit + 132) > 1 << (
        bad_count * (block_bits - high_probability_bits)
    ):
        raise ArithmeticError("source counting bound")
    # At most one low-probability block selected on a remaining path.
    if (ROWS * (bad_count - 1) ** (ROWS - 1)) << 132 > (
        (ROWS - 1) * COLUMNS
    ) ** (ROWS - 1):
        raise ArithmeticError("sampler bound")
    # Square the half-square-root leftover-hash bound before comparing.
    if comb(ROWS, 2) << (OUTPUT_BITS + 264) > 4 << (2 * high_probability_bits):
        raise ArithmeticError("hashing bound")


if __name__ == "__main__":
    verify_certificate()
    print("Three errors <= 2^-132. Extracts error <= 2^-130. BSM advantage <= 2^-128.")
