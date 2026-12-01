"""Reference implementation and integer certificates for the one-use extractor.

Carried over from draft PR #2 (commit 2e4284b), which is closed as superseded.
The security proof is mechanized in Lean: `PSIC.StratifiedKey.stratified_extracts`
and `PSIC.StratifiedKey.stratified_bsm` (general argument in `PSIC/BlockSampler.lean`).

Two error budgets reach the same target:

* `verify_certificate` checks the budget of the written proof in
  `docs/STRATIFIED_EXTRACTOR.md`: C(40,2) = 780 block pairs and the 1/2
  total-variation factor, each error <= 2^-132.
* `verify_lean_certificate` checks the looser budget used in Lean: all
  40^2 = 1,600 ordered row pairs and no 1/2 factor (hashing term 2^-138).
  Total 2^-2158 + 40 (107/1248)^39 + 2^-138 < 2^-130.

Both give `Extracts` error <= 2^-130 and BSM advantage <= 2^-128.
Bit order matches the Lean map: broadcast bit 768*block + t, sample bit
768*row + t, and pad bit i = XOR_j Y_j z_{j + 255 - i}.
"""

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


def verify_lean_certificate() -> None:
    """The budget of `PSIC.StratifiedKey`: 1,600 pairs, no 1/2 factor."""
    from fractions import Fraction

    high_probability_bits = 272
    pairs = ROWS * ROWS
    # t0 = 2^-138 bounds the hashing term: t0^2 * 2^(2h) >= 2^256 * pairs.
    if (1 << OUTPUT_BITS) * pairs * (1 << 276) > 1 << (2 * high_probability_bits):
        raise ArithmeticError("Lean hashing bound")
    total = (
        Fraction(1, 1 << 2158)
        + 40 * Fraction(107, 39 * 32) ** 39
        + Fraction(1, 1 << 138)
    )
    if total > Fraction(1, 1 << 130):
        raise ArithmeticError("Lean total error")


def verify_512_certificate() -> None:
    """Check the three finite bounds used by PSIC.StratifiedKey512."""
    rows, columns, block_bits = 48, 16, 1024
    cutoff, heavy_bits, output_bits = 99, 400, 512
    # Bound the binomial coefficient by 2^(rows * columns), as in Lean.
    heavy_exponent = 50_130 + rows * columns - cutoff * (block_bits - heavy_bits)
    if heavy_exponent != -10_878:
        raise ArithmeticError("512-bit profile: heavy-string bound")
    if (rows * (cutoff - 1) ** (rows - 1)) << 132 >= ((rows - 1) * columns) ** (rows - 1):
        raise ArithmeticError("512-bit profile: sampler bound")
    if (rows**2 << (output_bits + 2 * 138)) >= 1 << (2 * heavy_bits):
        raise ArithmeticError("512-bit profile: hashing bound")
    # Compare the three upper bounds against 2^-130 at a common denominator.
    if 1 + (1 << (10_878 - 132)) + (1 << (10_878 - 138)) >= 1 << (10_878 - 130):
        raise ArithmeticError("512-bit profile: total error")


if __name__ == "__main__":
    verify_certificate()
    print("Written proof (780 pairs, 1/2 factor): three errors <= 2^-132.")
    verify_lean_certificate()
    print("Lean budget (1,600 pairs, no 1/2 factor): total < 2^-130.")
    print("Extracts error <= 2^-130. BSM advantage <= 2^-128.")
    verify_512_certificate()
    print("192-bit key / 512-bit pad: extractor error < 2^-130 and BSM advantage <= 2^-128.")
