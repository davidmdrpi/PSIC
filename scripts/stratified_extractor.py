"""Byte-level reference and exact arithmetic checks for the two stratified extractors.

Bit zero is the low bit of the first byte. The Toeplitz entry for sample
bit j and output bit i is seed bit j + output_bits - 1 - i. The two
profiles correspond to PSIC.StratifiedKey and PSIC.StratifiedKey512.
"""

from collections.abc import Callable
from dataclasses import dataclass
from math import comb


@dataclass(frozen=True)
class Profile:
    rows: int
    column_bits: int
    block_bytes: int
    output_bytes: int

    @property
    def columns(self) -> int:
        return 1 << self.column_bits

    @property
    def sample_bytes(self) -> int:
        return self.rows * self.block_bytes

    @property
    def output_bits(self) -> int:
        return 8 * self.output_bytes

    @property
    def seed_bits(self) -> int:
        return 8 * self.sample_bytes + self.output_bits - 1


PAD_256 = Profile(rows=40, column_bits=5, block_bytes=96, output_bytes=32)
PAD_512 = Profile(rows=48, column_bits=4, block_bytes=128, output_bytes=64)

PAD_768 = Profile(rows=48, column_bits=4, block_bytes=128, output_bytes=96)

# Original module constants describe the default profile.
ROWS = PAD_256.rows
COLUMNS = PAD_256.columns
BLOCK_BYTES = PAD_256.block_bytes
SAMPLE_BYTES = PAD_256.sample_bytes
OUTPUT_BITS = PAD_256.output_bits
SEED_BITS = PAD_256.seed_bits


def sample_blocks(
    secret: bytes, read_at: Callable[[int, int], bytes], *, profile: Profile = PAD_256
) -> bytes:
    """Read one block per row, in stream order. Offsets and lengths are bytes."""
    key_bits = profile.rows * profile.column_bits
    if len(secret) != (key_bits + 7) // 8:
        raise ValueError(f"the secret must contain exactly {key_bits} bits")
    packed_columns = int.from_bytes(secret, "little")
    sample = bytearray()
    for row in range(profile.rows):
        column = (packed_columns >> (profile.column_bits * row)) & (profile.columns - 1)
        offset = (row * profile.columns + column) * profile.block_bytes
        block = read_at(offset, profile.block_bytes)
        if len(block) != profile.block_bytes:
            raise ValueError("incomplete broadcast block")
        sample.extend(block)
    return bytes(sample)


def extract_pad(sample: bytes, public_seed: bytes, *, profile: Profile = PAD_256) -> bytes:
    """Hash the retained sample with fresh independent randomness drawn after storage."""
    if len(sample) != profile.sample_bytes or len(public_seed) != (profile.seed_bits + 7) // 8:
        raise ValueError("incorrect sample or public seed length")
    diagonals = int.from_bytes(public_seed, "little") & ((1 << profile.seed_bits) - 1)
    bits = int.from_bytes(sample, "little")
    pad = 0
    for i in range(profile.output_bits):
        selected = bits & (diagonals >> (profile.output_bits - 1 - i))
        pad |= (selected.bit_count() % 2) << i
    return pad.to_bytes(profile.output_bytes, "little")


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
    rows, columns, block_bits = PAD_512.rows, PAD_512.columns, 8 * PAD_512.block_bytes
    cutoff, heavy_bits, output_bits = 99, 400, PAD_512.output_bits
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


def verify_768_certificate() -> None:
    """Check every hypothesis of PSIC.StratifiedKey768.stratified_extractsQ exactly.

    ext_extractsQ with r = 48, c = 16, b = 1,024, l = 768, h = 523, m = 102,
    tau = 2^949,870 (N - s - 130 for N = 10^6, s = 50,000), p1 = 2^-204,
    t0 = 2^-133 and eps = 2^-130.
    """
    from fractions import Fraction

    rows, columns, block_bits = PAD_768.rows, PAD_768.columns, 8 * PAD_768.block_bytes
    heavy_bits, cutoff, output_bits = 523, 102, PAD_768.output_bits
    broadcast_bits, storage_bits, tau_bits = 1_000_000, 50_000, 949_870
    blocks = rows * columns
    if (output_bits, blocks, tau_bits) != (768, 768, broadcast_bits - storage_bits - 130):
        raise ArithmeticError("768-bit profile: layout")
    # hF: fibres of the block map have 2^(N - r c b) points; hG: m heavy blocks, the rest free.
    fibre_bits = broadcast_bits - blocks * block_bits
    heavy_set_bits = cutoff * heavy_bits + (blocks - cutoff) * block_bits
    if (fibre_bits, heavy_set_bits) != (213_568, 53_346 + 681_984):
        raise ArithmeticError("768-bit profile: hF/hG exponents")
    # hp1: C(rc, m) G F <= p1 tau, checked with the exact binomial coefficient.
    if comb(blocks, cutoff) << (heavy_set_bits + fibre_bits + 204) > 1 << tau_bits:
        raise ArithmeticError("768-bit profile: hp1")
    # ht0sq: 2^l r^2 <= t0^2 2^(2h).
    if (rows * rows) << (output_bits + 2 * 133) > 1 << (2 * heavy_bits):
        raise ArithmeticError("768-bit profile: ht0sq")
    # heps: p1 + r ((m-1)/((r-1) c))^(r-1) + t0 <= eps, in exact rationals.
    total = (Fraction(1, 1 << 204) + rows * Fraction(cutoff - 1, (rows - 1) * columns) ** (rows - 1)
             + Fraction(1, 1 << 133))
    if total > Fraction(1, 1 << 130):
        raise ArithmeticError("768-bit profile: total error")
    # The 6,240-byte public seed holds the 49,919-bit Toeplitz seed and one unused bit.
    if (PAD_768.seed_bits, (PAD_768.seed_bits + 7) // 8) != (rows * block_bits + output_bits - 1, 6_240):
        raise ArithmeticError("768-bit profile: seed length")


if __name__ == "__main__":
    verify_certificate()
    print("Written proof (780 pairs, 1/2 factor): three errors <= 2^-132.")
    verify_lean_certificate()
    print("Lean budget (1,600 pairs, no 1/2 factor): total < 2^-130.")
    print("Extracts error <= 2^-130. BSM advantage <= 2^-128.")
    verify_512_certificate()
    print("192-bit key / 512-bit pad: extractor error < 2^-130 and BSM advantage <= 2^-128.")
    verify_768_certificate()
    print("192-bit key / 768-bit pad (StratifiedKey768): every ext_extractsQ hypothesis holds; error <= 2^-130.")
