"""Finite checks for docs/QUANTUM_STORAGE.md. Uses only the Python standard library."""

from dataclasses import replace
from math import hypot, isclose, sqrt

from stratified_extractor import PAD_256, PAD_512


def check_profile(profile, qubits, expected_exponent):
    sample_bits = 8 * profile.sample_bytes
    exponent_twice = sample_bits - qubits - profile.output_bits
    assert exponent_twice == 2 * expected_exponent
    assert profile.rows * profile.columns * profile.block_bytes * 8 <= 1_000_000
    assert profile.seed_bits == sample_bits + profile.output_bits - 1
    return sample_bits


def check_finite_bounds():
    for profile, max_qubits in ((PAD_256, 30_208), (PAD_512, 48_384)):
        sample_bits = check_profile(profile, max_qubits, 128)
        assert sample_bits - (max_qubits + 1) - profile.output_bits < 256
        assert sample_bits <= 50_000
        key_bits = profile.rows * profile.column_bits
        # At eta=2^-128, sqrt(2)*eta < sqrt(2^-d)/4; square and clear denominators.
        assert (32 << key_bits) < 1 << 256
        assert key_bits + 1 < profile.output_bits
        # The half-marked row witness has probability 2^-rows (even column count).
        assert profile.columns % 2 == 0
        assert 4 * 128 > profile.rows
        assert 100 * profile.columns <= 15 * 8 * profile.block_bytes
        print(f"{profile.output_bits}-bit pad: {max_qubits:,} qubits, pair bound 2^-128")

    required = 50_000 + PAD_512.output_bits + 256
    row_bits_per_extra_byte = 8 * PAD_512.rows
    min_bytes = (required + row_bits_per_extra_byte - 1) // row_bits_per_extra_byte
    assert min_bytes == 133
    wider = replace(PAD_512, block_bytes=min_bytes)
    assert check_profile(wider, 50_000, 280) == 51_072
    assert wider.seed_bits == 51_583
    assert 8 * wider.rows * (min_bytes - 1) < required <= 8 * wider.sample_bytes
    print("133-byte blocks: 50,000 qubits, 51,072 read bits, pair bound 2^-280")


def check_noncommuting_example():
    """One row, two 4-bit blocks, a late 1x4 Toeplitz hash, and one qubit.

    Encode the low bit of each block along two incompatible Bloch axes.
    For each disclosed (key, seed) compute the trace distance between
    ciphertext/quantum-memory states for messages zero and one.
    """
    distance_sum = 0.0
    for key in range(2):
        for seed in range(16):
            # Ciphertext zero in message world 0 minus ciphertext zero in
            # world 1. Ciphertext one gives the negative of this 2x2 block.
            trace = x = z = 0.0
            for broadcast in range(256):
                sample = (broadcast >> (4 * key)) & 15
                pad = (sample & seed).bit_count() % 2
                signed_weight = (1 - 2 * pad) / 256
                trace += signed_weight
                x += signed_weight * (1 - 2 * (broadcast & 1)) / sqrt(2)
                z += signed_weight * (1 - 2 * ((broadcast >> 4) & 1)) / sqrt(2)
            radius = hypot(x, z)
            distance_sum += (abs(trace + radius) + abs(trace - radius)) / 2
    distance = distance_sum / 32
    # Per key only the zero mask and the mask for its encoded bit contribute.
    assert isclose(distance, (1 + 1 / sqrt(2)) / 16, abs_tol=1e-14)
    assert distance <= 0.5  # m=4, q=1, output_bits=1
    print(f"One-qubit disclosed-seed example: pair distance {distance:.9f}")


if __name__ == "__main__":
    check_finite_bounds()
    check_noncommuting_example()
