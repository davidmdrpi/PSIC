"""Compare the byte interface with the address and Toeplitz equations in Lean."""

import hashlib
import unittest

import stratified_extractor
from stratified_extractor import PAD_256, PAD_512, PAD_768, extract_pad, sample_blocks


class StratifiedReferenceTests(unittest.TestCase):
    def test_both_layouts_and_pads(self):
        broadcast = hashlib.shake_256(b"PSIC byte layout test").digest(125_000)
        for profile, rows, columns, width, output_bits in (
            (PAD_256, 40, 32, 96, 256),
            (PAD_512, 48, 16, 128, 512),
            (PAD_768, 48, 16, 128, 768),  # the testbed's wire profile 3
        ):
            with self.subTest(output_bits=output_bits):
                # Exercise every column, including five-bit digits crossing byte boundaries.
                selected = [(7 * row + 3) % columns for row in range(rows)]
                key = sum(column * columns**row for row, column in enumerate(selected))
                key_bytes = key.to_bytes(25 if output_bits == 256 else 24, "little")
                offsets = [(row * columns + column) * width for row, column in enumerate(selected)]
                reads = []

                def read_at(offset, length):
                    reads.append((offset, length))
                    return broadcast[offset : offset + length]

                sample = sample_blocks(key_bytes, read_at, profile=profile)
                self.assertEqual(reads, [(offset, width) for offset in offsets])
                self.assertEqual(sample, b"".join(broadcast[o : o + width] for o in offsets))

                n = rows * width * 8
                last = n + output_bits - 2
                diagonals = [0, 7, output_bits - 1, n // 2 + 3, n - 1, last]
                seed = bytearray((last + 8) // 8)
                for d in diagonals:
                    seed[d // 8] |= 1 << (d % 8)

                # Evaluate each row directly. A set seed bit d touches sample bit j = d+i+1-ℓ.
                expected = bytearray(output_bits // 8)
                for i in range(output_bits):
                    for d in diagonals:
                        j = d + i + 1 - output_bits
                        if 0 <= j < n and (sample[j // 8] >> (j % 8)) & 1:
                            expected[i // 8] ^= 1 << (i % 8)
                self.assertEqual(extract_pad(sample, bytes(seed), profile=profile), expected)
                seed[-1] |= 0x80
                self.assertEqual(extract_pad(sample, bytes(seed), profile=profile), expected)
                if profile == PAD_256:
                    self.assertEqual(sample_blocks(key_bytes, read_at), sample)
                    self.assertEqual(extract_pad(sample, bytes(seed)), expected)

    def test_768_is_not_an_extension_of_512(self):
        # Profile 3 is its own Toeplitz matrix (longer seed), not the 512-bit pad plus 256 bits.
        sample = hashlib.shake_256(b"768 sample").digest(PAD_768.sample_bytes)
        seed = hashlib.shake_256(b"768 seed").digest((PAD_768.seed_bits + 7) // 8)
        pad = extract_pad(sample, seed, profile=PAD_768)
        self.assertEqual(len(pad), 96)
        short = extract_pad(sample, seed[: (PAD_512.seed_bits + 7) // 8], profile=PAD_512)
        self.assertNotEqual(pad[:64], short)

    def test_numerical_certificates(self):
        stratified_extractor.verify_512_certificate()
        stratified_extractor.verify_768_certificate()

    def test_768_lengths(self):
        with self.assertRaises(ValueError):
            sample_blocks(bytes(25), lambda _, n: bytes(n), profile=PAD_768)
        for size, seed_size in ((6143, 6240), (6144, 6239), (6144, 6208)):
            with self.assertRaises(ValueError):
                extract_pad(bytes(size), bytes(seed_size), profile=PAD_768)

    def test_512_lengths(self):
        with self.assertRaises(ValueError):
            sample_blocks(bytes(25), lambda _, n: bytes(n), profile=PAD_512)
        with self.assertRaises(ValueError):
            sample_blocks(bytes(24), lambda _, n: bytes(n - 1), profile=PAD_512)
        for size, seed_size in ((6143, 6208), (6144, 6207)):
            with self.assertRaises(ValueError):
                extract_pad(bytes(size), bytes(seed_size), profile=PAD_512)


if __name__ == "__main__":
    unittest.main()
