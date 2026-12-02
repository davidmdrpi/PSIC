#!/usr/bin/env python3
"""Deployment-scale parameters for the stratified sampler (PSIC.DeploymentProfile).

The Lean theorem `PSIC.DeploymentProfile.profile_bsm` (and `profile_reuse`)
holds for any broadcast length N, storage bound s, r rows of c blocks of b
bits and an l-bit Toeplitz pad, provided these integer inequalities hold
(e1 = e2 = e3 = 132 here, so the three error terms sum to 3/4 * 2^-130):

    hN  r c b <= N                                 (layout fits)
    hs  s + 130 <= N
    H1  r c + e1 + s + 130 + m h <= m b            (at most m - 1 heavy blocks)
    H2  r (m-1)^(r-1) 2^e2 <= ((r-1) c)^(r-1)      (a key avoids them)
    H3  2^l r^2 2^(2 e3) <= 2^(2 h)                (Toeplitz hashing)
    H4  2^-e1 + 2^-e2 + 2^-e3 <= 2^-130

This script finds, for a given adversary storage budget and storage fraction
s/N, the profile with the least honest work (r b bits read per round), checks
every inequality with exact integers, and prints the deployment table. With
--lean it prints the Lean instances; --check-lean verifies that
PSIC/DeploymentProfile.lean contains exactly those instances.
"""

from __future__ import annotations

import argparse
import math
import sys
from dataclasses import dataclass
from pathlib import Path

ELL = 512  # pad bits per round
E = 132  # e1 = e2 = e3
BLOCK_BITS = (1024, 2048, 4096, 8192)
BUDGETS = (("tb", "1 TB", 8 * 10**12), ("pb", "1 PB", 8 * 10**15), ("eb", "1 EB", 8 * 10**18))
FRACTIONS = (5, 25, 50, 75)  # adversary storage as a percentage of the broadcast
WINDOWS = (("1 s", 1), ("1 min", 60), ("1 h", 3600), ("1 day", 86400))
LEAN_FILE = Path(__file__).resolve().parent.parent / "PSIC" / "DeploymentProfile.lean"
BEGIN, END = "-- BEGIN GENERATED PROFILES", "-- END GENERATED PROFILES"


def heavy_bits(ell: int, r: int, e3: int = E) -> int:
    """Smallest h with 2^ell r^2 2^(2 e3) <= 2^(2 h)."""
    need = (1 << ell) * r * r * (1 << (2 * e3))
    return (need.bit_length() - 1 + (need & (need - 1) != 0) + 1) // 2


@dataclass(frozen=True)
class Profile:
    key: str
    label: str
    N: int
    s: int
    r: int
    c: int
    b: int
    m: int
    hb: int
    ell: int = ELL
    e: int = E

    def checks(self) -> dict[str, bool]:
        N, s, r, c, b, m, hb, ell, e = (self.N, self.s, self.r, self.c, self.b, self.m, self.hb,
                                        self.ell, self.e)
        return {
            "hN": r * c * b <= N,
            "hs": s + 130 <= N,
            "hr": r >= 2,
            "hm": 1 <= m <= r * c,
            "H1": r * c + e + s + 130 + m * hb <= m * b,
            "H2": r * (m - 1) ** (r - 1) * 2**e <= ((r - 1) * c) ** (r - 1),
            "H3": 2**ell * r * r * 2 ** (2 * e) <= 2 ** (2 * hb),
            "H4": 3 * 2**130 <= 2**e,  # 3 * 2^-e <= 2^-130
        }

    def valid(self) -> bool:
        return all(self.checks().values())

    @property
    def read_bytes(self) -> int:
        return self.r * self.b // 8

    @property
    def seed_bits(self) -> int:
        return self.r * self.b + self.ell - 1

    @property
    def key_bits(self) -> float:
        return self.r * math.log2(self.c)

    @property
    def key_bytes(self) -> int:
        """Fixed-width encoding: ceil(log2 c) bits per row."""
        return -(-self.r * (self.c - 1).bit_length() // 8)

    @property
    def fraction(self) -> float:
        return self.s / self.N

    def lean(self) -> str:
        n = self.key
        doc = (f"/-- {self.label} adversary storing {self.fraction:.0%} of the broadcast: {self.N:,} broadcast "
               f"bits ({fmt_bytes(self.N // 8)}), {self.r} rows of {self.c:,} blocks of {self.b:,} bits; "
               f"honest reads {self.read_bytes:,} bytes. -/")
        args = f"{self.ell} {self.hb} {self.m} {self.s} {self.e} {self.e} {self.e}"
        nn = "(by norm_num) " * 8
        types = (f"(Fin {self.r} → Fin {self.c}) → Str ({self.r} * {self.b} + {self.ell} - 1)")
        return f"""{doc}
theorem {n}_layout : {self.r} * {self.c} * {self.b} ≤ {self.N} := by norm_num

theorem {n}_bsm {{σ : Type*}} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ {self.s})
    (f : Str {self.N} → σ) (D : σ → {types} → (Fin {self.ell} → Bool) → Bool)
    (m₀ m₁ : Fin {self.ell} → Bool) :
    |PSIC.KeyExpansion.prob (Ext {n}_layout {self.ell}) f D m₁
      - PSIC.KeyExpansion.prob (Ext {n}_layout {self.ell}) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm {n}_layout {args} {nn.strip()}
    hσ f D m₀ m₁

theorem {n}_reuse {{σ : Type*}} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ {self.s})
    (f : σ → List (Str ({self.r} * {self.b} + {self.ell} - 1) × (Fin {self.ell} → Bool)) → Str {self.N} → σ)
    (D : σ → List (Str ({self.r} * {self.b} + {self.ell} - 1) × (Fin {self.ell} → Bool)) → (Fin {self.r} → Fin {self.c}) → Bool)
    (ms ms' : List (Fin {self.ell} → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext {n}_layout {self.ell}) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext {n}_layout {self.ell}) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse {n}_layout {args} {nn.strip()}
    hσ f D ms ms' hlen st₀
"""


def candidate(key: str, label: str, N: int, s: int, r: int, b: int) -> Profile | None:
    hb = heavy_bits(ELL, r)
    c = N // (r * b)
    if hb >= b or c < 2:
        return None
    m = max(1, -(-(r * c + E + s + 130) // (b - hb)))
    if m > 1:  # cheap float screen for H2; the exact integer check below decides
        slack = (r - 1) * math.log2((r - 1) * c) - math.log2(r) - (r - 1) * math.log2(m - 1) - E
        if slack < -2:
            return None
    p = Profile(key, label, N, s, r, c, b, m, hb)
    return p if p.valid() else None


def solve(key: str, label: str, N: int, s: int, blocks=BLOCK_BITS, r_max: int = 5000) -> Profile | None:
    """Least honest work (r b) over block sizes; the smallest feasible r for each b."""
    best = None
    for b in blocks:
        for r in range(2, r_max):
            if N // (r * b) < 2:
                break
            p = candidate(key, label, N, s, r, b)
            if p:
                if best is None or (p.r * p.b, p.key_bits) < (best.r * best.b, best.key_bits):
                    best = p
                break
    return best


def broadcast_bits(S: int, pct: int) -> int:
    """Least whole-byte broadcast N with S <= pct% of N (rounds up, never down)."""
    n = -(-S * 100 // pct)
    return -(-n // 8) * 8


def profiles() -> list[Profile]:
    out = [solve("lab_5", "50,000-bit (lab)", 10**6, 50_000, blocks=(1024,))]
    for key, label, S in BUDGETS:
        for pct in FRACTIONS:
            out.append(solve(f"{key}_{pct}", label, broadcast_bits(S, pct), S))
    return out


def fmt_bytes(n: float) -> str:
    for unit, scale in (("EB", 10**18), ("PB", 10**15), ("TB", 10**12), ("GB", 10**9), ("MB", 10**6),
                        ("KB", 10**3)):
        if n >= scale:
            return f"{n / scale:,.3g} {unit}"
    return f"{n:,.0f} B"


def fmt_rate(bits_per_s: float) -> str:
    for unit, scale in (("Ebit/s", 1e18), ("Pbit/s", 1e15), ("Tbit/s", 1e12), ("Gbit/s", 1e9), ("Mbit/s", 1e6)):
        if bits_per_s >= scale:
            return f"{bits_per_s / scale:,.3g} {unit}"
    return f"{bits_per_s:,.0f} bit/s"


def table(ps: list[Profile]) -> str:
    rows = ["| Adversary storage | s/N | Broadcast per round | Honest reads | Seed | Key | Rows × block | "
            + " | ".join(f"Rate, {w} round" for w, _ in WINDOWS) + " |",
            "|---|---|---|---|---|---|---|" + "---|" * len(WINDOWS)]
    for p in ps:
        rates = " | ".join(fmt_rate(p.N / sec) for _, sec in WINDOWS)
        rows.append(f"| {p.label} | {p.fraction:.0%} | {fmt_bytes(p.N / 8)} | {p.read_bytes:,} B | "
                    f"{fmt_bytes(p.seed_bits / 8)} | {p.key_bits:,.0f} bits | {p.r} × {p.b:,} bits | {rates} |")
    return "\n".join(rows)


def lean_block(ps: list[Profile]) -> str:
    return "\n".join([BEGIN, ""] + [p.lean() for p in ps] + [END])


def check_lean(ps: list[Profile]) -> bool:
    text = LEAN_FILE.read_text()
    i, j = text.find(BEGIN), text.find(END)
    return i >= 0 and j > i and text[i : j + len(END)] == lean_block(ps)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--lean", action="store_true", help="print the generated Lean instances")
    ap.add_argument("--check-lean", action="store_true", help="verify the Lean file's instances")
    ap.add_argument("--write-lean", action="store_true", help="replace the generated block in the Lean file")
    args = ap.parse_args(argv)
    ps = profiles()
    if any(p is None or not p.valid() for p in ps):
        print("a profile is infeasible", file=sys.stderr)
        return 1
    if args.lean:
        print(lean_block(ps))
        return 0
    if args.write_lean:
        text = LEAN_FILE.read_text()
        i, j = text.find(BEGIN), text.find(END)
        if i < 0 or j < i:
            raise SystemExit("markers not found")
        LEAN_FILE.write_text(text[:i] + lean_block(ps) + text[j + len(END):])
        return 0
    if args.check_lean:
        ok = check_lean(ps)
        print("Lean instances match the solver" if ok else "Lean instances DIFFER from the solver")
        return 0 if ok else 1
    print(table(ps))
    print()
    for p in ps:
        print(f"{p.key}: N={p.N} s={p.s} r={p.r} c={p.c} b={p.b} m={p.m} h={p.hb}  all checks pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
