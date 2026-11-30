import PSIC.Problems

/-!
# Walsh–Hadamard (Boolean Fourier) spectra

Fourier analysis over `GF(2)^n` is how many structured problems are
broken: a function whose spectrum has a large coefficient leaks a parity
(Goldreich–Levin, Kushilevitz–Mansour), and quantum Fourier sampling solves
every *abelian* hidden subgroup problem, which is why Shor breaks factoring
and discrete log.

A PSIC design heuristic for *primitives* (S-boxes, component functions) is
**spectral flatness**: no large Fourier coefficient for the attacker to
find. Bent functions are the extreme case. This file computes small
spectra exactly so the contrast is checked by the kernel rather than
asserted.

These examples are **not** evidence for the security of LPN. With
independent Bernoulli noise of rate `η`, the correlation of the labels
with the secret parity is `1 - 2η`. The signal is weakened but still
concentrated on that parity in expectation. LPN's hardness comes from
the **access model**: only random noisy samples, no chosen queries. With
membership queries, Goldreich–Levin / Kushilevitz–Mansour find the secret
efficiently.

    W_f(a) = Σ_{x ∈ {0,1}^n} (-1)^{f(x) ⊕ ⟨a, x⟩}
-/

namespace PSIC.Walsh
open PSIC.Problems

/-- All bit vectors of length `n`. -/
def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

def sgn (b : Bool) : Int := if b then -1 else 1

/-- Walsh–Hadamard coefficient of `f` at frequency `a`. -/
def walsh (n : Nat) (f : List Bool → Bool) (a : List Bool) : Int :=
  ((allVecs n).map fun x => sgn (Bool.xor (f x) (dot a x))).foldl (· + ·) 0

/-- A parity (linear) function: all its spectral weight sits on one frequency. -/
def parity₂ : List Bool → Bool := fun x => dot [true, true] x

/-- `x₀ ∧ x₁`, the smallest bent function: perfectly flat spectrum. -/
def bent₂ : List Bool → Bool
  | [a, b] => a && b
  | _ => false

theorem parity_spike : walsh 2 parity₂ [true, true] = 4 := by decide

theorem parity_zero_elsewhere :
    [[false, false], [false, true], [true, false]].all
      (fun a => walsh 2 parity₂ a == 0) = true := by decide

/-- Every coefficient of the bent function has absolute value `2 = √4`:
nothing stands out for a Fourier attack to find. -/
theorem bent_flat : (allVecs 2).all (fun a => (walsh 2 bent₂ a).natAbs == 2) = true := by
  decide

end PSIC.Walsh
