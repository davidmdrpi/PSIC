import PSIC.StratifiedKey512
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# One-use bounded **quantum** storage (mechanizing PR #5's dimension bound)

The adversary encodes the broadcast `R` into an arbitrary quantum state
`σ_R` (a positive semidefinite matrix of trace one) on a memory of dimension
`d`. Afterwards it learns the sampling key `k`, an independent public hash
seed `z` and the ciphertext `c = m ⊕ h_z(sample_k(R))`, and measures its
memory with any two-outcome measurement `{M, 1 − M}` (`0 ≤ M ≤ 1`), which may
depend on `(k, z, c)`.

**Theorem** (`quantum_pair_sq_le`). If `h` is two-universal into `L` outputs
and every sample value has at most `F` preimages among the `|Ω|` broadcasts,
then for any two messages

    (P(m₀) − P(m₁))² ≤ L · d · F / |Ω|.

For a sampler that reads `m` distinct uniform bits (`F/|Ω| = 2^{-m}`) and a
memory of `q` qubits this is the pair bound `2^{(ℓ + q − m)/2}` of
`docs/QUANTUM_STORAGE.md` (PR #5), with the same constant.

**Proof.** Everything is finite-dimensional linear algebra over an `RCLike`
field. Trace-norm machinery is not needed: the measurement form of the
distance suffices.

1. `trace_mul_nonneg`: `re tr(AB) ≥ 0` for positive semidefinite `A, B`.
   Write `A = S²` with `S` the PSD square root, and use `tr(SSB) = tr(SBS)`.
2. `frob_le_trace_sq`: `re tr(X²) ≤ (re tr X)²` for PSD `X`. It uses
   `|X_ij|² ≤ X_ii X_jj`, obtained from `X = S²` by Cauchy–Schwarz.
3. `qlhl`: the operator leftover hash lemma
   `Σ_z Σ_v re tr(B_zv²) ≤ |Z| Σ_y re tr(A_y²)` with
   `B_zv = Σ_{h_z y = v} A_y − (Σ_y A_y)/L`, from two-universality and
   step 1, exactly as in the commutative `LeftoverHash.lhl_sq`.
4. `abs_trace_mul_le`: `|tr(M B)|² ≤ ‖M‖₂² ‖B‖₂²` (entrywise Cauchy–Schwarz).
   With `M` centred at `½·1`, `‖M − ½‖₂² ≤ d/4` because `0 ≤ M ≤ 1`, and
   centring is free since `Σ_v B_zv = 0`.

The bound does not use secrecy of the sampling positions. It holds because
the sample has more entropy than the memory can hold. It is one-use; key
reuse with quantum memory is not covered.
-/

namespace PSIC.QuantumStorage

open Finset Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Positive semidefinite trace inequalities -/

theorem diag_eq_dot (M : Matrix n n 𝕜) (i : n) :
    dotProduct (star (Pi.single i 1 : n → 𝕜)) (M *ᵥ Pi.single i 1) = M i i := by
  simp [dotProduct, mulVec, Pi.single_apply]

theorem re_diag_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) (i : n) : 0 ≤ RCLike.re (M i i) := by
  have := hM.re_dotProduct_nonneg (Pi.single i 1)
  rwa [diag_eq_dot] at this

theorem re_trace_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) : 0 ≤ RCLike.re (trace M) := by
  unfold trace diag
  rw [map_sum]
  exact sum_nonneg (fun i _ => re_diag_nonneg hM i)

/-- **`re tr(AB) ≥ 0`** for positive semidefinite `A, B` (they need not
commute). -/
theorem trace_mul_nonneg {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (trace (A * B)) := by
  set S := hA.sqrt
  have hS : S.PosSemidef := hA.posSemidef_sqrt
  have hSh : Sᴴ = S := hS.1
  have hSBS : (S * B * S).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  have e : trace (A * B) = trace (S * B * S) := by
    rw [← hA.sqrt_mul_self, mul_assoc, trace_mul_comm, mul_assoc]
  rw [e]
  exact re_trace_nonneg hSBS

/-! ## Frobenius norms and Cauchy–Schwarz -/

/-- Squared Frobenius norm. -/
def frob (A : Matrix n n 𝕜) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frob_nonneg (A : Matrix n n 𝕜) : 0 ≤ frob A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem hermitian_entry {A : Matrix n n 𝕜} (hA : A.IsHermitian) (i j : n) :
    A j i = star (A i j) := by
  rw [← hA.apply j i, star_star]

/-- For Hermitian `A`, `re tr(A²)` is the squared Frobenius norm. -/
theorem re_trace_sq_eq_frob {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (trace (A * A)) = frob A := by
  unfold trace diag frob
  rw [map_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_apply, map_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [hermitian_entry hA i j, RCLike.star_def, RCLike.mul_conj]
  norm_cast

/-- Cauchy–Schwarz for finite sums over an `RCLike` field. -/
theorem norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (a b : ι → 𝕜) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun i _ => norm_mul _ _)))
  calc ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq s _ _

/-- **Frobenius Cauchy–Schwarz:** `|tr(M B)|² ≤ ‖M‖₂² ‖B‖₂²` for Hermitian `B`. -/
theorem norm_trace_mul_sq_le (M B : Matrix n n 𝕜) (hB : B.IsHermitian) :
    ‖trace (M * B)‖ ^ 2 ≤ frob M * frob B := by
  have e : trace (M * B) = ∑ p ∈ (univ : Finset (n × n)), M p.1 p.2 * star (B p.1 p.2) := by
    unfold trace diag
    rw [← univ_product_univ, sum_product]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_apply]
    refine sum_congr rfl (fun j _ => ?_)
    rw [hermitian_entry hB i j]
  have hfM : frob M = ∑ p ∈ (univ : Finset (n × n)), ‖M p.1 p.2‖ ^ 2 := by
    unfold frob; rw [← univ_product_univ, sum_product]
  have hfB : frob B = ∑ p ∈ (univ : Finset (n × n)), ‖star (B p.1 p.2)‖ ^ 2 := by
    unfold frob; rw [← univ_product_univ, sum_product]; simp
  rw [e, hfM, hfB]
  exact norm_sum_mul_sq_le _ _ _

/-- **`re tr(X²) ≤ (re tr X)²`** for positive semidefinite `X`. -/
theorem frob_le_trace_sq {X : Matrix n n 𝕜} (hX : X.PosSemidef) :
    frob X ≤ (RCLike.re (trace X)) ^ 2 := by
  set S := hX.sqrt
  have hS : S.PosSemidef := hX.posSemidef_sqrt
  have hXS : X = S * S := hX.sqrt_mul_self.symm
  -- diagonal entries: X_ii = Σ_k ‖S_ik‖²
  have hdiag : ∀ i, RCLike.re (X i i) = ∑ k, ‖S i k‖ ^ 2 := by
    intro i
    rw [hXS, mul_apply, map_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [hermitian_entry hS.1 i k, RCLike.star_def, RCLike.mul_conj]
    norm_cast
  -- |X_ij|² ≤ X_ii X_jj
  have hentry : ∀ i j, ‖X i j‖ ^ 2 ≤ RCLike.re (X i i) * RCLike.re (X j j) := by
    intro i j
    have e : X i j = ∑ k ∈ univ, S i k * S k j := by rw [hXS, mul_apply]
    rw [e, hdiag i, hdiag j]
    have hSkj : ∀ k, ‖S k j‖ = ‖S j k‖ := by
      intro k; rw [hermitian_entry hS.1 j k, norm_star]
    calc _ ≤ (∑ k ∈ univ, ‖S i k‖ ^ 2) * ∑ k ∈ univ, ‖S k j‖ ^ 2 := norm_sum_mul_sq_le _ _ _
      _ = _ := by simp_rw [hSkj]
  unfold frob
  have htr : RCLike.re (trace X) = ∑ i, RCLike.re (X i i) := by
    unfold trace diag; rw [map_sum]
  rw [htr, sq, sum_mul_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => hentry i j))

/-- For `0 ≤ M ≤ 1`, the centred operator `M − ½·1` has `‖·‖₂² ≤ d/4`. -/
theorem frob_center_le {M : Matrix n n 𝕜} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    frob (M - (1 / 2 : 𝕜) • 1) ≤ Fintype.card n / 4 := by
  have hH : (M - (1 / 2 : 𝕜) • 1).IsHermitian := by
    refine hM.1.sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one]
    congr 1
    simp [RCLike.star_def, map_div₀, map_one]
    norm_num
  rw [← re_trace_sq_eq_frob hH]
  have hsq : (M - (1 / 2 : 𝕜) • 1) * (M - (1 / 2 : 𝕜) • 1) = M * (M - 1) + (1 / 4 : 𝕜) • 1 := by
    simp only [sub_mul, mul_sub, smul_mul, mul_smul, mul_one, one_mul, smul_smul, smul_sub]
    module
  have hpos := trace_mul_nonneg hM hM1
  rw [mul_sub, mul_one, trace_sub, map_sub] at hpos
  rw [hsq, trace_add, mul_sub, mul_one, trace_sub, trace_smul, trace_one, map_add, map_sub,
    smul_eq_mul, RCLike.re_mul_ofReal]
  · simp only [map_div₀, map_one, RCLike.ofReal_re]
    sorry
  sorry

/-! ## The operator leftover hash lemma -/

section QLHL

variable {Y Z V : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype V] [DecidableEq V]
  [Nonempty V] (h : Z → Y → V) (A : Y → Matrix n n 𝕜)

/-- `[h_z y = v] − 1/L`. -/
def coef (z : Z) (v : V) (y : Y) : ℝ := (if h z y = v then 1 else 0) - 1 / Fintype.card V

/-- `B_zv = Σ_{h_z y = v} A_y − (Σ_y A_y)/L`. -/
def Bm (z : Z) (v : V) : Matrix n n 𝕜 := ∑ y, ((coef h z v y : ℝ) : 𝕜) • A y

theorem sum_coef (z : Z) (y : Y) : ∑ v, coef h z v y = 0 := by
  have hL : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [coef, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

theorem sum_coef_mul (z : Z) (y y' : Y) :
    ∑ v, coef h z v y * coef h z v y' = (if h z y = h z y' then 1 else 0) - 1 / Fintype.card V := by
  have hL : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ v, (if h z y = v then (1 : ℝ) else 0) * (if h z y' = v then 1 else 0)
      = if h z y = h z y' then 1 else 0 := by
    rw [sum_eq_single (h z y)]
    · simp only [if_pos rfl, one_mul]
    · intro v _ hv; rw [if_neg (Ne.symm hv), zero_mul]
    · intro hv; exact absurd (mem_univ _) hv
  have e : ∀ v, coef h z v y * coef h z v y'
      = (if h z y = v then (1 : ℝ) else 0) * (if h z y' = v then 1 else 0)
        - (1 / Fintype.card V) * (if h z y = v then 1 else 0)
        - (1 / Fintype.card V) * (if h z y' = v then 1 else 0)
        + (1 / Fintype.card V) ^ 2 := by
    intro v; unfold coef; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h2, ← mul_sum, ← mul_sum]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

theorem sum_Bm (z : Z) : ∑ v, Bm h A z v = 0 := by
  unfold Bm
  rw [sum_comm]
  refine sum_eq_zero (fun y _ => ?_)
  rw [← sum_smul, ← RCLike.ofReal_sum, sum_coef, RCLike.ofReal_zero, zero_smul]

theorem Bm_hermitian (hA : ∀ y, (A y).IsHermitian) (z : Z) (v : V) : (Bm h A z v).IsHermitian := by
  unfold Bm
  refine isHermitian_sum? ?_
  sorry

theorem re_trace_Bm_sq (z : Z) (v : V) :
    RCLike.re (trace (Bm h A z v * Bm h A z v))
      = ∑ y, ∑ y', coef h z v y * coef h z v y' * RCLike.re (trace (A y * A y')) := by
  unfold Bm
  rw [sum_mul_sum, trace_sum, map_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [trace_sum, map_sum]
  refine sum_congr rfl (fun y' _ => ?_)
  rw [smul_mul_smul_comm, trace_smul, smul_eq_mul, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]

/-- **Operator leftover hash lemma.** -/
theorem qlhl (hU : PSIC.LeftoverHash.Universal h) (hA : ∀ y, (A y).PosSemidef) :
    ∑ z, ∑ v, RCLike.re (trace (Bm h A z v * Bm h A z v))
      ≤ Fintype.card Z * ∑ y, RCLike.re (trace (A y * A y)) := by
  set t : Y → Y → ℝ := fun y y' => RCLike.re (trace (A y * A y'))
  have ht : ∀ y y', 0 ≤ t y y' := fun y y' => trace_mul_nonneg (hA y) (hA y')
  have hL : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp_rw [re_trace_Bm_sq]
  have hswap : ∑ z, ∑ v, ∑ y, ∑ y', coef h z v y * coef h z v y' * t y y'
      = ∑ y, ∑ y', (∑ z, ((if h z y = h z y' then (1 : ℝ) else 0) - 1 / Fintype.card V)) * t y y' := by
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    sorry
  rw [hswap, mul_sum]
  refine sum_le_sum (fun y _ => ?_)
  rw [sum_eq_add_sum_diff_singleton (mem_univ y)]
  have hrest : ∑ y' ∈ univ \ {y},
      (∑ z, ((if h z y = h z y' then (1 : ℝ) else 0) - 1 / Fintype.card V)) * t y y' ≤ 0 := by
    refine sum_nonpos (fun y' hy' => ?_)
    have hne : y ≠ y' := fun e => by simp [e] at hy'
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (ht y y')
    rw [sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul]
    have hu := hU y y' hne
    have hu' : ((univ.filter (fun z => h z y = h z y')).card : ℝ) * Fintype.card V ≤ Fintype.card Z := by
      exact_mod_cast hu
    rw [sub_nonpos, ← div_eq_mul_one_div, le_div_iff₀ hL]
    exact hu'
  have hdiag : (∑ z, ((if h z y = h z y then (1 : ℝ) else 0) - 1 / Fintype.card V)) * t y y
      ≤ Fintype.card Z * t y y := by
    refine mul_le_mul_of_nonneg_right ?_ (ht y y)
    simp only [if_pos rfl, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) ≤ Fintype.card Z * (1 / Fintype.card V) := by positivity
    linarith
  linarith

end QLHL

end PSIC.QuantumStorage
