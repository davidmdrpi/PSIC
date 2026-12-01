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

**Theorem** (`quantum_pair_sq_le`). If `h` is two-universal into `L = 2^ℓ`
outputs and every sample value has at most `F` preimages among the `|Ω|`
broadcasts, then for any two messages

    (P(m₀) − P(m₁))² ≤ L · d · F / |Ω|.

For a sampler that reads `m` distinct uniform bits (`F/|Ω| = 2^{-m}`) and a
memory of `q` qubits (`d ≤ 2^q`) this is the pair bound `2^{(ℓ + q − m)/2}`
of `docs/QUANTUM_STORAGE.md` (PR #5), with the same constant.

**Instances** (`sampler_pair_sq_le` with `card_fiber_sample`):

| theorem | key | sample `m` | pad `ℓ` | qubits `q` | advantage |
|---|---|---|---|---|---|
| `stratified_quantum` | 200 bits (`StratifiedKey`) | 30,720 | 256 | 30,208 | `≤ 2^{-128}` |
| `stratified512_quantum` | 192 bits (`StratifiedKey512`) | 49,152 | 512 | 48,384 | `≤ 2^{-128}` |
| `blocks133_quantum` | 192 bits, 133-byte blocks | 51,072 | 512 | 50,000 | `≤ 2^{-280}` |

**Proof.** Everything is finite-dimensional linear algebra over an `RCLike`
field (`ℝ` or `ℂ`). Trace-norm machinery is not needed: the measurement form
of the distance suffices.

1. `trace_mul_nonneg`: `re tr(AB) ≥ 0` for positive semidefinite `A, B`.
   Write `A = S²` with `S` the PSD square root, and use `tr(SSB) = tr(SBS)`.
2. `frob_le_trace_sq`: `re tr(X²) ≤ (re tr X)²` for PSD `X`. It uses
   `|X_ij|² ≤ X_ii X_jj`, obtained from `X = S²` by Cauchy–Schwarz.
3. `qlhl`: the operator leftover hash lemma
   `Σ_z Σ_v re tr(B_zv²) ≤ |Z| Σ_y re tr(A_y²)` with
   `B_zv = Σ_{h_z y = v} A_y − (Σ_y A_y)/L`, from two-universality and
   step 1, exactly as in the commutative `LeftoverHash.lhl_sq`.
4. `norm_trace_mul_sq_le`: `|tr(M B)|² ≤ ‖M‖₂² ‖B‖₂²` (entrywise
   Cauchy–Schwarz). With `M` centred at `½·1`, `‖M − ½‖₂² ≤ d/4` because
   `0 ≤ M ≤ 1` (`frob_center_le`), and centring is free since `Σ_v B_zv = 0`
   (`sum_centre`).
5. `key_identity`: for each key, the acceptance count is
   `|Ω| · Σ_z Σ_v re tr(M_{z,m⊕v} B_zv)` plus a term independent of `m`
   (`sum_xor_shift_real`). `key_sq_le` bounds the first term by steps 1–4,
   and Cauchy–Schwarz over keys finishes.

**Scope.** The adversary's encoding `R ↦ σ_R` is arbitrary (any density
matrices, so randomized encodings are included); its final measurement may
depend on the key, the seed and the ciphertext. The bound is proved key by
key, so it does not use secrecy of the sampling positions: it holds because
the sample has more uniform bits than the memory has qubits. It is
**one-use**. Key reuse against quantum memory is not covered, and neither is
a 50,000-qubit adversary against the original 30,720- and 49,152-bit
samples (open, see PR #5).
-/

namespace PSIC.QuantumStorage

open Finset Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Positive semidefinite trace inequalities -/

theorem diag_eq_dot (M : Matrix n n 𝕜) (i : n) :
    dotProduct (star (Pi.single i 1 : n → 𝕜)) (M *ᵥ Pi.single i 1) = M i i := by
  simp [dotProduct, mulVec, Pi.single_apply]

theorem re_diag_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) (i : n) : 0 ≤ RCLike.re (M i i) := by
  have := hM.re_dotProduct_nonneg (Pi.single i 1)
  rwa [diag_eq_dot] at this

theorem re_trace_nonneg {M : Matrix n n 𝕜} (hM : M.PosSemidef) : 0 ≤ RCLike.re (trace M) := by
  unfold Matrix.trace Matrix.diag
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
  rw [← hA.apply j i]

/-- For Hermitian `A`, `re tr(A²)` is the squared Frobenius norm. -/
theorem re_trace_sq_eq_frob {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    RCLike.re (trace (A * A)) = frob A := by
  unfold Matrix.trace Matrix.diag frob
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
    unfold Matrix.trace Matrix.diag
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
    unfold Matrix.trace Matrix.diag; rw [map_sum]
  rw [htr, sq, sum_mul_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => hentry i j))

/-- For `0 ≤ M ≤ 1`, the centred operator `M − ½·1` has `‖·‖₂² ≤ d/4`. -/
theorem frob_center_le {M : Matrix n n 𝕜} (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) :
    frob (M - (1 / 2 : 𝕜) • 1) ≤ Fintype.card n / 4 := by
  have hH : (M - (1 / 2 : 𝕜) • 1).IsHermitian := by
    refine hM.1.sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one]
    congr 1
    rw [show (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) by push_cast; rfl, RCLike.star_def, RCLike.conj_ofReal]
  rw [← re_trace_sq_eq_frob hH]
  have hsq : (M - (1 / 2 : 𝕜) • 1) * (M - (1 / 2 : 𝕜) • 1) = M * (M - 1) + (1 / 4 : 𝕜) • 1 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, smul_smul]
    module
  have hpos := trace_mul_nonneg hM hM1
  rw [mul_sub, mul_one, trace_sub, map_sub] at hpos
  have hc : RCLike.re ((1 / 4 : 𝕜) * (Fintype.card n : 𝕜)) = Fintype.card n / 4 := by
    rw [show (1 / 4 : 𝕜) * (Fintype.card n : 𝕜) = ((Fintype.card n / 4 : ℝ) : 𝕜) by
      push_cast; ring, RCLike.ofReal_re]
  rw [hsq, trace_add, mul_sub, mul_one, trace_sub, trace_smul, trace_one, map_add, map_sub,
    smul_eq_mul, hc]
  linarith

/-! ## The operator leftover hash lemma -/

section QLHL

variable {Y Z V : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype V] [DecidableEq V]
  [Nonempty V] (h : Z → Y → V) (A : Y → Matrix n n 𝕜)

/-- `[h_z y = v] − 1/L`. -/
noncomputable def coef (z : Z) (v : V) (y : Y) : ℝ := (if h z y = v then 1 else 0) - 1 / Fintype.card V

/-- `B_zv = Σ_{h_z y = v} A_y − (Σ_y A_y)/L`. -/
noncomputable def Bm (z : Z) (v : V) : Matrix n n 𝕜 := ∑ y, ((coef h z v y : ℝ) : 𝕜) • A y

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
    · rw [if_pos rfl, one_mul]
      by_cases hh : h z y = h z y'
      · rw [if_pos hh.symm, if_pos hh]
      · rw [if_neg (Ne.symm hh), if_neg hh]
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
  rw [IsHermitian, conjTranspose_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [conjTranspose_smul, (hA y).eq, RCLike.star_def, RCLike.conj_ofReal]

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
  simp_rw [re_trace_Bm_sq]
  set t : Y → Y → ℝ := fun y y' => RCLike.re (trace (A y * A y')) with ht_def
  have ht : ∀ y y', 0 ≤ t y y' := fun y y' => trace_mul_nonneg (hA y) (hA y')
  have hL : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hswap : ∑ z, ∑ v, ∑ y, ∑ y', coef h z v y * coef h z v y' * t y y'
      = ∑ y, ∑ y', (∑ z, ((if h z y = h z y' then (1 : ℝ) else 0) - 1 / Fintype.card V)) * t y y' := by
    calc ∑ z, ∑ v, ∑ y, ∑ y', coef h z v y * coef h z v y' * t y y'
        = ∑ z, ∑ y, ∑ y', (∑ v, coef h z v y * coef h z v y') * t y y' := by
          refine sum_congr rfl (fun z _ => ?_)
          rw [sum_comm]
          refine sum_congr rfl (fun y _ => ?_)
          rw [sum_comm]
          refine sum_congr rfl (fun y' _ => ?_)
          rw [sum_mul]
      _ = ∑ z, ∑ y, ∑ y', ((if h z y = h z y' then (1 : ℝ) else 0) - 1 / Fintype.card V)
            * t y y' := by
          simp_rw [sum_coef_mul]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl (fun y _ => ?_)
          rw [sum_comm]
          refine sum_congr rfl (fun y' _ => ?_)
          rw [sum_mul]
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
    simp only [if_pos rfl, if_true, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : (0 : ℝ) ≤ Fintype.card Z * (1 / Fintype.card V) := by positivity
    linarith
  linarith

end QLHL

/-! ## Positive semidefinite combinations -/

theorem psd_smul {A : Matrix n n 𝕜} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : 𝕜) • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, hA.1.eq, RCLike.star_def, RCLike.conj_ofReal]
  · rw [smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (RCLike.ofReal_nonneg.mpr hr) (hA.2 x)

theorem psd_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix n n 𝕜)
    (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction _ PosSemidef (fun _ _ => PosSemidef.add) PosSemidef.zero hA

/-! ## The per-key bound -/

section Key

variable {Y Z V : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype V] [DecidableEq V]
  [Nonempty V] (h : Z → Y → V) (A : Y → Matrix n n 𝕜)

/-- Centring is free: `Σ_v B_zv = 0`. -/
theorem sum_centre (Mz : Z → V → Matrix n n 𝕜) (z : Z) :
    ∑ v, RCLike.re (trace (Mz z v * Bm h A z v))
      = ∑ v, RCLike.re (trace ((Mz z v - (1 / 2 : 𝕜) • 1) * Bm h A z v)) := by
  have h0 : ∑ v, RCLike.re (trace (((1 / 2 : 𝕜) • (1 : Matrix n n 𝕜)) * Bm h A z v)) = 0 := by
    rw [← map_sum, ← trace_sum, ← mul_sum, sum_Bm, mul_zero, trace_zero, map_zero]
  simp_rw [sub_mul, trace_sub, map_sub]
  rw [sum_sub_distrib, h0, sub_zero]

/-- One measurement against one `B`: `(re tr((M − ½)B))² ≤ (d/4) re tr(B²)`. -/
theorem term_sq_le (M B : Matrix n n 𝕜) (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef)
    (hB : B.IsHermitian) :
    (RCLike.re (trace ((M - (1 / 2 : 𝕜) • 1) * B))) ^ 2
      ≤ Fintype.card n / 4 * RCLike.re (trace (B * B)) := by
  rw [re_trace_sq_eq_frob hB]
  calc _ ≤ ‖trace ((M - (1 / 2 : 𝕜) • 1) * B)‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (RCLike.abs_re_le_norm _) 2
    _ ≤ frob (M - (1 / 2 : 𝕜) • 1) * frob B := norm_trace_mul_sq_le _ _ hB
    _ ≤ _ := mul_le_mul_of_nonneg_right (frob_center_le hM hM1) (frob_nonneg B)

/-- **Per-key bound.** For any two-outcome measurements `M_zv`,
`(Σ_z Σ_v re tr(M_zv B_zv))² ≤ |Z|² · L · (d/4) · Σ_y (re tr A_y)²`. -/
theorem key_sq_le (hU : PSIC.LeftoverHash.Universal h) (hA : ∀ y, (A y).PosSemidef)
    (Mz : Z → V → Matrix n n 𝕜) (hM : ∀ z v, (Mz z v).PosSemidef)
    (hM1 : ∀ z v, (1 - Mz z v).PosSemidef) :
    (∑ z, ∑ v, RCLike.re (trace (Mz z v * Bm h A z v))) ^ 2
      ≤ (Fintype.card Z : ℝ) ^ 2 * Fintype.card V * (Fintype.card n / 4)
          * ∑ y, (RCLike.re (trace (A y))) ^ 2 := by
  set x : Z × V → ℝ := fun p => RCLike.re (trace ((Mz p.1 p.2 - (1 / 2 : 𝕜) • 1) * Bm h A p.1 p.2))
    with hx_def
  have e : ∑ z, ∑ v, RCLike.re (trace (Mz z v * Bm h A z v)) = ∑ p : Z × V, x p := by
    rw [← univ_product_univ, sum_product]
    exact sum_congr rfl (fun z _ => sum_centre h A Mz z)
  have hB : ∀ z v, (Bm h A z v).IsHermitian := fun z v => Bm_hermitian h A (fun y => (hA y).1) z v
  have hx : ∀ p : Z × V,
      x p ^ 2 ≤ Fintype.card n / 4 * RCLike.re (trace (Bm h A p.1 p.2 * Bm h A p.1 p.2)) :=
    fun p => term_sq_le _ _ (hM p.1 p.2) (hM1 p.1 p.2) (hB p.1 p.2)
  have hsumB : ∑ p : Z × V, RCLike.re (trace (Bm h A p.1 p.2 * Bm h A p.1 p.2))
      ≤ Fintype.card Z * ∑ y, (RCLike.re (trace (A y))) ^ 2 := by
    rw [← univ_product_univ, sum_product]
    refine (qlhl h A hU hA).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine sum_le_sum (fun y _ => ?_)
    rw [re_trace_sq_eq_frob (hA y).1]
    exact frob_le_trace_sq (hA y)
  rw [e]
  calc (∑ p : Z × V, x p) ^ 2 ≤ ((univ : Finset (Z × V)).card : ℝ) * ∑ p : Z × V, x p ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ ((univ : Finset (Z × V)).card : ℝ) * ∑ p : Z × V,
          Fintype.card n / 4 * RCLike.re (trace (Bm h A p.1 p.2 * Bm h A p.1 p.2)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun p _ => hx p)) (by positivity)
    _ = (Fintype.card Z * Fintype.card V : ℝ) * (Fintype.card n / 4)
          * ∑ p : Z × V, RCLike.re (trace (Bm h A p.1 p.2 * Bm h A p.1 p.2)) := by
        rw [← mul_sum, card_univ, Fintype.card_prod]; push_cast; ring
    _ ≤ (Fintype.card Z * Fintype.card V : ℝ) * (Fintype.card n / 4)
          * (Fintype.card Z * ∑ y, (RCLike.re (trace (A y))) ^ 2) :=
        mul_le_mul_of_nonneg_left hsumB (by positivity)
    _ = _ := by ring

end Key

/-! ## The one-use game -/

section Game

open PSIC.KeyExpansion (xorVec)

theorem xorVec_invol' {ℓ : ℕ} (a b : Fin ℓ → Bool) : xorVec a (xorVec a b) = b := by
  funext j; simp [xorVec]

theorem sum_xor_shift_real {ℓ : ℕ} (msg : Fin ℓ → Bool) (φ : (Fin ℓ → Bool) → ℝ) :
    ∑ u : Fin ℓ → Bool, φ (xorVec msg u) = ∑ u : Fin ℓ → Bool, φ u :=
  Fintype.sum_equiv ⟨xorVec msg, xorVec msg, xorVec_invol' msg, xorVec_invol' msg⟩ _ _
    (fun _ => rfl)

theorem sum_coef_mul_fn {Y Z V : Type*} [Fintype V] [DecidableEq V] (h : Z → Y → V)
    (z : Z) (y : Y) (g : V → ℝ) :
    ∑ v, coef h z v y * g v = g (h z y) - (1 / Fintype.card V) * ∑ v, g v := by
  simp only [coef, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ,
    if_true, ← mul_sum]

variable {K Z Ω Y : Type*} [Fintype K] [Fintype Z] [Fintype Ω] [Fintype Y] [DecidableEq Y]
  {ℓ : ℕ} (s : K → Ω → Y) (h : Z → Y → (Fin ℓ → Bool))
  (σ : Ω → Matrix n n 𝕜) (M : K → Z → (Fin ℓ → Bool) → Matrix n n 𝕜)

/-- **The game.** A uniform broadcast `R` is encoded into the quantum state
`σ_R`. The key `k`, seed `z` and ciphertext `c = m ⊕ h_z(s_k R)` are then
revealed, and the adversary measures `{M_{k,z,c}, 1 − M_{k,z,c}}`. This is
the probability of the first outcome. -/
noncomputable def accept (m : Fin ℓ → Bool) : ℝ :=
  (∑ k, ∑ z, ∑ R, RCLike.re (trace (M k z (xorVec m (h z (s k R))) * σ R)))
    / (Fintype.card K * Fintype.card Z * Fintype.card Ω)

/-- Per-key sample operator `A_y = |Ω|⁻¹ Σ_{s_k R = y} σ_R`. -/
noncomputable def Aop (k : K) (y : Y) : Matrix n n 𝕜 :=
  ∑ R ∈ univ.filter (fun R => s k R = y), ((1 / Fintype.card Ω : ℝ) : 𝕜) • σ R

/-- The per-key distinguishing term `Σ_z Σ_v re tr(M_{k,z,m⊕v} B_zv)`. -/
noncomputable def adv (k : K) (m : Fin ℓ → Bool) : ℝ :=
  ∑ z, ∑ v, RCLike.re (trace (M k z (xorVec m v) * Bm h (Aop s σ k) z v))

/-- The ideal (uniform pad) part of the acceptance count; it does not depend on `m`. -/
noncomputable def idealK (k : K) : ℝ :=
  (1 / Fintype.card (Fin ℓ → Bool)) * ∑ z, ∑ R, ∑ c, RCLike.re (trace (M k z c * σ R))

theorem Bm_Aop (k : K) (z : Z) (v : Fin ℓ → Bool) :
    Bm h (Aop s σ k) z v
      = ∑ R, ((coef h z v (s k R) * (1 / Fintype.card Ω) : ℝ) : 𝕜) • σ R := by
  unfold Bm Aop
  simp_rw [smul_sum, smul_smul, ← RCLike.ofReal_mul]
  rw [← sum_fiberwise univ (s k)]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun R hR => ?_))
  rw [(mem_filter.mp hR).2]

theorem re_trace_mul_Bm (k : K) (z : Z) (v : Fin ℓ → Bool) (X : Matrix n n 𝕜) :
    RCLike.re (trace (X * Bm h (Aop s σ k) z v))
      = ∑ R, coef h z v (s k R) * (1 / Fintype.card Ω) * RCLike.re (trace (X * σ R)) := by
  rw [Bm_Aop, mul_sum, trace_sum, map_sum]
  refine sum_congr rfl (fun R _ => ?_)
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]

/-- The acceptance count splits into `|Ω| · adv + ideal`. -/
theorem key_identity [Nonempty Ω] (k : K) (m : Fin ℓ → Bool) :
    ∑ z, ∑ R, RCLike.re (trace (M k z (xorVec m (h z (s k R))) * σ R))
      = Fintype.card Ω * adv s h σ M k m + idealK σ M k := by
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  unfold adv idealK
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun z _ => ?_)
  simp_rw [re_trace_mul_Bm]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun R _ => ?_)
  have hc := sum_coef_mul_fn h z (s k R) (fun v => RCLike.re (trace (M k z (xorVec m v) * σ R)))
  have hx : ∑ v, RCLike.re (trace (M k z (xorVec m v) * σ R))
      = ∑ c, RCLike.re (trace (M k z c * σ R)) :=
    sum_xor_shift_real m (fun c => RCLike.re (trace (M k z c * σ R)))
  have e : ∑ v, coef h z v (s k R) * (1 / Fintype.card Ω)
        * RCLike.re (trace (M k z (xorVec m v) * σ R))
      = (1 / Fintype.card Ω) * ∑ v, coef h z v (s k R)
        * RCLike.re (trace (M k z (xorVec m v) * σ R)) := by
    rw [mul_sum]; exact sum_congr rfl (fun v _ => by ring)
  rw [e, hc, hx]
  field_simp
  ring

theorem Aop_psd (hσ : ∀ R, (σ R).PosSemidef) (k : K) (y : Y) : (Aop s σ k y).PosSemidef :=
  psd_sum _ _ (fun R _ => psd_smul (hσ R) (by positivity))

theorem re_trace_Aop (hσ1 : ∀ R, trace (σ R) = 1) (k : K) (y : Y) :
    RCLike.re (trace (Aop s σ k y))
      = ((univ.filter (fun R => s k R = y)).card : ℝ) / Fintype.card Ω := by
  unfold Aop
  rw [trace_sum, map_sum]
  simp_rw [trace_smul, hσ1, smul_eq_mul, mul_one, RCLike.ofReal_re]
  rw [sum_const, nsmul_eq_mul]
  ring

theorem sum_re_trace_Aop_sq_le [Nonempty Ω] (hσ1 : ∀ R, trace (σ R) = 1) (F : ℕ)
    (hF : ∀ k y, (univ.filter (fun R => s k R = y)).card ≤ F) (k : K) :
    ∑ y, (RCLike.re (trace (Aop s σ k y))) ^ 2 ≤ F / Fintype.card Ω := by
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp_rw [re_trace_Aop s σ hσ1]
  have htot : ∑ y, ((univ.filter (fun R => s k R = y)).card : ℝ) = Fintype.card Ω := by
    have := card_eq_sum_card_fiberwise (f := s k) (s := (univ : Finset Ω)) (t := univ)
      (fun _ _ => mem_univ _)
    rw [card_univ] at this
    exact_mod_cast this.symm
  calc ∑ y, (((univ.filter (fun R => s k R = y)).card : ℝ) / Fintype.card Ω) ^ 2
      ≤ ∑ y, (F / Fintype.card Ω) * (((univ.filter (fun R => s k R = y)).card : ℝ)
          / Fintype.card Ω) := by
        refine sum_le_sum (fun y _ => ?_)
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hF k y) hΩ.le
    _ = F / Fintype.card Ω := by
        rw [← mul_sum, ← sum_div, htot, div_self hΩ.ne', mul_one]

/-- **One-use quantum-storage bound (PR #5).** If `h` is two-universal into
`L = 2^ℓ` outputs and every sample value has at most `F` preimages among the
broadcasts, then for every encoding into `d`-dimensional quantum states and
every key-, seed- and ciphertext-dependent two-outcome measurement,

    (P(m₀) − P(m₁))² ≤ 2^ℓ · d · F / |Ω|. -/
theorem quantum_pair_sq_le [Nonempty K] [Nonempty Z] [Nonempty Ω]
    (hU : PSIC.LeftoverHash.Universal h)
    (hσ : ∀ R, (σ R).PosSemidef) (hσ1 : ∀ R, trace (σ R) = 1)
    (hM : ∀ k z c, (M k z c).PosSemidef) (hM1 : ∀ k z c, (1 - M k z c).PosSemidef)
    (F : ℕ) (hF : ∀ k y, (univ.filter (fun R => s k R = y)).card ≤ F)
    (m₀ m₁ : Fin ℓ → Bool) :
    (accept s h σ M m₀ - accept s h σ M m₁) ^ 2
      ≤ 2 ^ ℓ * Fintype.card n * F / Fintype.card Ω := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hZ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hL : (Fintype.card (Fin ℓ → Bool) : ℝ) = 2 ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  set C : ℝ := (Fintype.card Z : ℝ) ^ 2 * 2 ^ ℓ * (Fintype.card n / 4) * (F / Fintype.card Ω)
    with hC
  -- per key and message
  have hadv : ∀ k m, adv s h σ M k m ^ 2 ≤ C := by
    intro k m
    have := key_sq_le h (Aop s σ k) hU (Aop_psd s σ hσ k) (fun z v => M k z (xorVec m v))
      (fun z v => hM k z _) (fun z v => hM1 k z _)
    refine this.trans ?_
    rw [hL, hC]
    exact mul_le_mul_of_nonneg_left (sum_re_trace_Aop_sq_le s σ hσ1 F hF k) (by positivity)
  have hpair : ∀ k, (adv s h σ M k m₀ - adv s h σ M k m₁) ^ 2 ≤ 4 * C := by
    intro k
    have h0 := hadv k m₀
    have h1 := hadv k m₁
    nlinarith [sq_nonneg (adv s h σ M k m₀ + adv s h σ M k m₁)]
  have hacc : ∀ m, accept s h σ M m
      = (∑ k, (Fintype.card Ω * adv s h σ M k m + idealK σ M k))
        / (Fintype.card K * Fintype.card Z * Fintype.card Ω) := by
    intro m
    unfold accept
    congr 1
    exact sum_congr rfl (fun k _ => key_identity s h σ M k m)
  have hdiff : accept s h σ M m₀ - accept s h σ M m₁
      = (∑ k, (adv s h σ M k m₀ - adv s h σ M k m₁)) / (Fintype.card K * Fintype.card Z) := by
    rw [hacc, hacc, ← sub_div, ← sum_sub_distrib]
    have e : ∀ k, (Fintype.card Ω * adv s h σ M k m₀ + idealK σ M k)
        - (Fintype.card Ω * adv s h σ M k m₁ + idealK σ M k)
        = Fintype.card Ω * (adv s h σ M k m₀ - adv s h σ M k m₁) := fun k => by ring
    simp_rw [e]
    rw [← mul_sum]
    field_simp
    ring
  have hS : (∑ k, (adv s h σ M k m₀ - adv s h σ M k m₁)) ^ 2
      ≤ (Fintype.card K : ℝ) * (Fintype.card K * (4 * C)) := by
    calc _ ≤ ((univ : Finset K).card : ℝ) * ∑ k, (adv s h σ M k m₀ - adv s h σ M k m₁) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (Fintype.card K : ℝ) * ∑ _k : K, 4 * C := by
          rw [card_univ]
          exact mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => hpair k)) hK.le
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hdiff, div_pow, div_le_iff₀ (by positivity)]
  refine hS.trans (le_of_eq ?_)
  rw [hC]
  field_simp
  ring

end Game

/-! ## Block samplers -/

section Sampler

open PSIC.BoundedStorageStat (Str card_str)
open PSIC.BlockSampler (sample idx idx_inj)
open PSIC.LeftoverHash (toeplitz toeplitz_universal)

/-- Fixing `m` distinct positions of a uniform `N`-bit string leaves at most
`2^{N−m}` strings. -/
theorem card_fiber_restrict {N m : ℕ} (pos : Fin m → Fin N) (hpos : Function.Injective pos)
    (y : Str m) :
    (univ.filter (fun x : Str N => (fun j => x (pos j)) = y)).card ≤ 2 ^ (N - m) := by
  classical
  set Img := (univ : Finset (Fin m)).image pos
  have hImg : Img.card = m := by rw [card_image_of_injective _ hpos]; simp
  set T := (univ : Finset (Fin N)) \ Img
  have hT : T.card = N - m := by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin, hImg]
  have hinjOn : Set.InjOn (fun x : Str N => (fun j : T => x j))
      (univ.filter (fun x : Str N => (fun j => x (pos j)) = y) : Set (Str N)) := by
    intro x hx x' hx' hxx'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
    funext j
    by_cases hj : j ∈ Img
    · obtain ⟨p, -, rfl⟩ := mem_image.mp hj
      have h1 : x (pos p) = y p := congrFun hx p
      have h2 : x' (pos p) = y p := congrFun hx' p
      rw [h1, h2]
    · have := congrFun hxx' ⟨j, by simp [T, hj]⟩
      simpa using this
  calc _ ≤ (univ : Finset (T → Bool)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_coe.mpr (mem_univ _)) hinjOn
    _ = 2 ^ (N - m) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hT]

variable {N r c b : ℕ} (addr : Fin (r * c) → Fin b → Fin N)

/-- Broadcast position of sample bit `j` under key `k`. -/
def samplePos (k : Fin r → Fin c) (j : Fin (r * b)) : Fin N :=
  addr (idx (finProdFinEquiv.symm j).1 (k (finProdFinEquiv.symm j).1)) (finProdFinEquiv.symm j).2

theorem samplePos_inj (hinj : ∀ β t β' t', addr β t = addr β' t' → β = β' ∧ t = t')
    (k : Fin r → Fin c) : Function.Injective (samplePos addr k) := by
  intro j j' hjj
  obtain ⟨h1, h2⟩ := hinj _ _ _ _ hjj
  obtain ⟨h3, -⟩ := idx_inj _ _ _ _ h1
  exact finProdFinEquiv.symm.injective (Prod.ext h3 h2)

/-- Every sample value has at most `2^{N − r b}` preimages, for every key. -/
theorem card_fiber_sample (hinj : ∀ β t β' t', addr β t = addr β' t' → β = β' ∧ t = t')
    (k : Fin r → Fin c) (y : Str (r * b)) :
    (univ.filter (fun x : Str N => sample addr k x = y)).card ≤ 2 ^ (N - r * b) :=
  card_fiber_restrict (samplePos addr k) (samplePos_inj addr hinj k) y

/-- **Block sampler with Toeplitz hashing against `d`-dimensional quantum
memory:** `(P(m₀) − P(m₁))² ≤ 2^ℓ · d / 2^{r b}`. -/
theorem sampler_pair_sq_le [Nonempty (Fin r → Fin c)] {ℓ : ℕ}
    (hinj : ∀ β t β' t', addr β t = addr β' t' → β = β' ∧ t = t') (hN : r * b ≤ N)
    (σ : Str N → Matrix n n 𝕜) (hσ : ∀ R, (σ R).PosSemidef) (hσ1 : ∀ R, trace (σ R) = 1)
    (M : (Fin r → Fin c) → Str (r * b + ℓ - 1) → (Fin ℓ → Bool) → Matrix n n 𝕜)
    (hM : ∀ k z c, (M k z c).PosSemidef) (hM1 : ∀ k z c, (1 - M k z c).PosSemidef)
    (m₀ m₁ : Fin ℓ → Bool) :
    (accept (sample addr) (toeplitz (r * b) ℓ) σ M m₀
        - accept (sample addr) (toeplitz (r * b) ℓ) σ M m₁) ^ 2
      ≤ 2 ^ ℓ * Fintype.card n / 2 ^ (r * b) := by
  have := quantum_pair_sq_le (sample addr) (toeplitz (r * b) ℓ) σ M (toeplitz_universal _ _)
    hσ hσ1 hM hM1 (2 ^ (N - r * b)) (fun k y => card_fiber_sample addr hinj k y) m₀ m₁
  refine this.trans (le_of_eq ?_)
  rw [card_str]
  have e : (2 : ℝ) ^ N = 2 ^ (N - r * b) * 2 ^ (r * b) := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  push_cast
  rw [e]
  field_simp
  ring

/-- From the squared bound to the advantage. -/
theorem abs_le_of_sq_le_pow {x : ℝ} {a : ℕ} (hx : x ^ 2 ≤ 1 / 2 ^ (2 * a)) :
    |x| ≤ 1 / 2 ^ a := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, one_pow, ← pow_mul, mul_comm]
  exact hx

/-- Concrete profiles: `2^ℓ · d / 2^{rb} ≤ 2^{-2a}` whenever `ℓ + q + 2a = rb`
and `d ≤ 2^q`. -/
theorem profile_le {ℓ q a rb : ℕ} (h : ℓ + q + 2 * a = rb) {d : ℕ} (hd : d ≤ 2 ^ q) :
    (2 : ℝ) ^ ℓ * d / 2 ^ rb ≤ 1 / 2 ^ (2 * a) := by
  rw [← h, pow_add, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
  have hd' : (d : ℝ) ≤ 2 ^ q := by exact_mod_cast hd
  have : (2 : ℝ) ^ ℓ * d * 2 ^ (2 * a) ≤ 2 ^ ℓ * 2 ^ q * 2 ^ (2 * a) := by
    gcongr
  linarith

end Sampler

/-! ## The PR #5 profiles -/

section Profiles

open PSIC.BoundedStorageStat (Str)
open PSIC.BlockSampler (sample)
open PSIC.LeftoverHash (toeplitz)

/-- **256-bit profile** (`StratifiedKey`, 200-bit key, 40 × 768-bit sample):
quantum memory of `30,208` qubits, advantage `≤ 2^{-128}`. -/
theorem stratified_quantum (hd : Fintype.card n ≤ 2 ^ 30208)
    (σ : Str 1000000 → Matrix n n 𝕜) (hσ : ∀ R, (σ R).PosSemidef) (hσ1 : ∀ R, trace (σ R) = 1)
    (M : (Fin 40 → Fin 32) → Str (40 * 768 + 256 - 1) → (Fin 256 → Bool) → Matrix n n 𝕜)
    (hM : ∀ k z c, (M k z c).PosSemidef) (hM1 : ∀ k z c, (1 - M k z c).PosSemidef)
    (m₀ m₁ : Fin 256 → Bool) :
    |accept (sample PSIC.StratifiedKey.addr) (toeplitz (40 * 768) 256) σ M m₀
        - accept (sample PSIC.StratifiedKey.addr) (toeplitz (40 * 768) 256) σ M m₁|
      ≤ 1 / 2 ^ 128 := by
  refine abs_le_of_sq_le_pow ((sampler_pair_sq_le PSIC.StratifiedKey.addr
    PSIC.StratifiedKey.addr_inj (by norm_num) σ hσ hσ1 M hM hM1 m₀ m₁).trans ?_)
  exact profile_le (q := 30208) (by norm_num) hd

/-- **512-bit profile** (`StratifiedKey512`, 192-bit key, 48 × 1024-bit
sample): quantum memory of `48,384` qubits, advantage `≤ 2^{-128}`. -/
theorem stratified512_quantum (hd : Fintype.card n ≤ 2 ^ 48384)
    (σ : Str 1000000 → Matrix n n 𝕜) (hσ : ∀ R, (σ R).PosSemidef) (hσ1 : ∀ R, trace (σ R) = 1)
    (M : (Fin 48 → Fin 16) → Str (48 * 1024 + 512 - 1) → (Fin 512 → Bool) → Matrix n n 𝕜)
    (hM : ∀ k z c, (M k z c).PosSemidef) (hM1 : ∀ k z c, (1 - M k z c).PosSemidef)
    (m₀ m₁ : Fin 512 → Bool) :
    |accept (sample PSIC.StratifiedKey512.addr) (toeplitz (48 * 1024) 512) σ M m₀
        - accept (sample PSIC.StratifiedKey512.addr) (toeplitz (48 * 1024) 512) σ M m₁|
      ≤ 1 / 2 ^ 128 := by
  refine abs_le_of_sq_le_pow ((sampler_pair_sq_le PSIC.StratifiedKey512.addr
    PSIC.StratifiedKey512.addr_inj (by norm_num) σ hσ hσ1 M hM hM1 m₀ m₁).trans ?_)
  exact profile_le (q := 48384) (by norm_num) hd

/-- The 133-byte variant of the 512-bit profile: 48 rows of 16 blocks of
`1064` bits (row-major, as in `StratifiedKey512`). -/
def addr133 : Fin (48 * 16) → Fin 1064 → Fin 1000000 :=
  fun β t => ⟨β.val * 1064 + t.val, by have := β.isLt; have := t.isLt; omega⟩

theorem addr133_inj (β : Fin (48 * 16)) (t : Fin 1064) (β' : Fin (48 * 16)) (t' : Fin 1064)
    (h : addr133 β t = addr133 β' t') : β = β' ∧ t = t' := by
  have hv := congrArg Fin.val h
  simp only [addr133] at hv
  have := t.isLt; have := t'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- **133-byte blocks at 50,000 qubits** (192-bit key, 512-bit pad,
51,072-bit sample): advantage `≤ 2^{-280}`. -/
theorem blocks133_quantum (hd : Fintype.card n ≤ 2 ^ 50000)
    (σ : Str 1000000 → Matrix n n 𝕜) (hσ : ∀ R, (σ R).PosSemidef) (hσ1 : ∀ R, trace (σ R) = 1)
    (M : (Fin 48 → Fin 16) → Str (48 * 1064 + 512 - 1) → (Fin 512 → Bool) → Matrix n n 𝕜)
    (hM : ∀ k z c, (M k z c).PosSemidef) (hM1 : ∀ k z c, (1 - M k z c).PosSemidef)
    (m₀ m₁ : Fin 512 → Bool) :
    |accept (sample addr133) (toeplitz (48 * 1064) 512) σ M m₀
        - accept (sample addr133) (toeplitz (48 * 1064) 512) σ M m₁|
      ≤ 1 / 2 ^ 280 := by
  refine abs_le_of_sq_le_pow ((sampler_pair_sq_le addr133 addr133_inj (by norm_num)
    σ hσ hσ1 M hM hM1 m₀ m₁).trans ?_)
  exact profile_le (q := 50000) (by norm_num) hd

end Profiles

end PSIC.QuantumStorage
