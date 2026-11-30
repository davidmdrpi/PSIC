import PSIC.Bonami

/-!
# Bounded storage via the level-`k` inequality (Bonami step)

`PSIC.BoundedStorageStat` bounds the advantage using **all** of the
Fourier mass of each storage fibre (Parseval). The key is a `k`-subset,
though, so only the **level-`k`** coefficients matter. The level-`k`
inequality says that a small set has little weight at low levels. This
file proves the version that follows from Bonami's lemma (4-norm
hypercontractivity):

* `level4` (**level-`k` inequality, `q = 4` form**): for a set `A ⊆ {0,1}^N`
  of density `α`,

      W^k[1_A]² ≤ 9^k · α³,    i.e.   W^k[1_A] ≤ 3^k α^{3/2}.

  This beats the Parseval bound `W^k ≤ α` as soon as `α < 9^{-k}`.

* `advantage_pow_four_le` (**BSM bound, Bonami step**): for every storage
  function `f`, every distinguisher, and `k ≤ N`,

      advantage⁴ ≤ 9^k · card σ / C(N,k)².

  With `s` bits of storage: `advantage ≤ 3^{k/2} · 2^{s/4} / √C(N,k)`.
  Compare `advantage ≤ 2^{s/2} / √C(N,k)` from Parseval. The required key
  entropy `log₂ C(N,k)` drops from about `s` to about `s/2 + k log₂ 3`.

## What this does and does not reach

The true short-key regime (storage `s = γN`, advantage `2^{-Ω(k)}`) needs
the inequality for **all even moments** `q = 2m`, with `m` growing like
`s/k`:

    ‖f‖_{2m} ≤ (2m-1)^{k/2} ‖f‖₂   for deg f ≤ k.

The same argument then gives `advantage ≤ (2m-1)^{k/2} 2^{s/2m} / √C(N,k)`.
Optimizing `m` gives about `(2 ln 2 · γ)^{k/2}` up to `e^{O(k)}` factors.
This file proves the `m = 2` case end to end. General `m` is the next step;
see the roadmap in the README.

## Proof outline

1. The advantage is at most `Σ_σ Y_σ / (2^N C(N,k))` with
   `Y_σ = Σ_{|K|=k} |f̂_σ(K)|` (unnormalized coefficients of the fibre
   indicator).
2. Cauchy–Schwarz: `Y_σ² ≤ C(N,k) · W_σ`, where `W_σ` is the level-`k` mass.
3. Level-`k` inequality: `W_σ² ≤ 9^k 2^N |A_σ|³`. It comes from
   `W = ⟨1_A, f^{=k}⟩`, Hölder (two Cauchy–Schwarz steps, since `1_A` is
   0/1) and Bonami for `f^{=k}`, which has degree `k`.
4. Weighted Hölder over fibres: `(Σ Y)⁴ ≤ (Σ |A_σ|)³ · Σ Y⁴/|A_σ|³`, with
   `Σ |A_σ| = 2^N`.
-/

namespace PSIC.BoundedStorageLevelK

open Finset
open PSIC.BoundedStorageStat
open PSIC.Bonami (DegLe degLe_sum degLe_smul degLe_chi bonami)

variable {N : ℕ}

/-! ## Fourier coefficients and the level-`k` part -/

/-- Unnormalized Fourier coefficient `Σ_R g(R) χ_K(R)` (`= 2^N ĝ(K)`). -/
def fourier (g : Str N → ℚ) (K : Finset (Fin N)) : ℚ := ∑ R, g R * chi K R

/-- The level-`k` part of `g`, scaled by `2^N`. -/
def levelPart (g : Str N → ℚ) (k : ℕ) : Str N → ℚ :=
  fun R => ∑ K ∈ keys N k, fourier g K * chi K R

/-- Level-`k` Fourier mass, unnormalized (`= 4^N W^k[g]`). -/
def levelMass (g : Str N → ℚ) (k : ℕ) : ℚ := ∑ K ∈ keys N k, fourier g K ^ 2

theorem chi_eq_prod (S : Finset (Fin N)) (R : Str N) :
    chi S R = ∏ i, (if i ∈ S then sgn (R i) else 1) := by
  unfold chi
  rw [← prod_filter]
  congr 1
  ext i
  simp

/-- Orthogonality of characters, summing over points. -/
theorem sum_chi_mul_chi_pts (K K' : Finset (Fin N)) :
    ∑ R : Str N, chi K R * chi K' R = if K = K' then (2 : ℚ) ^ N else 0 := by
  have h1 : ∀ R : Str N, chi K R * chi K' R
      = ∏ i, ((if i ∈ K then sgn (R i) else 1) * (if i ∈ K' then sgn (R i) else 1)) := by
    intro R
    rw [chi_eq_prod, chi_eq_prod, ← prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin N => (univ : Finset Bool))
    (fun i b => (if i ∈ K then sgn b else 1) * (if i ∈ K' then sgn b else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin N, ∑ b ∈ (univ : Finset Bool),
      (if i ∈ K then sgn b else 1) * (if i ∈ K' then sgn b else 1)
        = if (i ∈ K ↔ i ∈ K') then 2 else 0 := by
    intro i
    by_cases hK : i ∈ K <;> by_cases hK' : i ∈ K' <;> simp [hK, hK', sgn] <;> norm_num
  simp_rw [h3]
  split_ifs with hKK
  · subst hKK
    simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ K ↔ i ∈ K') := by
      by_contra hc
      push_neg at hc
      exact hKK (Finset.ext (fun i => by simpa using hc i))
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem inner_levelPart (g : Str N → ℚ) (k : ℕ) :
    ∑ R, g R * levelPart g k R = levelMass g k := by
  unfold levelPart levelMass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun K _ => ?_)
  unfold fourier
  rw [sq, sum_mul]
  refine sum_congr rfl (fun R _ => ?_)
  ring

theorem sum_sq_levelPart (g : Str N → ℚ) (k : ℕ) :
    ∑ R, levelPart g k R ^ 2 = (2 : ℚ) ^ N * levelMass g k := by
  unfold levelPart levelMass
  have h : ∀ R : Str N, (∑ K ∈ keys N k, fourier g K * chi K R) ^ 2
      = ∑ K ∈ keys N k, ∑ K' ∈ keys N k,
          fourier g K * fourier g K' * (chi K R * chi K' R) := by
    intro R
    rw [sq, sum_mul_sum]
    refine sum_congr rfl (fun K _ => sum_congr rfl (fun K' _ => ?_))
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun K hK => ?_)
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_mul_chi_pts, mul_ite, mul_zero, sum_ite_eq, if_pos hK]
  ring

theorem degLe_levelPart (g : Str N → ℚ) (k : ℕ) : DegLe N (levelPart g k) k := by
  unfold levelPart
  refine degLe_sum _ (fun K R => fourier g K * chi K R) (fun K hK => ?_)
  have hcard : K.card = k := (mem_powersetCard.mp hK).2
  exact degLe_smul (fourier g K) (degLe_chi K k hcard.le)

/-! ## The level-`k` inequality (`q = 4`) -/

/-- **Level-`k` inequality from Bonami.** For a 0/1-valued `g` with
`A = Σ g` points, `levelMass² ≤ 9^k · 2^N · A³`. In normalized form this is
`W^k[g]² ≤ 9^k α³`. -/
theorem level4 (g : Str N → ℚ) (hg : ∀ R, g R = 0 ∨ g R = 1) (k : ℕ) :
    levelMass g k ^ 2 ≤ 9 ^ k * (2 : ℚ) ^ N * (∑ R, g R) ^ 3 := by
  set W := levelMass g k with hWdef
  set F := levelPart g k with hFdef
  set A := ∑ R, g R with hAdef
  have hgg : ∀ R, g R ^ 2 = g R := by
    intro R; rcases hg R with h | h <;> simp [h]
  have hg0 : ∀ R, 0 ≤ g R := by intro R; rcases hg R with h | h <;> simp [h]
  have hg1 : ∀ R, g R ≤ 1 := by intro R; rcases hg R with h | h <;> simp [h]
  have hA0 : 0 ≤ A := sum_nonneg (fun R _ => hg0 R)
  have hW : W = ∑ R, g R * F R := (inner_levelPart g k).symm
  -- two Cauchy–Schwarz steps (Hölder with exponents 4/3 and 4)
  have hCS1 : (∑ R, g R * F R) ^ 2 ≤ A * ∑ R, g R * F R ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq univ g (fun R => g R * F R)
    have e1 : ∑ R, g R * (g R * F R) = ∑ R, g R * F R := by
      refine sum_congr rfl (fun R _ => ?_); rw [← mul_assoc, ← sq, hgg]
    have e2 : ∑ R, (g R * F R) ^ 2 = ∑ R, g R * F R ^ 2 := by
      refine sum_congr rfl (fun R _ => ?_); rw [mul_pow, hgg]
    have e3 : ∑ R, g R ^ 2 = A := by rw [hAdef]; exact sum_congr rfl (fun R _ => hgg R)
    rw [e1, e2, e3] at this; exact this
  have hCS2 : (∑ R, g R * F R ^ 2) ^ 2 ≤ A * ∑ R, g R * F R ^ 4 := by
    have := sum_mul_sq_le_sq_mul_sq univ g (fun R => g R * F R ^ 2)
    have e1 : ∑ R, g R * (g R * F R ^ 2) = ∑ R, g R * F R ^ 2 := by
      refine sum_congr rfl (fun R _ => ?_); rw [← mul_assoc, ← sq, hgg]
    have e2 : ∑ R, (g R * F R ^ 2) ^ 2 = ∑ R, g R * F R ^ 4 := by
      refine sum_congr rfl (fun R _ => ?_); rw [mul_pow, hgg, ← pow_mul]
    have e3 : ∑ R, g R ^ 2 = A := by rw [hAdef]; exact sum_congr rfl (fun R _ => hgg R)
    rw [e1, e2, e3] at this; exact this
  have hdrop : ∑ R, g R * F R ^ 4 ≤ ∑ R, F R ^ 4 := by
    refine sum_le_sum (fun R _ => ?_)
    have : 0 ≤ F R ^ 4 := by positivity
    nlinarith [hg0 R, hg1 R]
  have hB := bonami N k F (degLe_levelPart g k)
  rw [sum_sq_levelPart] at hB
  -- W⁴ ≤ A³ Σ F⁴
  have hS2 : 0 ≤ ∑ R, g R * F R ^ 2 := sum_nonneg (fun R _ => mul_nonneg (hg0 R) (sq_nonneg _))
  have hW4 : W ^ 4 ≤ A ^ 3 * ∑ R, F R ^ 4 := by
    calc W ^ 4 = ((∑ R, g R * F R) ^ 2) ^ 2 := by rw [hW]; ring
      _ ≤ (A * ∑ R, g R * F R ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hCS1 2
      _ = A ^ 2 * (∑ R, g R * F R ^ 2) ^ 2 := by ring
      _ ≤ A ^ 2 * (A * ∑ R, g R * F R ^ 4) :=
          mul_le_mul_of_nonneg_left hCS2 (by positivity)
      _ = A ^ 3 * ∑ R, g R * F R ^ 4 := by ring
      _ ≤ A ^ 3 * ∑ R, F R ^ 4 := mul_le_mul_of_nonneg_left hdrop (by positivity)
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  -- 2^N W⁴ ≤ 9^k 4^N A³ W²
  have hkey : (2 : ℚ) ^ N * W ^ 4 ≤ 9 ^ k * ((2 : ℚ) ^ N) ^ 2 * A ^ 3 * W ^ 2 := by
    calc (2 : ℚ) ^ N * W ^ 4 ≤ (2 : ℚ) ^ N * (A ^ 3 * ∑ R, F R ^ 4) :=
          mul_le_mul_of_nonneg_left hW4 hpow.le
      _ = A ^ 3 * ((2 : ℚ) ^ N * ∑ R, F R ^ 4) := by ring
      _ ≤ A ^ 3 * (9 ^ k * ((2 : ℚ) ^ N * W) ^ 2) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 9 ^ k * ((2 : ℚ) ^ N) ^ 2 * A ^ 3 * W ^ 2 := by ring
  rcases eq_or_lt_of_le (sq_nonneg W) with h0 | hpos
  · rw [← h0]; positivity
  · have : (2 : ℚ) ^ N * W ^ 2 ≤ 9 ^ k * ((2 : ℚ) ^ N) ^ 2 * A ^ 3 := by
      have e : (2 : ℚ) ^ N * W ^ 4 = ((2 : ℚ) ^ N * W ^ 2) * W ^ 2 := by ring
      rw [e] at hkey
      exact le_of_mul_le_mul_right hkey hpos
    have e2 : 9 ^ k * ((2 : ℚ) ^ N) ^ 2 * A ^ 3 = (2 : ℚ) ^ N * (9 ^ k * (2 : ℚ) ^ N * A ^ 3) := by
      ring
    rw [e2] at this
    exact le_of_mul_le_mul_left this hpow

/-! ## Weighted Hölder over fibres -/

theorem holder4 {ι : Type*} (P : Finset ι) (y a : ι → ℚ) (hy : ∀ i ∈ P, 0 ≤ y i)
    (ha : ∀ i ∈ P, 0 < a i) :
    (∑ i ∈ P, y i) ^ 4 ≤ (∑ i ∈ P, a i) ^ 3 * ∑ i ∈ P, y i ^ 4 / a i ^ 3 := by
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP; simp
  have hSa : 0 < ∑ i ∈ P, a i := sum_pos ha hP
  set U := ∑ i ∈ P, y i ^ 2 / a i with hU
  set V := ∑ i ∈ P, y i ^ 4 / a i ^ 3 with hV
  have hU0 : 0 ≤ U := sum_nonneg (fun i hi => div_nonneg (sq_nonneg _) (ha i hi).le)
  have T1 := sq_sum_div_le_sum_sq_div P y ha
  have T2 := sq_sum_div_le_sum_sq_div P (fun i => y i ^ 2 / a i) ha
  have e : ∑ i ∈ P, (y i ^ 2 / a i) ^ 2 / a i = V := by
    refine sum_congr rfl (fun i hi => ?_)
    have := (ha i hi).ne'
    field_simp
    ring
  rw [e] at T2
  rw [div_le_iff₀ hSa] at T1 T2
  calc (∑ i ∈ P, y i) ^ 4 = ((∑ i ∈ P, y i) ^ 2) ^ 2 := by ring
    _ ≤ (U * ∑ i ∈ P, a i) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) T1 2
    _ = (∑ i ∈ P, a i) ^ 2 * U ^ 2 := by ring
    _ ≤ (∑ i ∈ P, a i) ^ 2 * (V * ∑ i ∈ P, a i) :=
        mul_le_mul_of_nonneg_left T2 (by positivity)
    _ = (∑ i ∈ P, a i) ^ 3 * V := by ring

/-! ## The BSM bound -/

/-- Indicator of the fibre `f⁻¹(s)`. -/
def fibre {σ : Type*} [DecidableEq σ] (f : Str N → σ) (s : σ) : Str N → ℚ :=
  fun R => if f R = s then 1 else 0

theorem coeff_eq_fourier {σ : Type*} [DecidableEq σ] (f : Str N → σ) (K : Finset (Fin N))
    (s : σ) : coeff f K s = fourier (fibre f s) K := by
  unfold coeff fourier fibre
  refine sum_congr rfl (fun R _ => ?_)
  split_ifs <;> simp

/-- **BSM bound, Bonami step.** For every storage function `f`, every
distinguisher `D` and every `k ≤ N`:

    advantage⁴ ≤ 9^k · card σ / C(N,k)².
-/
theorem advantage_pow_four_le {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) (hk : k ≤ N) :
    advantage f D k ^ 4 ≤ 9 ^ k * (Fintype.card σ : ℚ) / (N.choose k : ℚ) ^ 2 := by
  have hM : (0 : ℚ) < (N.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hk
  set M : ℚ := (N.choose k : ℚ) with hMdef
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  set T := ∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s with hT
  set Y : σ → ℚ := fun s => ∑ K ∈ keys N k, |coeff f K s| with hYdef
  set A : σ → ℚ := fun s => ∑ R, fibre f s R with hAdef
  have hY0 : ∀ s, 0 ≤ Y s := fun s => sum_nonneg (fun _ _ => abs_nonneg _)
  have hA0 : ∀ s, 0 ≤ A s := fun s => sum_nonneg (fun R _ => by unfold fibre; split_ifs <;> norm_num)
  -- step 1: |T| ≤ Σ_s Y_s
  have hTY : |T| ≤ ∑ s, Y s := by
    calc |T| ≤ ∑ K ∈ keys N k, ∑ s : σ, |coeff f K s| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun K _ => ?_))
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun s _ => ?_))
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_delta_le D s K)
      _ = ∑ s, Y s := by rw [sum_comm]
  -- steps 2 and 3: Y_s⁴ ≤ M² 9^k 2^N A_s³
  have hY4 : ∀ s, Y s ^ 4 ≤ M ^ 2 * (9 ^ k * (2 : ℚ) ^ N * A s ^ 3) := by
    intro s
    have hcs := sq_sum_le_card_mul_sum_sq (s := keys N k) (f := fun K => |coeff f K s|)
    rw [card_keys] at hcs
    simp_rw [sq_abs, coeff_eq_fourier] at hcs
    have hY2 : Y s ^ 2 ≤ M * levelMass (fibre f s) k := by
      simp only [hYdef, coeff_eq_fourier]; exact hcs
    have hL := level4 (fibre f s) (fun R => by unfold fibre; split_ifs <;> simp) k
    have hLM0 : 0 ≤ levelMass (fibre f s) k := sum_nonneg (fun _ _ => sq_nonneg _)
    calc Y s ^ 4 = (Y s ^ 2) ^ 2 := by ring
      _ ≤ (M * levelMass (fibre f s) k) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hY2 2
      _ = M ^ 2 * levelMass (fibre f s) k ^ 2 := by ring
      _ ≤ M ^ 2 * (9 ^ k * (2 : ℚ) ^ N * A s ^ 3) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
  -- empty fibres contribute nothing
  set P := univ.filter (fun s : σ => 0 < A s) with hP
  have hYzero : ∀ s, ¬ 0 < A s → Y s = 0 := by
    intro s hs
    have hAs : A s = 0 := le_antisymm (not_lt.mp hs) (hA0 s)
    have := hY4 s
    rw [hAs] at this
    simp at this
    have h4 : Y s ^ 4 = 0 := le_antisymm (by simpa using this) (by positivity)
    exact pow_eq_zero_iff (by norm_num) |>.mp h4
  have hsumY : ∑ s, Y s = ∑ s ∈ P, Y s := by
    rw [hP, sum_filter]
    refine sum_congr rfl (fun s _ => ?_)
    split_ifs with h
    · rfl
    · exact hYzero s h
  have hsumA : ∑ s ∈ P, A s = (2 : ℚ) ^ N := by
    have h1 : ∑ s ∈ P, A s = ∑ s, A s := by
      rw [hP, sum_filter]
      refine sum_congr rfl (fun s _ => ?_)
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.mp h) (hA0 s)).symm
    rw [h1, hAdef]
    simp only [fibre]
    rw [sum_comm]
    simp [card_str]
  -- step 4: weighted Hölder
  have hH := holder4 P Y A (fun s _ => hY0 s) (fun s hs => (mem_filter.mp hs).2)
  rw [hsumA] at hH
  have hterm : ∑ s ∈ P, Y s ^ 4 / A s ^ 3 ≤ (Fintype.card σ : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N) := by
    calc ∑ s ∈ P, Y s ^ 4 / A s ^ 3 ≤ ∑ s ∈ P, (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N) := by
          refine sum_le_sum (fun s hs => ?_)
          have hAs := (mem_filter.mp hs).2
          rw [div_le_iff₀ (by positivity)]
          have := hY4 s
          linarith
      _ = (P.card : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card σ : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_le_univ P
  have hT4 : T ^ 4 ≤ ((2 : ℚ) ^ N) ^ 3 * ((Fintype.card σ : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N)) := by
    calc T ^ 4 = |T| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ (∑ s, Y s) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hTY 4
      _ = (∑ s ∈ P, Y s) ^ 4 := by rw [hsumY]
      _ ≤ ((2 : ℚ) ^ N) ^ 3 * ∑ s ∈ P, Y s ^ 4 / A s ^ 3 := hH
      _ ≤ ((2 : ℚ) ^ N) ^ 3 * ((Fintype.card σ : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
  rw [advantage_eq, ← hT, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc T ^ 4 * M ^ 2
      ≤ ((2 : ℚ) ^ N) ^ 3 * ((Fintype.card σ : ℚ) * (M ^ 2 * 9 ^ k * (2 : ℚ) ^ N)) * M ^ 2 :=
        mul_le_mul_of_nonneg_right hT4 (by positivity)
    _ = 9 ^ k * (Fintype.card σ : ℚ) * ((2 : ℚ) ^ N * M) ^ 4 := by ring

/-- Exponent form: with at most `2^s` storage states and
`9^k · 2^{s + 4t} ≤ C(N,k)²`, `advantage⁴ ≤ 16^{-t}`, so `advantage ≤ 2^{-t}`. -/
theorem advantage_pow_four_le_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k s t : ℕ) (hk : k ≤ N)
    (hσ : Fintype.card σ ≤ 2 ^ s) (hC : 9 ^ k * 2 ^ (s + 4 * t) ≤ (N.choose k) ^ 2) :
    advantage f D k ^ 4 ≤ 1 / 16 ^ t := by
  have hM : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  refine (advantage_pow_four_le f D k hk).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ s := by exact_mod_cast hσ
  have hC' : (9 : ℚ) ^ k * 2 ^ (s + 4 * t) ≤ (N.choose k : ℚ) ^ 2 := by exact_mod_cast hC
  calc 9 ^ k * (Fintype.card σ : ℚ) * 16 ^ t ≤ 9 ^ k * 2 ^ s * 16 ^ t := by
        gcongr
    _ = 9 ^ k * 2 ^ (s + 4 * t) := by rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ (N.choose k : ℚ) ^ 2 := hC'

end PSIC.BoundedStorageLevelK
