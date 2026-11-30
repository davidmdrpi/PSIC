import PSIC.BoundedStorageLevelK
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

/-!
# Short-key BSM regime: reduction to hypercontractivity

This file reduces the short-key bounded-storage theorem to **one**
analytic input: the even-moment hypercontractive inequality on `{0,1}^N`.

    HC(m):   E[f^{2m}] ≤ (2m-1)^{mk} · E[f²]^m     for every f of degree ≤ k.

`HC(m)` is a known theorem (Bonami 1970; Beckner; see O'Donnell, *Analysis
of Boolean Functions*, Thm. 9.21). Here it appears as an explicit hypothesis
`Hypercontractive m`, never as an axiom. It is **discharged for every
`m ≥ 1`** by `PSIC.Hypercontractivity.hypercontractive`. `hypercontractive_two`
gives the `m = 2` case directly from Bonami's lemma.

## Results

* `levelMass_pow_le` (level-`k` inequality from `HC(m)`): for `A ⊆ {0,1}^N`
  of density `α`, `W^k[1_A]^m ≤ (2m-1)^{mk} α^{2m-1}`.
* `advantage_pow_le` (**BSM bound from `HC(m)`**): for every storage
  function, every distinguisher and `k ≤ N`,

      advantage^{2m} ≤ (2m-1)^{mk} · card σ / C(N,k)^m.

## Why this is the short-key regime

With `s` stored bits, `advantage ≤ (2m-1)^{k/2} · 2^{s/(2m)} / √C(N,k)`.
The exact condition for `advantage ≤ 2^{-t}` is
`(2m-1)^{mk} 2^{s + 2mt} ≤ C(N,k)^m` for some integer `m ≥ 1`
(`Hypercontractivity.advantage_le_of_params`). For large `N`, relaxing
`2m - 1` to `2m` and using `C(N,k) ≥ (N/k)^k`, the optimum is at
`m ≈ s ln 2 / k`. That gives `advantage ≈ (2e ln 2 · s/N)^{k/2}`, which is
`2^{-Ω(k)}` at storage fraction `s/N` below a constant. The condition is
not independent of `N`: one stored bit always achieves `1/C(N,k)`.

`HC(m)` is proved for every `m ≥ 1` in `PSIC.Hypercontractivity`. `HC(0)` is
false in this normalization, so the consuming theorems require `1 ≤ m`.

The full-subset counterexample (`full_key_breaks`, `k = N`) is consistent:
there `C(N,N) = 1` and the bound is vacuous.
-/

namespace PSIC.BoundedStorageHC

open Finset
open PSIC.BoundedStorageStat
open PSIC.Bonami (DegLe bonami)
open PSIC.BoundedStorageLevelK

/-- The even-moment hypercontractive inequality `HC(m)`, in sum form:
`2^{N(m-1)} Σ f^{2m} ≤ (2m-1)^{mk} (Σ f²)^m` for `deg f ≤ k`. -/
def Hypercontractive (m : ℕ) : Prop :=
  ∀ (N k : ℕ) (f : Str N → ℚ), DegLe N f k →
    (2 : ℚ) ^ (N * (m - 1)) * ∑ R, f R ^ (2 * m) ≤ ((2 * m - 1 : ℚ) ^ m) ^ k * (∑ R, f R ^ 2) ^ m

/-- `HC(2)` is Bonami's lemma. -/
theorem hypercontractive_two : Hypercontractive 2 := by
  intro N k f hf
  have h := bonami N k f hf
  norm_num
  simpa using h

/-! ## Weighted power means (Jensen) -/

/-- Weighted Hölder: `(Σ y)^n ≤ (Σ a)^{n-1} Σ y^n / a^{n-1}` for `y ≥ 0`,
`a > 0`, `n ≥ 1`. -/
theorem holder_pow {ι : Type*} (P : Finset ι) (y a : ι → ℚ) (n : ℕ) (hn : 1 ≤ n)
    (hy : ∀ i ∈ P, 0 ≤ y i) (ha : ∀ i ∈ P, 0 < a i) :
    (∑ i ∈ P, y i) ^ n ≤ (∑ i ∈ P, a i) ^ (n - 1) * ∑ i ∈ P, y i ^ n / a i ^ (n - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP; simp
  set S := ∑ i ∈ P, a i with hS
  have hS0 : 0 < S := sum_pos ha hP
  have hJ := (convexOn_pow (n' + 1)).map_sum_le (t := P) (w := fun i => a i / S)
    (p := fun i => y i / a i)
    (fun i hi => div_nonneg (ha i hi).le hS0.le)
    (by rw [← sum_div, div_self hS0.ne'])
    (fun i hi => Set.mem_Ici.mpr (div_nonneg (hy i hi) (ha i hi).le))
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ i ∈ P, a i / S * (y i / a i) = (∑ i ∈ P, y i) / S := by
    rw [sum_div]
    refine sum_congr rfl (fun i hi => ?_)
    have := (ha i hi).ne'
    field_simp
    ring
  have e2 : ∑ i ∈ P, a i / S * (y i / a i) ^ (n' + 1)
      = (∑ i ∈ P, y i ^ (n' + 1) / a i ^ n') / S := by
    rw [sum_div]
    refine sum_congr rfl (fun i hi => ?_)
    have := (ha i hi).ne'
    rw [div_pow, pow_succ (a i)]
    field_simp
    ring
  rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hS0, pow_succ S] at hJ
  have h2 : (∑ i ∈ P, y i) ^ (n' + 1) * S ≤ (S ^ n' * ∑ i ∈ P, y i ^ (n' + 1) / a i ^ n') * S := by
    linarith
  exact le_of_mul_le_mul_right h2 hS0

/-! ## Level-`k` inequality from `HC(m)` -/

theorem levelMass_pow_le (m : ℕ) (hm : 1 ≤ m) (hHC : Hypercontractive m) {N : ℕ}
    (g : Str N → ℚ) (hg : ∀ R, g R = 0 ∨ g R = 1) (k : ℕ) :
    levelMass g k ^ m ≤ ((2 * m - 1 : ℚ) ^ m) ^ k * (2 : ℚ) ^ N * (∑ R, g R) ^ (2 * m - 1) := by
  classical
  set W := levelMass g k
  set F := levelPart g k
  set A := ∑ R, g R
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Str N), S = univ.filter (fun R : Str N => g R = 1) :=
    ⟨_, rfl⟩
  have hg0 : ∀ R, 0 ≤ g R := by intro R; rcases hg R with h | h <;> simp [h]
  have hAS : A = (S.card : ℚ) := by
    simp only [A, hSdef]
    rw [card_filter]; push_cast
    refine sum_congr rfl (fun R _ => ?_)
    rcases hg R with h | h <;> simp [h]
  have hW : W = ∑ R ∈ S, F R := by
    rw [show W = ∑ R, g R * F R from (inner_levelPart g k).symm, hSdef, sum_filter]
    refine sum_congr rfl (fun R _ => ?_)
    rcases hg R with h | h <;> simp [h]
  -- Hölder on the support: W^{2m} ≤ |S|^{2m-1} Σ_S |F|^{2m}
  have h1 : W ^ (2 * m) ≤ (S.card : ℚ) ^ (2 * m - 1) * ∑ R ∈ S, |F R| ^ (2 * m) := by
    have hH := holder_pow S (fun R => |F R|) (fun _ => (1 : ℚ)) (2 * m) (by omega)
      (fun _ _ => abs_nonneg _) (fun _ _ => one_pos)
    simp only [one_pow, div_one, sum_const, nsmul_eq_mul, mul_one] at hH
    calc W ^ (2 * m) = |W| ^ (2 * m) := by
          rw [pow_mul, pow_mul, sq_abs]
      _ ≤ (∑ R ∈ S, |F R|) ^ (2 * m) := by
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
          rw [hW]; exact abs_sum_le_sum_abs _ _
      _ ≤ _ := hH
  have h2 : ∑ R ∈ S, |F R| ^ (2 * m) ≤ ∑ R, F R ^ (2 * m) := by
    have e : ∀ R, |F R| ^ (2 * m) = F R ^ (2 * m) := by
      intro R; rw [pow_mul, pow_mul, sq_abs]
    simp_rw [e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun R _ _ => by rw [pow_mul]; positivity)
  have hB := hHC N k F (degLe_levelPart g k)
  rw [sum_sq_levelPart] at hB
  set c : ℚ := ((2 * m - 1 : ℚ) ^ m) ^ k with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℚ) ≤ 2 * m - 1 := by
      have : (1 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    positivity
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  have hA0 : 0 ≤ A := sum_nonneg (fun R _ => hg0 R)
  -- 2^{N(m-1)} W^{2m} ≤ A^{2m-1} c (2^N W)^m
  have hkey : (2 : ℚ) ^ (N * (m - 1)) * W ^ (2 * m)
      ≤ A ^ (2 * m - 1) * (c * ((2 : ℚ) ^ N * W) ^ m) := by
    calc (2 : ℚ) ^ (N * (m - 1)) * W ^ (2 * m)
        ≤ (2 : ℚ) ^ (N * (m - 1)) * ((S.card : ℚ) ^ (2 * m - 1) * ∑ R, F R ^ (2 * m)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A ^ (2 * m - 1) * ((2 : ℚ) ^ (N * (m - 1)) * ∑ R, F R ^ (2 * m)) := by
          rw [hAS]; ring
      _ ≤ A ^ (2 * m - 1) * (c * ((2 : ℚ) ^ N * W) ^ m) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
  have hW0 : 0 ≤ W := sum_nonneg (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hW0 with h0 | hpos
  · rw [← h0, zero_pow (by omega)]; positivity
  · -- divide by W^m · 2^{N(m-1)}
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hkey ⊢
    have e1 : (2 : ℚ) ^ (N * m') * W ^ (2 * (m' + 1))
        = ((2 : ℚ) ^ (N * m') * W ^ (m' + 1)) * W ^ (m' + 1) := by ring
    have e2 : A ^ (2 * (m' + 1) - 1) * (c * ((2 : ℚ) ^ N * W) ^ (m' + 1))
        = ((2 : ℚ) ^ (N * m') * (c * (2 : ℚ) ^ N * A ^ (2 * (m' + 1) - 1))) * W ^ (m' + 1) := by
      rw [mul_pow, show ((2 : ℚ) ^ N) ^ (m' + 1) = (2 : ℚ) ^ (N * m') * (2 : ℚ) ^ N by
        rw [← pow_mul, ← pow_add]; ring_nf]
      ring
    rw [e1, e2] at hkey
    have h3 := le_of_mul_le_mul_right hkey (by positivity)
    exact le_of_mul_le_mul_left h3 (by positivity)

/-! ## BSM bound from `HC(m)` -/

/-- **BSM bound from `HC(m)`.** For every storage function `f`, every
distinguisher `D` and every `k ≤ N`:

    advantage^{2m} ≤ (2m-1)^{mk} · card σ / C(N,k)^m.
-/
theorem advantage_pow_le (m : ℕ) (hm : 1 ≤ m) (hHC : Hypercontractive m)
    {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) (hk : k ≤ N) :
    advantage f D k ^ (2 * m)
      ≤ ((2 * m - 1 : ℚ) ^ m) ^ k * (Fintype.card σ : ℚ) / (N.choose k : ℚ) ^ m := by
  have hM : (0 : ℚ) < (N.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hk
  set M : ℚ := (N.choose k : ℚ) with hMdef
  set c : ℚ := ((2 * m - 1 : ℚ) ^ m) ^ k with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℚ) ≤ 2 * m - 1 := by
      have : (1 : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    positivity
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  set T := ∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s with hT
  set Y : σ → ℚ := fun s => ∑ K ∈ keys N k, |coeff f K s| with hYdef
  set A : σ → ℚ := fun s => ∑ R, fibre f s R with hAdef
  have hY0 : ∀ s, 0 ≤ Y s := fun s => sum_nonneg (fun _ _ => abs_nonneg _)
  have hA0 : ∀ s, 0 ≤ A s := fun s => sum_nonneg (fun R _ => by unfold fibre; split_ifs <;> norm_num)
  have hTY : |T| ≤ ∑ s, Y s := by
    calc |T| ≤ ∑ K ∈ keys N k, ∑ s : σ, |coeff f K s| := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun K _ => ?_))
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun s _ => ?_))
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_delta_le D s K)
      _ = ∑ s, Y s := by rw [sum_comm]
  have hYm : ∀ s, Y s ^ (2 * m) ≤ M ^ m * (c * (2 : ℚ) ^ N * A s ^ (2 * m - 1)) := by
    intro s
    have hcs := sq_sum_le_card_mul_sum_sq (s := keys N k) (f := fun K => |coeff f K s|)
    rw [card_keys] at hcs
    simp_rw [sq_abs, coeff_eq_fourier] at hcs
    have hY2 : Y s ^ 2 ≤ M * levelMass (fibre f s) k := by
      simp only [hYdef, coeff_eq_fourier]; exact hcs
    have hL := levelMass_pow_le m hm hHC (fibre f s) (fun R => by unfold fibre; split_ifs <;> simp) k
    calc Y s ^ (2 * m) = (Y s ^ 2) ^ m := by rw [pow_mul]
      _ ≤ (M * levelMass (fibre f s) k) ^ m := pow_le_pow_left₀ (sq_nonneg _) hY2 m
      _ = M ^ m * levelMass (fibre f s) k ^ m := by ring
      _ ≤ M ^ m * (c * (2 : ℚ) ^ N * A s ^ (2 * m - 1)) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
  set P := univ.filter (fun s : σ => 0 < A s) with hP
  have hYzero : ∀ s, ¬ 0 < A s → Y s = 0 := by
    intro s hs
    have hAs : A s = 0 := le_antisymm (not_lt.mp hs) (hA0 s)
    have h := hYm s
    rw [hAs, zero_pow (by omega), mul_zero, mul_zero] at h
    have h4 : Y s ^ (2 * m) = 0 := le_antisymm h (by rw [pow_mul]; positivity)
    exact pow_eq_zero_iff (by omega) |>.mp h4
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
  have hH := holder_pow P Y A (2 * m) (by omega) (fun s _ => hY0 s) (fun s hs => (mem_filter.mp hs).2)
  rw [hsumA] at hH
  have hterm : ∑ s ∈ P, Y s ^ (2 * m) / A s ^ (2 * m - 1)
      ≤ (Fintype.card σ : ℚ) * (M ^ m * c * (2 : ℚ) ^ N) := by
    calc ∑ s ∈ P, Y s ^ (2 * m) / A s ^ (2 * m - 1) ≤ ∑ s ∈ P, (M ^ m * c * (2 : ℚ) ^ N) := by
          refine sum_le_sum (fun s hs => ?_)
          have hAs := (mem_filter.mp hs).2
          rw [div_le_iff₀ (by positivity)]
          have := hYm s
          linarith
      _ = (P.card : ℚ) * (M ^ m * c * (2 : ℚ) ^ N) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card σ : ℚ) * (M ^ m * c * (2 : ℚ) ^ N) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_le_univ P
  have hT2m : T ^ (2 * m)
      ≤ ((2 : ℚ) ^ N) ^ (2 * m - 1) * ((Fintype.card σ : ℚ) * (M ^ m * c * (2 : ℚ) ^ N)) := by
    calc T ^ (2 * m) = |T| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      _ ≤ (∑ s, Y s) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) hTY _
      _ = (∑ s ∈ P, Y s) ^ (2 * m) := by rw [hsumY]
      _ ≤ ((2 : ℚ) ^ N) ^ (2 * m - 1) * ∑ s ∈ P, Y s ^ (2 * m) / A s ^ (2 * m - 1) := hH
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)
  rw [advantage_eq, ← hT, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : ((2 : ℚ) ^ N) ^ (2 * m - 1) * (2 : ℚ) ^ N = ((2 : ℚ) ^ N) ^ (2 * m) := by
    rw [← pow_succ]; congr 1; omega
  calc T ^ (2 * m) * M ^ m
      ≤ ((2 : ℚ) ^ N) ^ (2 * m - 1) * ((Fintype.card σ : ℚ) * (M ^ m * c * (2 : ℚ) ^ N)) * M ^ m :=
        mul_le_mul_of_nonneg_right hT2m (by positivity)
    _ = c * (Fintype.card σ : ℚ) * ((((2 : ℚ) ^ N) ^ (2 * m - 1) * (2 : ℚ) ^ N) * M ^ (2 * m)) := by
        rw [pow_mul M]; ring
    _ = c * (Fintype.card σ : ℚ) * ((2 : ℚ) ^ N * M) ^ (2 * m) := by rw [e, mul_pow]

/-- The `m = 2` instance, unconditional via Bonami. -/
theorem advantage_pow_le_two {N : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) (hk : k ≤ N) :
    advantage f D k ^ 4 ≤ ((3 : ℚ) ^ 2) ^ k * (Fintype.card σ : ℚ) / (N.choose k : ℚ) ^ 2 := by
  have := advantage_pow_le 2 (by norm_num) hypercontractive_two f D k hk
  norm_num at this ⊢
  exact this

end PSIC.BoundedStorageHC
