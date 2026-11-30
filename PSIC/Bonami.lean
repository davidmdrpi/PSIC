import PSIC.BoundedStorageStat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bonami's lemma (4-norm hypercontractivity on the Boolean cube)

For a function `f : {0,1}^N → ℚ` of degree at most `k`,

    E[f⁴] ≤ 9^k · E[f²]²,      equivalently      2^N · Σ f⁴ ≤ 9^k · (Σ f²)².

This is the first case of the hypercontractive inequality
`‖f‖_q ≤ (q-1)^{k/2} ‖f‖₂` (here `q = 4`). It is the engine behind the
level-`k` inequality used for bounded-storage security in
`PSIC.BoundedStorageLevelK`.

**Degree.** `DegLe N f k` is defined by splitting off the first coordinate:
`f (b, x) = g x + sgn b · h x` with `deg g ≤ k` and `deg h ≤ k - 1`
(`h = 0` when `k = 0`). `degLe_chi` shows that a Walsh character `χ_K` has
degree `≤ |K|`. Sums and scalar multiples preserve degree.

**Proof of Bonami** (induction on `N`). With `f = g + x₀ h`, odd powers of
`x₀` average to zero:

    Σ f⁴ = 2 Σ (g⁴ + 6 g²h² + h⁴),     Σ f² = 2 Σ (g² + h²).

Cauchy–Schwarz and the two induction hypotheses bound `Σ g²h²` by
`3^{2k-1} (Σ g²)(Σ h²) / 2^N`. The constants then combine exactly into
`9^k (Σ g² + Σ h²)²`.
-/

namespace PSIC.Bonami

open Finset
open PSIC.BoundedStorageStat (Str sgn chi keys)

/-- Degree at most `k`, defined by recursion on the number of variables. -/
def DegLe : (N : ℕ) → (Str N → ℚ) → ℕ → Prop
  | 0, _, _ => True
  | N + 1, f, k => ∃ g h : Str N → ℚ, DegLe N g k ∧ (k = 0 → h = 0) ∧
      (∀ j, k = j + 1 → DegLe N h j) ∧ ∀ b x, f (Fin.cons b x) = g x + sgn b * h x

/-! ## Splitting sums over the first coordinate -/

theorem sum_cons {N : ℕ} (φ : Str (N + 1) → ℚ) :
    ∑ F : Str (N + 1), φ F = ∑ x : Str N, φ (Fin.cons false x) + ∑ x : Str N, φ (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

/-! ## Closure properties of `DegLe` -/

theorem degLe_zero (N k : ℕ) : DegLe N (fun _ => 0) k := by
  induction N generalizing k with
  | zero => trivial
  | succ N ih =>
    exact ⟨fun _ => 0, fun _ => 0, ih k, fun _ => rfl, fun j _ => ih j, fun b x => by simp⟩

theorem degLe_add {N : ℕ} {k : ℕ} {f f' : Str N → ℚ} (hf : DegLe N f k) (hf' : DegLe N f' k) :
    DegLe N (fun R => f R + f' R) k := by
  induction N generalizing k with
  | zero => trivial
  | succ N ih =>
    obtain ⟨g, h, hg, hh0, hh, hfe⟩ := hf
    obtain ⟨g', h', hg', hh0', hh', hfe'⟩ := hf'
    refine ⟨fun x => g x + g' x, fun x => h x + h' x, ih hg hg', fun hk => ?_,
      fun j hj => ih (hh j hj) (hh' j hj), fun b x => ?_⟩
    · rw [hh0 hk, hh0' hk]; funext x; simp
    · simp only [hfe, hfe']; ring

theorem degLe_smul {N : ℕ} {k : ℕ} {f : Str N → ℚ} (c : ℚ) (hf : DegLe N f k) :
    DegLe N (fun R => c * f R) k := by
  induction N generalizing k with
  | zero => trivial
  | succ N ih =>
    obtain ⟨g, h, hg, hh0, hh, hfe⟩ := hf
    refine ⟨fun x => c * g x, fun x => c * h x, ih hg, fun hk => ?_,
      fun j hj => ih (hh j hj), fun b x => ?_⟩
    · rw [hh0 hk]; funext x; simp
    · simp only [hfe]; ring

theorem degLe_sum {N : ℕ} {k : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Str N → ℚ)
    (hF : ∀ i ∈ s, DegLe N (F i) k) : DegLe N (fun R => ∑ i ∈ s, F i R) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degLe_zero N k
  | insert hi ih =>
    rename_i i s
    have h1 := hF i (mem_insert_self i s)
    have h2 := ih (fun j hj => hF j (mem_insert_of_mem hj))
    have := degLe_add h1 h2
    simpa [sum_insert hi] using this

/-! ## Characters have degree at most their size -/

/-- The positions `j` with `j.succ ∈ K`. -/
def tailSet {N : ℕ} (K : Finset (Fin (N + 1))) : Finset (Fin N) :=
  univ.filter (fun j => j.succ ∈ K)

theorem card_split {N : ℕ} (K : Finset (Fin (N + 1))) :
    K.card = (if (0 : Fin (N + 1)) ∈ K then 1 else 0) + (tailSet K).card := by
  have h1 : K.card = ∑ i : Fin (N + 1), if i ∈ K then 1 else 0 := by
    simp [sum_boole]
  rw [h1, Fin.sum_univ_succ]
  simp [tailSet, sum_boole]

theorem chi_cons {N : ℕ} (K : Finset (Fin (N + 1))) (b : Bool) (x : Str N) :
    chi K (Fin.cons b x) = (if (0 : Fin (N + 1)) ∈ K then sgn b else 1) * chi (tailSet K) x := by
  unfold chi tailSet
  conv_lhs => rw [← univ_inter K, ← prod_ite_mem univ K]
  rw [Fin.prod_univ_succ, prod_filter]
  simp

theorem degLe_chi {N : ℕ} (K : Finset (Fin N)) (k : ℕ) (hK : K.card ≤ k) : DegLe N (chi K) k := by
  induction N generalizing k with
  | zero => trivial
  | succ N ih =>
    have hc := card_split K
    by_cases h0 : (0 : Fin (N + 1)) ∈ K
    · rw [if_pos h0] at hc
      refine ⟨fun _ => 0, chi (tailSet K), degLe_zero N k, fun hk => by omega,
        fun j hj => ih _ j (by omega), fun b x => ?_⟩
      rw [chi_cons, if_pos h0]; ring
    · rw [if_neg h0] at hc
      refine ⟨chi (tailSet K), fun _ => 0, ih _ k (by omega), fun _ => rfl,
        fun j _ => degLe_zero N j, fun b x => ?_⟩
      rw [chi_cons, if_neg h0]; ring

/-! ## Bonami's lemma -/

theorem sum_sq_split {N : ℕ} (F : Str (N + 1) → ℚ) (g h : Str N → ℚ)
    (hF : ∀ b x, F (Fin.cons b x) = g x + sgn b * h x) :
    ∑ R, F R ^ 2 = 2 * ∑ x, g x ^ 2 + 2 * ∑ x, h x ^ 2 := by
  rw [sum_cons, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rw [hF, hF]; simp only [sgn]; simp; ring

theorem sum_four_split {N : ℕ} (F : Str (N + 1) → ℚ) (g h : Str N → ℚ)
    (hF : ∀ b x, F (Fin.cons b x) = g x + sgn b * h x) :
    ∑ R, F R ^ 4 = 2 * ∑ x, g x ^ 4 + 12 * ∑ x, g x ^ 2 * h x ^ 2 + 2 * ∑ x, h x ^ 4 := by
  rw [sum_cons, ← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rw [hF, hF]; simp only [sgn]; simp; ring

/-- **Bonami's lemma**: `2^N Σ f⁴ ≤ 9^k (Σ f²)²` for `deg f ≤ k`. -/
theorem bonami : ∀ (N k : ℕ) (f : Str N → ℚ), DegLe N f k →
    (2 : ℚ) ^ N * ∑ R, f R ^ 4 ≤ 9 ^ k * (∑ R, f R ^ 2) ^ 2 := by
  intro N
  induction N with
  | zero =>
    intro k f _
    have hu : (univ : Finset (Str 0)) = {fun i => i.elim0} := by
      ext R; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
    rw [hu, sum_singleton, sum_singleton, pow_zero, one_mul]
    have h9 : (1 : ℚ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
    have : (f (fun i => i.elim0) ^ 2) ^ 2 = f (fun i => i.elim0) ^ 4 := by ring
    rw [this]
    nlinarith [pow_nonneg (sq_nonneg (f (fun i => i.elim0))) 2]
  | succ N ih =>
    intro k F hF
    obtain ⟨g, h, hg, hh0, hh, hFe⟩ := hF
    rw [sum_four_split F g h hFe, sum_sq_split F g h hFe]
    have IHg := ih k g hg
    have hpow : (0 : ℚ) < 2 ^ N := by positivity
    set a := ∑ x, g x ^ 2 with ha
    set b := ∑ x, h x ^ 2 with hb
    set A4 := ∑ x, g x ^ 4 with hA4
    set B4 := ∑ x, h x ^ 4 with hB4
    set C := ∑ x, g x ^ 2 * h x ^ 2 with hC
    have ha0 : 0 ≤ a := sum_nonneg (fun _ _ => sq_nonneg _)
    have hb0 : 0 ≤ b := sum_nonneg (fun _ _ => sq_nonneg _)
    rcases Nat.eq_zero_or_eq_succ_pred k with hk | hk
    · -- degree 0: `h = 0`
      have h0 := hh0 hk
      have hb' : b = 0 := by simp [hb, h0]
      have hB' : B4 = 0 := by simp [hB4, h0]
      have hC' : C = 0 := by simp [hC, h0]
      rw [hb', hB', hC', hk]
      rw [hk] at IHg
      rw [pow_succ]
      nlinarith
    · set j := k.pred
      have IHh := ih j h (hh j hk)
      -- Cauchy–Schwarz: C² ≤ A4 · B4
      have hCS : C ^ 2 ≤ A4 * B4 := by
        have := sum_mul_sq_le_sq_mul_sq univ (fun x => g x ^ 2) (fun x => h x ^ 2)
        simpa [hC, hA4, hB4, ← pow_mul] using this
      have hC0 : 0 ≤ C := sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hA0 : 0 ≤ A4 := sum_nonneg (fun _ _ => by positivity)
      have hB0 : 0 ≤ B4 := sum_nonneg (fun _ _ => by positivity)
      have h9 : (9 : ℚ) ^ k = 9 * 9 ^ j := by rw [hk, pow_succ]; ring
      have hX : (0 : ℚ) < 9 ^ j := by positivity
      -- (2^N C)² ≤ (2^N A4)(2^N B4) ≤ 9^k a² · 9^j b² = (3 · 9^j · a b)²
      have hsq : ((2 : ℚ) ^ N * C) ^ 2 ≤ (3 * 9 ^ j * (a * b)) ^ 2 := by
        calc ((2 : ℚ) ^ N * C) ^ 2 = (2 : ℚ) ^ N * (2 : ℚ) ^ N * C ^ 2 := by ring
          _ ≤ (2 : ℚ) ^ N * (2 : ℚ) ^ N * (A4 * B4) :=
              mul_le_mul_of_nonneg_left hCS (by positivity)
          _ = ((2 : ℚ) ^ N * A4) * ((2 : ℚ) ^ N * B4) := by ring
          _ ≤ (9 ^ k * a ^ 2) * (9 ^ j * b ^ 2) :=
              mul_le_mul IHg IHh (by positivity) (by positivity)
          _ = (3 * 9 ^ j * (a * b)) ^ 2 := by rw [h9]; ring
      have hlin : (2 : ℚ) ^ N * C ≤ 3 * 9 ^ j * (a * b) :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq
      rw [h9] at IHg ⊢
      rw [pow_succ]
      nlinarith [mul_nonneg hX.le (sq_nonneg b), mul_nonneg hX.le (mul_nonneg ha0 hb0)]

end PSIC.Bonami
