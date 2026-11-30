import PSIC.BoundedStorageHC
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum

/-!
# Hypercontractivity `HC(m)` for every `m ≥ 1`

This file proves, for every `m ≥ 1`, every `k` and every `f : {0,1}^N → ℚ`
of degree at most `k`,

    E[f^{2m}] ≤ (2m-1)^{mk} · E[f²]^m        (`hypercontractive`).

This is the even-moment hypercontractive inequality
`‖f‖_{2m} ≤ (2m-1)^{k/2} ‖f‖₂` (Bonami 1970). It discharges the hypothesis
of `PSIC.BoundedStorageHC`, so the short-key BSM bound
`advantage_pow_le` becomes **unconditional** (`advantage_pow_le_uncond`).

`HC(0)` is false with the current normalization (at `N = 1`, `k = 0`,
`f = 1` it reads `2 ≤ 1`), so `m ≥ 1` is required.

## Proof

Everything stays in `ℚ`: no real powers, no analysis.

Induction on `N`. Split off the first coordinate, `f(b, x) = g x + sgn b · h x`
with `deg g ≤ k` and `deg h ≤ k - 1`. Write `a = Σ g²` and `b = Σ h²`.

1. **Binomial expansion** (`sum_pow_two_mul_split`). Odd powers of `h`
   cancel:
   `Σ f^{2m} = 2 Σ_{j ≤ m} C(2m,2j) S_j` with `S_j = Σ_x (g²)^{m-j} (h²)^j`.
2. **Weighted AM–GM** (`amgm`), proved from discrete convexity of geometric
   sequences:
   `m X^{m-j} Y^j ≤ (m-j) X^m + j Y^m`. Apply it with `X = g²` and
   `Y = μ h²`, where `μ = (2m-1) a / b`. Together with the two induction
   hypotheses this gives the Hölder-type bound
   `2^{N(m-1)} S_j ≤ (2m-1)^{mk-j} a^{m-j} b^j`.
3. **Binomial comparison** (`choose_two_mul_le`): `C(2m,2j) ≤ C(m,j)(2m-1)^j`.
4. **Recombine** with the binomial theorem: `Σ_j C(m,j) a^{m-j} b^j = (a+b)^m`.
-/

namespace PSIC.Hypercontractivity

open Finset
open PSIC.BoundedStorageStat (Str sgn advantage)
open PSIC.Bonami (DegLe sum_cons sum_sq_split)
open PSIC.BoundedStorageHC (Hypercontractive advantage_pow_le)

/-! ## Discrete convexity and AM–GM -/

/-- Chord inequality for sequences with nondecreasing increments on `[0, m)`. -/
theorem chord (d : ℕ → ℚ) (m : ℕ) (hd : ∀ i l, i ≤ l → l < m → d i ≤ d l) (j : ℕ) (hj : j ≤ m) :
    (m : ℚ) * ∑ i ∈ range j, d i ≤ (j : ℚ) * ∑ i ∈ range m, d i := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsplit := sum_range_add_sum_Ico d hj
  have hlow : ∑ i ∈ range (j' + 1), d i ≤ (j' + 1 : ℚ) * d j' := by
    have := sum_le_card_nsmul (range (j' + 1)) d (d j')
      (fun i hi => hd i j' (Nat.lt_succ_iff.mp (mem_range.mp hi)) (by omega))
    simpa [nsmul_eq_mul] using this
  have hhigh : ((m - (j' + 1) : ℕ) : ℚ) * d j' ≤ ∑ i ∈ Ico (j' + 1) m, d i := by
    have := card_nsmul_le_sum (Ico (j' + 1) m) d (d j')
      (fun i hi => hd j' i (by have := (mem_Ico.mp hi).1; omega) (mem_Ico.mp hi).2)
    simpa [nsmul_eq_mul] using this
  have hcast : ((m - (j' + 1) : ℕ) : ℚ) = (m : ℚ) - (j' + 1) := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [hcast] at hhigh
  rw [← hsplit]
  have hmj : (0 : ℚ) ≤ (m : ℚ) - (j' + 1) := by
    have : ((j' + 1 : ℕ) : ℚ) ≤ m := by exact_mod_cast hj
    push_cast at this; linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hlow hmj]

/-- **Weighted AM–GM** with integer weights:
`m · x^{m-j} y^j ≤ (m-j) x^m + j y^m` for `x, y ≥ 0`, `j ≤ m`. -/
theorem amgm (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (m j : ℕ) (hj : j ≤ m) :
    (m : ℚ) * (x ^ (m - j) * y ^ j) ≤ ((m : ℚ) - j) * x ^ m + (j : ℚ) * y ^ m := by
  set f : ℕ → ℚ := fun i => x ^ (m - i) * y ^ i with hf
  set d : ℕ → ℚ := fun i => f (i + 1) - f i with hd
  have hconv : ∀ i, i + 1 < m → d i ≤ d (i + 1) := by
    intro i hi
    obtain ⟨r, rfl⟩ : ∃ r, m = i + 2 + r := ⟨m - (i + 2), by omega⟩
    simp only [hd, hf]
    have e0 : i + 2 + r - i = r + 2 := by omega
    have e1 : i + 2 + r - (i + 1) = r + 1 := by omega
    have e2 : i + 2 + r - (i + 1 + 1) = r := by omega
    rw [e0, e1, e2]
    have h0 : 0 ≤ x ^ r * y ^ i * (x - y) ^ 2 := by positivity
    have hid : (x ^ r * y ^ (i + 1 + 1) - x ^ (r + 1) * y ^ (i + 1))
        - (x ^ (r + 1) * y ^ (i + 1) - x ^ (r + 2) * y ^ i) = x ^ r * y ^ i * (x - y) ^ 2 := by
      ring
    linarith
  have hmono : ∀ i l, i ≤ l → l < m → d i ≤ d l := by
    intro i l hil hlm
    induction l, hil using Nat.le_induction with
    | base => exact le_rfl
    | succ l hil ih => exact (ih (by omega)).trans (hconv l hlm)
  have hc := chord d m hmono j hj
  have tele : ∀ n, ∑ i ∈ range n, d i = f n - f 0 := by
    intro n; simp only [hd]; exact sum_range_sub f n
  rw [tele, tele] at hc
  simp only [hf, Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul] at hc
  nlinarith [hc]

/-! ## Binomial comparison `C(2m,2j) ≤ C(m,j)(2m-1)^j` -/

theorem choose_two_mul_le (m : ℕ) : ∀ j, j ≤ m →
    ((2 * m).choose (2 * j) : ℚ) ≤ (m.choose j : ℚ) * (2 * m - 1 : ℚ) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have IH := ih (by omega)
    -- recurrences
    have r1 : ((2 * m).choose (2 * j + 1) : ℚ) * (2 * j + 1)
        = ((2 * m).choose (2 * j) : ℚ) * (2 * m - 2 * j) := by
      have := Nat.choose_succ_right_eq (2 * m) (2 * j)
      have h' : ((2 * m).choose (2 * j + 1) * (2 * j + 1) : ℕ)
          = (2 * m).choose (2 * j) * (2 * m - 2 * j) := this
      have := congrArg (fun n : ℕ => (n : ℚ)) h'
      push_cast [Nat.cast_sub (by omega : 2 * j ≤ 2 * m)] at this
      linarith
    have r2 : ((2 * m).choose (2 * (j + 1)) : ℚ) * (2 * j + 2)
        = ((2 * m).choose (2 * j + 1) : ℚ) * (2 * m - 2 * j - 1) := by
      have := Nat.choose_succ_right_eq (2 * m) (2 * j + 1)
      have h' : ((2 * m).choose (2 * (j + 1)) * (2 * j + 2) : ℕ)
          = (2 * m).choose (2 * j + 1) * (2 * m - (2 * j + 1)) := by
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; exact this
      have := congrArg (fun n : ℕ => (n : ℚ)) h'
      push_cast [Nat.cast_sub (by omega : 2 * j + 1 ≤ 2 * m)] at this
      linarith
    have r3 : (m.choose (j + 1) : ℚ) * (j + 1) = (m.choose j : ℚ) * (m - j) := by
      have := Nat.choose_succ_right_eq m j
      have := congrArg (fun n : ℕ => (n : ℚ)) this
      push_cast [Nat.cast_sub (by omega : j ≤ m)] at this
      linarith
    set A := ((2 * m).choose (2 * j) : ℚ)
    set A1 := ((2 * m).choose (2 * j + 1) : ℚ)
    set A2 := ((2 * m).choose (2 * (j + 1)) : ℚ)
    set c := (m.choose j : ℚ)
    set c1 := (m.choose (j + 1) : ℚ)
    set P := (2 * m - 1 : ℚ) ^ j
    have hm : (j : ℚ) + 1 ≤ m := by exact_mod_cast hj
    have hP : 0 ≤ P := by
      have : (0 : ℚ) ≤ 2 * m - 1 := by linarith
      positivity
    have hA0 : 0 ≤ A := Nat.cast_nonneg _
    have hc10 : 0 ≤ c1 := Nat.cast_nonneg _
    -- A2 (2j+1)(2j+2) = A (2m-2j)(2m-2j-1)
    have key : A2 * ((2 * j + 1) * (2 * j + 2)) = A * (2 * m - 2 * j) * (2 * m - 2 * j - 1) := by
      have : A2 * ((2 * j + 1) * (2 * j + 2)) = (A2 * (2 * j + 2)) * (2 * j + 1) := by ring
      rw [this, r2]
      have : A1 * (2 * m - 2 * j - 1) * (2 * j + 1) = (A1 * (2 * j + 1)) * (2 * m - 2 * j - 1) := by
        ring
      rw [this, r1]
    have hpos : (0 : ℚ) < (2 * j + 1) * (2 * j + 2) := by positivity
    rw [pow_succ]
    refine le_of_mul_le_mul_right ?_ hpos
    rw [key]
    have h1 : (0 : ℚ) ≤ (2 * m - 2 * j) * (2 * m - 2 * j - 1) := by
      apply mul_nonneg <;> linarith
    calc A * (2 * m - 2 * j) * (2 * m - 2 * j - 1)
        = A * ((2 * m - 2 * j) * (2 * m - 2 * j - 1)) := by ring
      _ ≤ (c * P) * ((2 * m - 2 * j) * (2 * m - 2 * j - 1)) :=
          mul_le_mul_of_nonneg_right IH h1
      _ = 2 * P * (2 * m - 2 * j - 1) * (c * (m - j)) := by ring
      _ = 2 * P * (2 * m - 2 * j - 1) * (c1 * (j + 1)) := by rw [r3]
      _ ≤ 2 * P * ((2 * m - 1) * (2 * j + 1)) * (c1 * (j + 1)) := by
          have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          nlinarith
      _ = c1 * (P * (2 * m - 1)) * ((2 * j + 1) * (2 * j + 2)) := by ring

/-! ## Binomial expansion: odd powers cancel -/

theorem sum_even (φ : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range (2 * m + 1), (1 + (-1 : ℚ) ^ i) * φ i = 2 * ∑ j ∈ range (m + 1), φ (2 * j) := by
  induction m with
  | zero => simp only [Nat.mul_zero, Nat.zero_add, sum_range_one, pow_zero]; ring
  | succ m ih =>
    have e1 : (-1 : ℚ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have e2 : (-1 : ℚ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, e1]; norm_num
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => φ (2 * j)) (m + 1), e1, e2,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    ring

theorem pow_split (u v : ℚ) (m : ℕ) :
    (u + v) ^ (2 * m) + (u - v) ^ (2 * m)
      = 2 * ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℚ) * ((u ^ 2) ^ (m - j) * (v ^ 2) ^ j) := by
  have h1 := add_pow v u (2 * m)
  have h2 := add_pow (-v) u (2 * m)
  rw [add_comm u v, show u - v = -v + u by ring, h1, h2, ← sum_add_distrib]
  have h3 : ∀ i ∈ range (2 * m + 1),
      v ^ i * u ^ (2 * m - i) * ((2 * m).choose i : ℚ) + (-v) ^ i * u ^ (2 * m - i) * ((2 * m).choose i : ℚ)
        = (1 + (-1 : ℚ) ^ i) * (v ^ i * u ^ (2 * m - i) * ((2 * m).choose i : ℚ)) := by
    intro i _; rw [neg_pow]; ring
  rw [sum_congr rfl h3, sum_even]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul, pow_mul]
  ring

/-! ## The main theorem -/

set_option maxHeartbeats 1000000 in
/-- **Hypercontractivity** `HC(m)` for every `m ≥ 1`:
`2^{N(m-1)} Σ f^{2m} ≤ (2m-1)^{mk} (Σ f²)^m` for `deg f ≤ k`. -/
theorem hypercontractive (m : ℕ) (hm : 1 ≤ m) : Hypercontractive m := by
  have hq1 : (1 : ℚ) ≤ 2 * m - 1 := by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hc1 : (1 : ℚ) ≤ (2 * m - 1 : ℚ) ^ m := one_le_pow₀ hq1
  intro N
  induction N with
  | zero =>
    intro k f _
    have hu : (univ : Finset (Str 0)) = {fun i => i.elim0} := by
      ext R; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
    rw [hu, sum_singleton, sum_singleton, zero_mul, pow_zero, one_mul, ← pow_mul (f _) 2 m]
    have : 0 ≤ f (fun i => i.elim0) ^ (2 * m) := by rw [pow_mul]; positivity
    exact le_mul_of_one_le_left this (one_le_pow₀ hc1)
  | succ N ih =>
    intro k F hF
    obtain ⟨g, h, hg, hh0, hh, hFe⟩ := hF
    set q : ℚ := 2 * m - 1 with hqdef
    set c : ℚ := q ^ m with hcdef
    set E : ℚ := (2 : ℚ) ^ (N * (m - 1)) with hE
    have hEpos : 0 < E := by positivity
    set a := ∑ x, g x ^ 2 with ha
    set b := ∑ x, h x ^ 2 with hb
    have ha0 : 0 ≤ a := sum_nonneg (fun _ _ => sq_nonneg _)
    have hb0 : 0 ≤ b := sum_nonneg (fun _ _ => sq_nonneg _)
    have hF2 : ∑ R, F R ^ 2 = 2 * (a + b) := by rw [sum_sq_split F g h hFe]; ring
    have hF2m : ∑ R, F R ^ (2 * m) = ∑ x, ((g x + h x) ^ (2 * m) + (g x - h x) ^ (2 * m)) := by
      rw [sum_cons, ← sum_add_distrib]
      refine sum_congr rfl (fun x _ => ?_)
      rw [hFe, hFe]; simp [sgn, sub_eq_add_neg]
    -- exponent bookkeeping: 2^{(N+1)(m-1)} = E · 2^{m-1}, and 2^m = 2 · 2^{m-1}
    have hexp : (2 : ℚ) ^ ((N + 1) * (m - 1)) = E * 2 ^ (m - 1) := by
      rw [hE, ← pow_add]; congr 1; ring
    have h2m : (2 : ℚ) ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hexp, hF2, mul_pow, h2m]
    -- the case `h ≡ 0`
    have case_h0 : (∀ x, h x = 0) → ∀ k', k' ≤ k → DegLe N g k' →
        E * 2 ^ (m - 1) * ∑ x, ((g x + h x) ^ (2 * m) + (g x - h x) ^ (2 * m))
          ≤ (c ^ k) * (2 * 2 ^ (m - 1) * (a + b) ^ m) := by
      intro h0 k' hk' hg'
      have hb' : b = 0 := by simp [hb, h0]
      have e : ∑ x, ((g x + h x) ^ (2 * m) + (g x - h x) ^ (2 * m)) = 2 * ∑ x, g x ^ (2 * m) := by
        rw [mul_sum]; refine sum_congr rfl (fun x _ => ?_); rw [h0]; ring
      rw [e, hb', add_zero]
      have IH := ih k' g hg'
      have hck : c ^ k' ≤ c ^ k := pow_le_pow_right₀ hc1 hk'
      have hP : (0 : ℚ) < 2 ^ (m - 1) := by positivity
      have : E * ∑ x, g x ^ (2 * m) ≤ c ^ k * a ^ m :=
        IH.trans (mul_le_mul_of_nonneg_right hck (by positivity))
      nlinarith [this, hP]
    rcases Nat.eq_zero_or_eq_succ_pred k with hk | hk
    · -- degree 0
      have h0 := hh0 hk
      rw [hF2m]
      exact case_h0 (fun x => by simp [h0]) k le_rfl hg
    set k' := k.pred
    have IHg := ih k g hg
    have IHh := ih k' h (hh k' hk)
    by_cases hbz : b = 0
    · have h0 : ∀ x, h x = 0 := by
        intro x
        have := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (h x))).mp hbz.symm.symm x (mem_univ x)
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      rw [hF2m]
      exact case_h0 h0 k le_rfl hg
    by_cases haz : a = 0
    · -- `g ≡ 0`: `F = ± h`
      have g0 : ∀ x, g x = 0 := by
        intro x
        have := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (g x))).mp haz x (mem_univ x)
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have e : ∑ R, F R ^ (2 * m) = 2 * ∑ x, h x ^ (2 * m) := by
        rw [hF2m, mul_sum]; refine sum_congr rfl (fun x _ => ?_); rw [g0]
        rw [zero_add, zero_sub, neg_pow, pow_mul (-1 : ℚ)]; norm_num; ring
      rw [e, haz, zero_add]
      have hck : c ^ k' ≤ c ^ k := pow_le_pow_right₀ hc1 (by omega)
      have hP : (0 : ℚ) < 2 ^ (m - 1) := by positivity
      have : E * ∑ x, h x ^ (2 * m) ≤ c ^ k * b ^ m :=
        IHh.trans (mul_le_mul_of_nonneg_right hck (by positivity))
      nlinarith [this, hP]
    -- main case: `a > 0`, `b > 0`, `k = k' + 1`
    have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm haz)
    have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hqpos : 0 < q := by linarith
    set μ : ℚ := q * a / b with hμ
    have hμpos : 0 < μ := by positivity
    have hck : c ^ k = c ^ k' * q ^ m := by rw [hk, pow_succ]
    -- per-term bound
    have hterm : ∀ j ∈ range (m + 1),
        E * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j ≤ c ^ k * a ^ m / μ ^ j := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpt : ∀ x, (m : ℚ) * μ ^ j * ((g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j)
          ≤ ((m : ℚ) - j) * g x ^ (2 * m) + (j : ℚ) * μ ^ m * h x ^ (2 * m) := by
        intro x
        have := amgm (g x ^ 2) (μ * h x ^ 2) (sq_nonneg _) (by positivity) m j hjm
        rw [mul_pow, mul_pow] at this
        rw [pow_mul, pow_mul]
        linarith
      have hsum : (m : ℚ) * μ ^ j * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j
          ≤ ((m : ℚ) - j) * ∑ x, g x ^ (2 * m) + (j : ℚ) * μ ^ m * ∑ x, h x ^ (2 * m) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum (fun x _ => hpt x)
      have hmj : (0 : ℚ) ≤ (m : ℚ) - j := by
        have : (j : ℚ) ≤ m := by exact_mod_cast hjm
        linarith
      have hμm : μ ^ m * (c ^ k' * b ^ m) = c ^ k * a ^ m := by
        rw [hck, hμ, div_pow, mul_pow]
        field_simp
        ring
      have hmpos : (0 : ℚ) < m := by exact_mod_cast hm
      have step : (m : ℚ) * (μ ^ j * (E * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j))
          ≤ (m : ℚ) * (c ^ k * a ^ m) := by
        calc (m : ℚ) * (μ ^ j * (E * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j))
            = E * ((m : ℚ) * μ ^ j * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j) := by ring
          _ ≤ E * (((m : ℚ) - j) * ∑ x, g x ^ (2 * m) + (j : ℚ) * μ ^ m * ∑ x, h x ^ (2 * m)) :=
              mul_le_mul_of_nonneg_left hsum hEpos.le
          _ = ((m : ℚ) - j) * (E * ∑ x, g x ^ (2 * m)) + (j : ℚ) * μ ^ m * (E * ∑ x, h x ^ (2 * m)) := by
              ring
          _ ≤ ((m : ℚ) - j) * (c ^ k * a ^ m) + (j : ℚ) * μ ^ m * (c ^ k' * b ^ m) := by
              gcongr
          _ = (m : ℚ) * (c ^ k * a ^ m) := by rw [mul_assoc (j : ℚ), hμm]; ring
      have step2 := le_of_mul_le_mul_left step hmpos
      rw [le_div_iff₀ (by positivity)]
      linarith
    -- recombine
    have hsplit : ∑ x, ((g x + h x) ^ (2 * m) + (g x - h x) ^ (2 * m))
        = 2 * ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℚ) *
            ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j := by
      simp_rw [pow_split, ← mul_sum]
      rw [sum_comm]
      simp_rw [mul_sum]
    have hcomb : E * ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℚ) *
        ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j ≤ c ^ k * (a + b) ^ m := by
      rw [mul_sum]
      calc ∑ j ∈ range (m + 1), E * (((2 * m).choose (2 * j) : ℚ) *
              ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j)
          ≤ ∑ j ∈ range (m + 1), ((m.choose j : ℚ) * q ^ j) * (c ^ k * a ^ m / μ ^ j) := by
            refine sum_le_sum (fun j hj => ?_)
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have hC := choose_two_mul_le m j hjm
            have hT := hterm j hj
            have hS0 : 0 ≤ ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j :=
              sum_nonneg (fun x _ => by positivity)
            calc E * (((2 * m).choose (2 * j) : ℚ) * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j)
                = ((2 * m).choose (2 * j) : ℚ) * (E * ∑ x, (g x ^ 2) ^ (m - j) * (h x ^ 2) ^ j) := by
                  ring
              _ ≤ ((m.choose j : ℚ) * q ^ j) * (c ^ k * a ^ m / μ ^ j) :=
                  mul_le_mul hC hT (by positivity) (by positivity)
        _ = c ^ k * ∑ j ∈ range (m + 1), b ^ j * a ^ (m - j) * (m.choose j : ℚ) := by
            rw [mul_sum]
            refine sum_congr rfl (fun j hj => ?_)
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
            have ham : a ^ m = a ^ (m - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
            rw [hμ, div_pow, mul_pow, ham]
            field_simp
            ring
        _ = c ^ k * (a + b) ^ m := by rw [add_comm a b, add_pow]
    rw [hF2m, hsplit]
    have hP : (0 : ℚ) < 2 ^ (m - 1) := by positivity
    nlinarith [hcomb, hP]

/-! ## Consequences for bounded storage -/

/-- **Short-key BSM bound, unconditional.** For every `m ≥ 1`, storage
function, distinguisher and `k ≤ N`:

    advantage^{2m} ≤ (2m-1)^{mk} · card σ / C(N,k)^m.
-/
theorem advantage_pow_le_uncond (m : ℕ) (hm : 1 ≤ m) {N : ℕ} {σ : Type*} [Fintype σ]
    [DecidableEq σ] (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) (hk : k ≤ N) :
    advantage f D k ^ (2 * m)
      ≤ ((2 * m - 1 : ℚ) ^ m) ^ k * (Fintype.card σ : ℚ) / (N.choose k : ℚ) ^ m :=
  advantage_pow_le m hm (hypercontractive m hm) f D k hk

/-- **Exact parameter condition.** With at most `2^s` storage states, if
`(2m-1)^{mk} · 2^{s + 2mt} ≤ C(N,k)^m` for some `m ≥ 1`, then
`advantage^{2m} ≤ 4^{-mt}`, i.e. `|advantage| ≤ 2^{-t}`. -/
theorem advantage_le_of_params (m : ℕ) (hm : 1 ≤ m) {N : ℕ} {σ : Type*} [Fintype σ]
    [DecidableEq σ] (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k s t : ℕ)
    (hk : k ≤ N) (hσ : Fintype.card σ ≤ 2 ^ s)
    (hP : (2 * m - 1) ^ (m * k) * 2 ^ (s + 2 * m * t) ≤ (N.choose k) ^ m) :
    advantage f D k ^ (2 * m) ≤ 1 / 4 ^ (m * t) := by
  have hM : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  refine (advantage_pow_le_uncond m hm f D k hk).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ s := by exact_mod_cast hσ
  have hcast : ((2 * m - 1 : ℕ) : ℚ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hP' : ((2 * m - 1 : ℚ)) ^ (m * k) * 2 ^ (s + 2 * m * t) ≤ (N.choose k : ℚ) ^ m := by
    rw [← hcast]; exact_mod_cast hP
  have hq : (0 : ℚ) ≤ 2 * m - 1 := by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  calc ((2 * m - 1 : ℚ) ^ m) ^ k * (Fintype.card σ : ℚ) * 4 ^ (m * t)
      ≤ ((2 * m - 1 : ℚ) ^ m) ^ k * 2 ^ s * 4 ^ (m * t) := by gcongr
    _ = ((2 * m - 1 : ℚ)) ^ (m * k) * 2 ^ (s + 2 * m * t) := by
        rw [← pow_mul, pow_add, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf
    _ ≤ (N.choose k : ℚ) ^ m := hP'

end PSIC.Hypercontractivity
