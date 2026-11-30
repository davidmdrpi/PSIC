import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-storage model: the statistical theorem

This file proves a quantitative security bound for one-bit bounded-storage
encryption, with probabilities computed exactly as finite averages.

## The game

* A broadcast `R` is uniform on `{0,1}^N`.
* The adversary commits to stored state `f R`, where `f : Str N → σ` is an
  **arbitrary** function (unbounded computation) and `σ` is any finite type.
  Storing `s` bits means `Fintype.card σ ≤ 2^s`.
* Then a key `K` is drawn, uniform among the `k`-element subsets of the `N`
  positions and independent of `R`. The key is **disclosed** to the
  adversary (everlasting security).
* The ciphertext of a bit `m` is `m ⊕ pad K R`, where `pad K R` is the
  parity of `R` on `K`.
* A distinguisher `D : σ → Finset (Fin N) → Bool → Bool`, also arbitrary,
  sees the whole view `(f R, K, m ⊕ pad K R)`.

`advantage f D k = Pr[D = 1 | m = 1] - Pr[D = 1 | m = 0]`, with the
probability over `R` and `K`. Taking the best `D`, this is the statistical
distance between the two view distributions.

## Results

* `advantage_sq_le` (**main theorem**): for every `f`, every `D` and every
  `k ≤ N`,

      advantage² ≤ card σ / C(N, k).

  So with `s` bits of storage the advantage is at most
  `√(2^s / C(N,k))`. `advantage_sq_le_pow` gives the form
  `2^{s + 2t} ≤ C(N,k) → advantage² ≤ 4^{-t}`.
* `full_key_breaks` (**regression test** for the review counterexample): for
  `k = N` an adversary storing one bit, the parity of `R`, wins with
  advantage exactly `1`. This is consistent with the theorem, since
  `C(N, N) = 1`.

## Valid parameter range, honestly

The bound is meaningful when the key's entropy `log₂ C(N,k)` exceeds the
adversary's storage `s` by the security margin `2t`. It does **not** give
the stronger regime of Aumann–Ding–Rabin and Vadhan (storage `s = γN` with
a short key of `k = O(t)` positions). That regime needs the Fourier
level-`k` inequality (hypercontractivity) or a local-extractor analysis.
See `PSIC.BoundedStorageLevelK` (Bonami step, unconditional) and
`PSIC.BoundedStorageHC` and `PSIC.Hypercontractivity` (short-key regime, unconditional).

## Proof outline

1. The advantage equals an average over keys of `Σ_σ δ(σ,K) A(K,σ)`, where
   `A(K,σ) = Σ_{R : f R = σ} χ_K(R)` is a Fourier coefficient of the fibre
   `f⁻¹(σ)` and `|δ| ≤ 1`.
2. Cauchy–Schwarz over the `C(N,k) · card σ` pairs `(K, σ)`.
3. Parseval: `Σ_{all K} A(K,σ)² = 2^N · |f⁻¹(σ)|`, and the fibres partition
   `{0,1}^N`.
-/

namespace PSIC.BoundedStorageStat

open Finset

/-- Broadcast strings of length `N`. -/
abbrev Str (N : ℕ) := Fin N → Bool

variable {N : ℕ}

/-- `±1` encoding of a bit: `false ↦ 1`, `true ↦ -1`. -/
def sgn (b : Bool) : ℚ := if b then -1 else 1

/-- The Walsh character of the subset `K`, evaluated at `R`. -/
def chi (K : Finset (Fin N)) (R : Str N) : ℚ := ∏ i ∈ K, sgn (R i)

/-- The one-time pad bit: parity of `R` on the positions in `K`. -/
def pad (K : Finset (Fin N)) (R : Str N) : Bool := (K.filter (fun i => R i = true)).card % 2 == 1

/-- All keys: the `k`-element subsets of the positions. -/
def keys (N k : ℕ) : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard k

theorem card_keys (N k : ℕ) : (keys N k).card = N.choose k := by
  simp [keys, card_powersetCard]

theorem card_str (N : ℕ) : Fintype.card (Str N) = 2 ^ N := by
  simp [Fintype.card_fun]

/-! ## The pad and the character -/

theorem sgn_pad (K : Finset (Fin N)) (R : Str N) : sgn (pad K R) = chi K R := by
  have h1 : chi K R = (-1 : ℚ) ^ (K.filter (fun i => R i = true)).card := by
    unfold chi sgn
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [h1, neg_one_pow_eq_pow_mod_two]
  unfold pad sgn
  rcases Nat.mod_two_eq_zero_or_one (K.filter (fun i => R i = true)).card with h | h
  · rw [h]; simp
  · rw [h]; simp

/-! ## The game -/

/-- `1` if the distinguisher outputs `true`, else `0`. -/
def ind (b : Bool) : ℚ := if b then 1 else 0

/-- Probability that `D` outputs `true` when the message bit is `m`. -/
def prob {σ : Type*} (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ)
    (m : Bool) : ℚ :=
  (∑ K ∈ keys N k, ∑ R : Str N, ind (D (f R) K (xor m (pad K R)))) /
    ((2 : ℚ) ^ N * (N.choose k : ℚ))

/-- Distinguishing advantage. -/
def advantage {σ : Type*} (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) : ℚ :=
  prob f D k true - prob f D k false

/-! ## Step 1: the advantage as a sum of Fourier coefficients -/

/-- Fourier coefficient of the fibre `f⁻¹(σ)` at the key `K`. -/
def coeff {σ : Type*} [DecidableEq σ] (f : Str N → σ) (K : Finset (Fin N)) (s : σ) : ℚ :=
  ∑ R : Str N, if f R = s then chi K R else 0

/-- The bias of the distinguisher on stored state `s` and key `K`. -/
def delta {σ : Type*} (D : σ → Finset (Fin N) → Bool → Bool) (s : σ) (K : Finset (Fin N)) : ℚ :=
  ind (D s K true) - ind (D s K false)

theorem ind_xor_diff (d : Bool → Bool) (b : Bool) :
    ind (d (xor true b)) - ind (d (xor false b)) = (ind (d true) - ind (d false)) * sgn b := by
  cases b <;> simp [sgn, ind]

theorem abs_delta_le {σ : Type*} (D : σ → Finset (Fin N) → Bool → Bool) (s : σ)
    (K : Finset (Fin N)) : |delta D s K| ≤ 1 := by
  unfold delta ind
  cases D s K true <;> cases D s K false <;> norm_num

theorem diff_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (K : Finset (Fin N)) :
    ∑ R : Str N, (ind (D (f R) K (xor true (pad K R))) - ind (D (f R) K (xor false (pad K R))))
      = ∑ s : σ, delta D s K * coeff f K s := by
  have h : ∀ R : Str N,
      ind (D (f R) K (xor true (pad K R))) - ind (D (f R) K (xor false (pad K R)))
        = ∑ s : σ, if f R = s then delta D s K * chi K R else 0 := by
    intro R
    rw [ind_xor_diff (D (f R) K) (pad K R), sgn_pad, sum_ite_eq]
    simp [delta]
  rw [sum_congr rfl (fun R _ => h R), sum_comm]
  refine sum_congr rfl (fun s _ => ?_)
  unfold coeff
  rw [mul_sum]
  refine sum_congr rfl (fun R _ => ?_)
  split_ifs <;> simp

theorem advantage_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) :
    advantage f D k =
      (∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s) /
        ((2 : ℚ) ^ N * (N.choose k : ℚ)) := by
  unfold advantage prob
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl (fun K _ => ?_)
  rw [← sum_sub_distrib, diff_eq]

/-! ## Step 3: Parseval -/

/-- Product of two characters at the same key. -/
theorem chi_mul_chi (K : Finset (Fin N)) (R R' : Str N) :
    chi K R * chi K R' = ∏ i ∈ K, sgn (R i) * sgn (R' i) := by
  unfold chi
  rw [prod_mul_distrib]

theorem one_add_sgn_mul (a b : Bool) : 1 + sgn a * sgn b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sgn]

/-- Orthogonality of characters. -/
theorem sum_chi_mul_chi (R R' : Str N) :
    ∑ K : Finset (Fin N), chi K R * chi K R' = if R = R' then (2 : ℚ) ^ N else 0 := by
  simp_rw [chi_mul_chi]
  rw [← powerset_univ, ← prod_one_add]
  simp_rw [one_add_sgn_mul]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ : ∃ i, R i ≠ R' i := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- **Parseval** for functions on `{0,1}^N`. -/
theorem parseval (g : Str N → ℚ) :
    ∑ K : Finset (Fin N), (∑ R : Str N, g R * chi K R) ^ 2
      = (2 : ℚ) ^ N * ∑ R : Str N, g R ^ 2 := by
  have h : ∀ K : Finset (Fin N), (∑ R : Str N, g R * chi K R) ^ 2
      = ∑ R : Str N, ∑ R' : Str N, g R * g R' * (chi K R * chi K R') := by
    intro K
    rw [sq, sum_mul_sum]
    refine sum_congr rfl (fun R _ => sum_congr rfl (fun R' _ => ?_))
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun R _ => ?_)
  rw [sum_comm]
  simp_rw [← mul_sum, sum_chi_mul_chi, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

/-- Total Fourier mass of all fibres over all keys. -/
theorem sum_coeff_sq {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ) :
    ∑ s : σ, ∑ K : Finset (Fin N), coeff f K s ^ 2 = (2 : ℚ) ^ N * (2 : ℚ) ^ N := by
  have h : ∀ s : σ, ∑ K : Finset (Fin N), coeff f K s ^ 2
      = (2 : ℚ) ^ N * ∑ R : Str N, (if f R = s then (1 : ℚ) else 0) := by
    intro s
    have := parseval (fun R => if f R = s then (1 : ℚ) else 0)
    simp only [ite_mul, one_mul, zero_mul] at this
    rw [show (∑ K : Finset (Fin N), coeff f K s ^ 2)
        = ∑ K : Finset (Fin N), (∑ R : Str N, if f R = s then chi K R else 0) ^ 2 from rfl,
      this]
    congr 1
    refine sum_congr rfl (fun R _ => ?_)
    split_ifs <;> simp
  simp_rw [h, ← mul_sum]
  rw [sum_comm]
  simp [sum_ite_eq, card_str]

/-! ## Step 2 and the main theorem -/

theorem sum_abs_coeff_sq_le {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ) (k : ℕ) :
    (∑ K ∈ keys N k, ∑ s : σ, |coeff f K s|) ^ 2
      ≤ ((N.choose k : ℚ) * Fintype.card σ) * ((2 : ℚ) ^ N * (2 : ℚ) ^ N) := by
  rw [← sum_product']
  calc (∑ p ∈ keys N k ×ˢ (univ : Finset σ), |coeff f p.1 p.2|) ^ 2
      ≤ ((keys N k ×ˢ (univ : Finset σ)).card : ℚ) *
          ∑ p ∈ keys N k ×ˢ (univ : Finset σ), |coeff f p.1 p.2| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ ((N.choose k : ℚ) * Fintype.card σ) * ((2 : ℚ) ^ N * (2 : ℚ) ^ N) := by
        rw [card_product, card_keys, card_univ]
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_product, ← sum_coeff_sq f, sum_comm]
        simp_rw [sq_abs]
        refine sum_le_sum (fun s _ => ?_)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sq_nonneg _)

/-- **Main theorem (statistical BSM bound).** For every storage function
`f` into a finite state space `σ`, every distinguisher `D`, and every key
size `k ≤ N`,

    advantage² ≤ card σ / C(N, k).
-/
theorem advantage_sq_le {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) (hk : k ≤ N) :
    advantage f D k ^ 2 ≤ (Fintype.card σ : ℚ) / (N.choose k : ℚ) := by
  have hM : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have h2 : (0 : ℚ) < 2 ^ N := by positivity
  have hnum : |∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s|
      ≤ ∑ K ∈ keys N k, ∑ s : σ, |coeff f K s| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun K _ => ?_))
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun s _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_delta_le D s K)
  have hsq : (∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s) ^ 2
      ≤ ((N.choose k : ℚ) * Fintype.card σ) * ((2 : ℚ) ^ N * (2 : ℚ) ^ N) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hnum 2).trans (sum_abs_coeff_sq_le f k)
  rw [advantage_eq, div_pow, div_le_div_iff₀ (by positivity) hM]
  calc (∑ K ∈ keys N k, ∑ s : σ, delta D s K * coeff f K s) ^ 2 * (N.choose k : ℚ)
      ≤ ((N.choose k : ℚ) * Fintype.card σ) * ((2 : ℚ) ^ N * (2 : ℚ) ^ N) * (N.choose k : ℚ) :=
        mul_le_mul_of_nonneg_right hsq hM.le
    _ = (Fintype.card σ : ℚ) * ((2 : ℚ) ^ N * (N.choose k : ℚ)) ^ 2 := by ring

/-- Exponent form: with at most `2^s` storage states and `2^(s + 2t) ≤ C(N,k)`,
the squared advantage is at most `4^{-t}`, so the advantage is at most `2^{-t}`. -/
theorem advantage_sq_le_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → Finset (Fin N) → Bool → Bool) (k s t : ℕ) (hk : k ≤ N)
    (hσ : Fintype.card σ ≤ 2 ^ s) (hC : 2 ^ (s + 2 * t) ≤ N.choose k) :
    advantage f D k ^ 2 ≤ 1 / 4 ^ t := by
  have hM : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  refine (advantage_sq_le f D k hk).trans ?_
  rw [div_le_div_iff₀ hM (by positivity), one_mul]
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ s := by exact_mod_cast hσ
  have hC' : ((2 : ℚ) ^ (s + 2 * t)) ≤ N.choose k := by exact_mod_cast hC
  calc (Fintype.card σ : ℚ) * 4 ^ t ≤ 2 ^ s * 4 ^ t :=
        mul_le_mul_of_nonneg_right hσ' (by positivity)
    _ = 2 ^ (s + 2 * t) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ N.choose k := hC'

/-! ## Regression test: the full-subset key is broken by one stored bit -/

/-- The adversary stores the parity of the whole broadcast (one bit). -/
def parityAdversary (N : ℕ) : Str N → Bool := fun R => pad univ R

/-- It XORs the stored parity into the ciphertext. -/
def parityDistinguisher (N : ℕ) : Bool → Finset (Fin N) → Bool → Bool := fun s _ c => xor s c

/-- With `k = N` the only key is the full set, and the one-bit adversary
recovers the message perfectly: advantage `1`. Any bound must therefore
depend on `C(N,k)` and not only on the storage fraction. -/
theorem full_key_breaks (N : ℕ) :
    advantage (parityAdversary N) (parityDistinguisher N) N = 1 := by
  have hkeys : keys N N = {univ} := by
    have := powersetCard_self (univ : Finset (Fin N))
    rwa [card_univ, Fintype.card_fin] at this
  have hrec : ∀ m : Bool, ∀ R : Str N,
      parityDistinguisher N (parityAdversary N R) univ (xor m (pad univ R)) = m := by
    intro m R
    unfold parityDistinguisher parityAdversary
    cases m <;> cases pad univ R <;> rfl
  unfold advantage prob
  rw [hkeys, Nat.choose_self]
  simp only [sum_singleton, hrec]
  simp [ind, card_str]

end PSIC.BoundedStorageStat
