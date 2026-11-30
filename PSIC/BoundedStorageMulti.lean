import PSIC.Hypercontractivity
import Mathlib.Data.Fintype.Pi

/-!
# Multi-bit bounded-storage encryption

**Scheme.** To encrypt an `ℓ`-bit message `msg : Fin ℓ → Bool`, draw `ℓ`
independent uniform `k`-subset keys `K₁, …, K_ℓ` and send
`c_j = msg_j ⊕ pad(K_j, R)`, all from the **same** broadcast `R`.

**Game.** The adversary commits to `f R` with an arbitrary `f`. Then all `ℓ`
keys are drawn and disclosed, and an arbitrary distinguisher sees
`(f R, K⃗, c⃗)`. `multiAdvantage f D k m₀ m₁` is the difference in the
probability of outputting `true` between messages `m₁` and `m₀`.

**Results.**

* `step_eq`: changing one message bit `i` changes the output probability by
  an average, over the other keys, of **one-bit** advantages. The one-bit
  adversary has fixed the other keys `K'` in advance and stores
  `(f R, (pad(K'_j, R))_j)`, i.e. `ℓ` extra bits.
* `multiAdvantage_le`: if every one-bit advantage with state space
  `σ × (Fin ℓ → Bool)` is at most `ε`, then `|multiAdvantage| ≤ ℓ · ε`
  (hybrid argument).
* `multiAdvantage_le_of_params` (**multi-bit BSM theorem**): with at most
  `2^s` storage states, if `(2m-1)^{mk} · 2^{s + ℓ + 2mt} ≤ C(N,k)^m` for some
  `m ≥ 1`, then `|multiAdvantage| ≤ ℓ · 2^{-t}` for every pair of messages.

The price of the hybrid argument is `ℓ` extra bits of storage in the
condition and a factor `ℓ` in the advantage. Both are mild: target
`t + log₂ ℓ` for the per-bit bound. The key length is `ℓ · k` positions. A
shorter key, one subset reused through a local extractor (Vadhan 2004),
is a separate, later step.
-/

namespace PSIC.BoundedStorageMulti

open Finset
open PSIC.BoundedStorageStat (Str keys card_keys pad ind prob advantage)

variable {N : ℕ}

/-- All key vectors: one `k`-subset per message bit. -/
def keyVecs (N k ℓ : ℕ) : Finset (Fin ℓ → Finset (Fin N)) :=
  Fintype.piFinset (fun _ => keys N k)

theorem card_keyVecs (N k ℓ : ℕ) : (keyVecs N k ℓ).card = (N.choose k) ^ ℓ := by
  simp [keyVecs, Fintype.card_piFinset, card_keys]

/-- Ciphertext vector. -/
def encVec {ℓ : ℕ} (R : Str N) (K : Fin ℓ → Finset (Fin N)) (msg : Fin ℓ → Bool) : Fin ℓ → Bool :=
  fun j => xor (msg j) (pad (K j) R)

/-- Probability that `D` outputs `true` on message `msg`. -/
def multiProb {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (msg : Fin ℓ → Bool) : ℚ :=
  (∑ K ∈ keyVecs N k ℓ, ∑ R : Str N, ind (D (f R) K (encVec R K msg))) /
    ((2 : ℚ) ^ N * ((N.choose k : ℚ) ^ ℓ))

/-- Distinguishing advantage between messages `m₀` and `m₁`. -/
def multiAdvantage {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (m₀ m₁ : Fin ℓ → Bool) : ℚ :=
  multiProb f D k m₁ - multiProb f D k m₀

/-! ## Re-indexing: isolating one key -/

/-- Summing over all key vectors equals averaging, over the "other keys"
`K'`, the sum over the `i`-th key. -/
theorem sum_update {ℓ k : ℕ} (i : Fin ℓ) (φ : (Fin ℓ → Finset (Fin N)) → ℚ) :
    ∑ K' ∈ keyVecs N k ℓ, ∑ K ∈ keys N k, φ (Function.update K' i K)
      = (N.choose k : ℚ) * ∑ K ∈ keyVecs N k ℓ, φ K := by
  have rhs : (N.choose k : ℚ) * ∑ K ∈ keyVecs N k ℓ, φ K
      = ∑ p ∈ keyVecs N k ℓ ×ˢ keys N k, φ p.1 := by
    rw [sum_product, mul_sum]
    refine sum_congr rfl (fun K _ => ?_)
    simp only [sum_const, card_keys, nsmul_eq_mul]
  rw [rhs, ← sum_product']
  have hmem : ∀ p ∈ keyVecs N k ℓ ×ˢ keys N k,
      (Function.update p.1 i p.2, p.1 i) ∈ keyVecs N k ℓ ×ˢ keys N k := by
    intro p hp
    simp only [mem_product, keyVecs, Fintype.mem_piFinset] at hp ⊢
    refine ⟨fun j => ?_, hp.1 i⟩
    rcases eq_or_ne j i with h | h
    · subst h; simp [hp.2]
    · simp [Function.update_of_ne h, hp.1 j]
  refine sum_nbij' (fun p => (Function.update p.1 i p.2, p.1 i))
    (fun p => (Function.update p.1 i p.2, p.1 i)) hmem hmem ?_ ?_ ?_
  · intro p _
    simp
  · intro p _
    simp
  · intro p _
    rfl

/-! ## One hybrid step is a one-bit game -/

/-- The one-bit adversary built from `f` and fixed other keys `K'`: it also
stores the pads of all keys in `K'`. -/
def stepAdv {σ : Type*} {ℓ : ℕ} (f : Str N → σ) (K' : Fin ℓ → Finset (Fin N)) :
    Str N → σ × (Fin ℓ → Bool) :=
  fun R => (f R, fun j => pad (K' j) R)

/-- The matching one-bit distinguisher for hybrid message `msg` at position `i`. -/
def stepDist {σ : Type*} {ℓ : ℕ}
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool)
    (K' : Fin ℓ → Finset (Fin N)) (msg : Fin ℓ → Bool) (i : Fin ℓ) :
    σ × (Fin ℓ → Bool) → Finset (Fin N) → Bool → Bool :=
  fun st K c => D st.1 (Function.update K' i K)
    (fun j => if j = i then c else xor (msg j) (st.2 j))

theorem encVec_update {ℓ : ℕ} (R : Str N) (K' : Fin ℓ → Finset (Fin N)) (K : Finset (Fin N))
    (msg : Fin ℓ → Bool) (i : Fin ℓ) (b : Bool) :
    encVec R (Function.update K' i K) (Function.update msg i b)
      = fun j => if j = i then xor b (pad K R) else xor (msg j) (pad (K' j) R) := by
  funext j
  unfold encVec
  rcases eq_or_ne j i with h | h
  · subst h; simp
  · simp [h, Function.update_of_ne h]

theorem multiProb_update {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (hk : k ≤ N)
    (msg : Fin ℓ → Bool) (i : Fin ℓ) (b : Bool) :
    multiProb f D k (Function.update msg i b)
      = (∑ K' ∈ keyVecs N k ℓ, prob (stepAdv f K') (stepDist D K' msg i) k b) /
          ((N.choose k : ℚ) ^ ℓ) := by
  have hpos : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold multiProb prob
  rw [← sum_div]
  -- inner sums agree after isolating key `i`
  have hinner : ∀ K' ∈ keyVecs N k ℓ,
      ∑ K ∈ keys N k, ∑ R : Str N, ind (stepDist D K' msg i (stepAdv f K' R) K (xor b (pad K R)))
        = ∑ K ∈ keys N k, ∑ R : Str N,
            ind (D (f R) (Function.update K' i K) (encVec R (Function.update K' i K)
              (Function.update msg i b))) := by
    intro K' _
    refine sum_congr rfl (fun K _ => sum_congr rfl (fun R _ => ?_))
    rw [encVec_update]
    rfl
  rw [sum_congr rfl hinner]
  rw [show (∑ K' ∈ keyVecs N k ℓ, ∑ K ∈ keys N k, ∑ R : Str N,
      ind (D (f R) (Function.update K' i K) (encVec R (Function.update K' i K)
        (Function.update msg i b))))
      = (N.choose k : ℚ) * ∑ K ∈ keyVecs N k ℓ, ∑ R : Str N,
          ind (D (f R) K (encVec R K (Function.update msg i b))) from
      sum_update i (fun K => ∑ R : Str N, ind (D (f R) K (encVec R K (Function.update msg i b))))]
  field_simp
  ring

/-- **One hybrid step.** Flipping bit `i` changes the output probability by
the average, over the other keys, of one-bit advantages. -/
theorem step_eq {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (hk : k ≤ N)
    (msg : Fin ℓ → Bool) (i : Fin ℓ) :
    multiProb f D k (Function.update msg i true) - multiProb f D k (Function.update msg i false)
      = (∑ K' ∈ keyVecs N k ℓ, advantage (stepAdv f K') (stepDist D K' msg i) k) /
          ((N.choose k : ℚ) ^ ℓ) := by
  rw [multiProb_update f D k hk, multiProb_update f D k hk, ← sub_div, ← sum_sub_distrib]
  rfl

theorem abs_step_le {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (hk : k ≤ N)
    (msg : Fin ℓ → Bool) (i : Fin ℓ) (ε : ℚ)
    (hε : ∀ (g : Str N → σ × (Fin ℓ → Bool)) (E : σ × (Fin ℓ → Bool) → Finset (Fin N) → Bool → Bool),
      |advantage g E k| ≤ ε) :
    |multiProb f D k (Function.update msg i true) - multiProb f D k (Function.update msg i false)|
      ≤ ε := by
  have hM : (0 : ℚ) < (N.choose k : ℚ) ^ ℓ := by
    have : (0 : ℚ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
    positivity
  rw [step_eq f D k hk, abs_div, abs_of_pos hM, div_le_iff₀ hM]
  calc |∑ K' ∈ keyVecs N k ℓ, advantage (stepAdv f K') (stepDist D K' msg i) k|
      ≤ ∑ K' ∈ keyVecs N k ℓ, |advantage (stepAdv f K') (stepDist D K' msg i) k| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _K' ∈ keyVecs N k ℓ, ε := sum_le_sum (fun K' _ => hε _ _)
    _ = ε * (N.choose k : ℚ) ^ ℓ := by
        rw [sum_const, card_keyVecs, nsmul_eq_mul]; push_cast; ring

/-! ## The hybrid argument -/

/-- Hybrid message: `m₁` on positions `< t`, `m₀` elsewhere. -/
def hybrid {ℓ : ℕ} (m₀ m₁ : Fin ℓ → Bool) (t : ℕ) : Fin ℓ → Bool :=
  fun j => if j.val < t then m₁ j else m₀ j

theorem hybrid_step {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (hk : k ≤ N)
    (m₀ m₁ : Fin ℓ → Bool) (ε : ℚ) (hε0 : 0 ≤ ε)
    (hε : ∀ (g : Str N → σ × (Fin ℓ → Bool)) (E : σ × (Fin ℓ → Bool) → Finset (Fin N) → Bool → Bool),
      |advantage g E k| ≤ ε)
    (t : ℕ) (ht : t < ℓ) :
    |multiProb f D k (hybrid m₀ m₁ (t + 1)) - multiProb f D k (hybrid m₀ m₁ t)| ≤ ε := by
  set i : Fin ℓ := ⟨t, ht⟩
  have h1 : hybrid m₀ m₁ (t + 1) = Function.update (hybrid m₀ m₁ t) i (m₁ i) := by
    funext j
    unfold hybrid
    rcases eq_or_ne j i with h | h
    · subst h; simp [i]
    · have hv : j.val ≠ t := fun hv => h (Fin.ext hv)
      rw [Function.update_of_ne h]
      by_cases hj : j.val < t
      · simp [hj, Nat.lt_succ_of_lt hj]
      · have : ¬ j.val < t + 1 := by omega
        simp [hj, this]
  have h0 : hybrid m₀ m₁ t = Function.update (hybrid m₀ m₁ t) i (m₀ i) := by
    funext j
    unfold hybrid
    rcases eq_or_ne j i with h | h
    · subst h; simp [i]
    · rw [Function.update_of_ne h]
  rw [h1]
  conv_lhs => rw [show multiProb f D k (hybrid m₀ m₁ t)
    = multiProb f D k (Function.update (hybrid m₀ m₁ t) i (m₀ i)) by rw [← h0]]
  have key := abs_step_le f D k hk (hybrid m₀ m₁ t) i ε hε
  cases hb₁ : m₁ i <;> cases hb₀ : m₀ i
  · simp [hε0]
  · rw [abs_sub_comm]; exact key
  · exact key
  · simp [hε0]

/-- **Hybrid bound.** If every one-bit advantage with `ℓ` extra stored bits is
at most `ε`, every pair of `ℓ`-bit messages is distinguished with advantage
at most `ℓ · ε`. -/
theorem multiAdvantage_le {σ : Type*} {ℓ : ℕ} (f : Str N → σ)
    (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool) (k : ℕ) (hk : k ≤ N)
    (m₀ m₁ : Fin ℓ → Bool) (ε : ℚ) (hε0 : 0 ≤ ε)
    (hε : ∀ (g : Str N → σ × (Fin ℓ → Bool)) (E : σ × (Fin ℓ → Bool) → Finset (Fin N) → Bool → Bool),
      |advantage g E k| ≤ ε) :
    |multiAdvantage f D k m₀ m₁| ≤ ℓ * ε := by
  have hend : hybrid m₀ m₁ ℓ = m₁ := by funext j; simp [hybrid, j.isLt]
  have hstart : hybrid m₀ m₁ 0 = m₀ := by funext j; simp [hybrid]
  have tele : multiAdvantage f D k m₀ m₁
      = ∑ t ∈ range ℓ, (multiProb f D k (hybrid m₀ m₁ (t + 1)) - multiProb f D k (hybrid m₀ m₁ t)) := by
    rw [sum_range_sub (fun t => multiProb f D k (hybrid m₀ m₁ t)), hend, hstart]
    rfl
  rw [tele]
  calc |∑ t ∈ range ℓ, (multiProb f D k (hybrid m₀ m₁ (t + 1)) - multiProb f D k (hybrid m₀ m₁ t))|
      ≤ ∑ t ∈ range ℓ, |multiProb f D k (hybrid m₀ m₁ (t + 1)) - multiProb f D k (hybrid m₀ m₁ t)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ range ℓ, ε :=
        sum_le_sum (fun t ht => hybrid_step f D k hk m₀ m₁ ε hε0 hε t (mem_range.mp ht))
    _ = ℓ * ε := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ## The multi-bit BSM theorem -/

/-- From the even-power bound to an absolute-value bound. -/
theorem abs_le_of_pow_le (x : ℚ) (m t : ℕ) (hm : 1 ≤ m) (h : x ^ (2 * m) ≤ 1 / 4 ^ (m * t)) :
    |x| ≤ 1 / 2 ^ t := by
  have h' : |x| ^ (2 * m) ≤ (1 / 2 ^ t) ^ (2 * m) := by
    rw [pow_mul, sq_abs, ← pow_mul]
    calc x ^ (2 * m) ≤ 1 / 4 ^ (m * t) := h
      _ = (1 / 2 ^ t) ^ (2 * m) := by
          rw [div_pow, one_pow, ← pow_mul, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 2; ring
  exact (pow_le_pow_iff_left₀ (abs_nonneg x) (by positivity) (by omega)).mp h'

/-- **Multi-bit BSM theorem.** For `ℓ`-bit messages with independent
`k`-subset keys, storage of at most `2^s` states, and
`(2m-1)^{mk} · 2^{s + ℓ + 2mt} ≤ C(N,k)^m` for some `m ≥ 1`: every
distinguisher has advantage at most `ℓ · 2^{-t}` on every pair of messages. -/
theorem multiAdvantage_le_of_params (m : ℕ) (hm : 1 ≤ m) {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ℓ : ℕ} (f : Str N → σ) (D : σ → (Fin ℓ → Finset (Fin N)) → (Fin ℓ → Bool) → Bool)
    (k s t : ℕ) (hk : k ≤ N) (hσ : Fintype.card σ ≤ 2 ^ s)
    (hP : (2 * m - 1) ^ (m * k) * 2 ^ (s + ℓ + 2 * m * t) ≤ (N.choose k) ^ m)
    (m₀ m₁ : Fin ℓ → Bool) :
    |multiAdvantage f D k m₀ m₁| ≤ ℓ * (1 / 2 ^ t) := by
  refine multiAdvantage_le f D k hk m₀ m₁ _ (by positivity) (fun g E => ?_)
  have hcard : Fintype.card (σ × (Fin ℓ → Bool)) ≤ 2 ^ (s + ℓ) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
    exact Nat.mul_le_mul_right _ hσ
  exact abs_le_of_pow_le _ m t hm
    (PSIC.Hypercontractivity.advantage_le_of_params m hm g E k (s + ℓ) t hk hcard hP)

end PSIC.BoundedStorageMulti
