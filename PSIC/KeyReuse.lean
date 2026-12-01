import PSIC.StratifiedKey

/-!
# Bounded key reuse across fresh broadcasts

One secret key is used for `T` rounds. In round `t`:

1. a fresh uniform broadcast `R_t` passes. The adversary updates its
   bounded memory, `st_t = f(st_{t-1}, transcript so far, R_t)`. It
   **adapts** to every earlier public seed and ciphertext;
2. a fresh uniform **public seed** `z_t` is drawn after storage;
3. the ciphertext `c_t = m_t ⊕ Ext(K, z_t, R_t)` is published.

After the last storage commitment the secret key `K` is disclosed. The
distinguisher sees the final memory, the whole transcript
`(z_1, c_1), …, (z_T, c_T)` and `K`. Known plaintext is covered: the messages
are fixed and may be known to the adversary. **Not covered yet:** messages
chosen adaptively after seeing earlier ciphertexts (chosen-plaintext
reuse). The memory carried between rounds is bounded (`|σ|` states); the
public transcript is given to the adversary for free.

**Theorem** (`reuse_advantage_le`). If `Ext` is a strong extractor against
`[0,1]`-valued tests (`ExtractsQ Ext τ ε`) and memory states number `|σ|`, then
for any two message sequences of length `T`,

    |Pr[D = 1 | m⃗] − Pr[D = 1 | m⃗']| ≤ 2 T (ε + |σ| τ / 2^N).

For the stratified extractor of `PSIC.StratifiedKey` (200-bit key, 256-bit
pads, 50,000 stored bits, million-bit broadcasts) this is **`T · 2^{-128}`**
(`stratified_reuse`). At `T = 2^20` rounds it is `2^{-108}`.

**Proof.** Hybrids `H_j`: the first `j` pads are replaced by independent
uniform pads. In `H_j`, the first `j` rounds are independent of the key, so
they can be fixed and averaged outside. Round `j+1` is then a one-round
game whose storage function, `R ↦ f(st, tr, R)`, does not depend on the key.
Its test is the expected value of the rest of the game, in which the
distinguisher knows `K` and simulates the later rounds itself. That test is
`[0,1]`-valued rather than Boolean, which is why `ExtractsQ` is needed. Each
step costs `ε + |σ| τ / 2^N` (`one_round`). In `H_T` all ciphertexts are
uniform and independent of the messages.

Replacing the first pad first matters. In the real game the first transcript
is correlated with the reused key, so the second round's storage function
would depend on the key and the one-round theorem would not apply.
-/

namespace PSIC.KeyReuse

open Finset
open PSIC.BoundedStorageStat (Str ind card_str)
open PSIC.KeyExpansion (fibreOf xorVec sum_xor_shift realAvgQ idealAvgQ ExtractsQ)

variable {N : ℕ} {κ Z : Type*} [Fintype κ] [Fintype Z] [Nonempty κ] [Nonempty Z] {ℓ : ℕ}

theorem ind_nonneg' (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]
theorem ind_le_one' (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

/-! ## One round against `[0,1]`-valued, state-dependent tests -/

section OneRound

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Real world: the pad is `Ext k z R`. -/
def probQ (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (f : Str N → σ)
    (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) : ℚ :=
  (∑ R : Str N, ∑ k : κ, ∑ z : Z, g (f R) k z (Ext k z R)) /
    ((2 : ℚ) ^ N * Fintype.card κ * Fintype.card Z)

/-- Ideal world: the pad is uniform. -/
def idealQ (f : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) : ℚ :=
  (∑ R : Str N, ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g (f R) k z u) /
    ((2 : ℚ) ^ N * Fintype.card κ * Fintype.card Z * 2 ^ ℓ)

def realS (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (f : Str N → σ)
    (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) (s : σ) : ℚ :=
  ∑ R ∈ fibreOf f s, ∑ k : κ, ∑ z : Z, g s k z (Ext k z R)

def idealS (f : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) (s : σ) : ℚ :=
  ((fibreOf f s).card : ℚ) * (∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g s k z u) / 2 ^ ℓ

theorem per_state_le (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (f : Str N → σ)
    (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) (hg : ∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1)
    (s : σ) (τ : ℕ) (ε : ℚ) (hExt : ExtractsQ Ext τ ε) :
    |realS Ext f g s - idealS f g s|
      ≤ (if τ ≤ (fibreOf f s).card then ε else 1) *
          (((fibreOf f s).card : ℚ) * Fintype.card κ * Fintype.card Z) := by
  set A := fibreOf f s with hAdef
  have hcK : (0 : ℚ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcZ : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hcount : ∀ φ : κ → Z → ℚ, (∀ k z, 0 ≤ φ k z ∧ φ k z ≤ 1) →
      0 ≤ ∑ k : κ, ∑ z : Z, φ k z ∧ ∑ k : κ, ∑ z : Z, φ k z ≤ Fintype.card κ * Fintype.card Z := by
    intro φ hφ
    refine ⟨sum_nonneg (fun k _ => sum_nonneg (fun z _ => (hφ k z).1)), ?_⟩
    calc _ ≤ ∑ _k : κ, ∑ _z : Z, (1 : ℚ) :=
          sum_le_sum (fun k _ => sum_le_sum (fun z _ => (hφ k z).2))
      _ = _ := by simp [sum_const, card_univ]
  have hreal_b : 0 ≤ realS Ext f g s ∧ realS Ext f g s ≤ (A.card : ℚ) * Fintype.card κ * Fintype.card Z := by
    unfold realS
    refine ⟨sum_nonneg (fun R _ => (hcount _ (fun k z => hg s k z _)).1), ?_⟩
    calc _ ≤ ∑ _R ∈ A, (Fintype.card κ : ℚ) * Fintype.card Z :=
          sum_le_sum (fun R _ => (hcount _ (fun k z => hg s k z _)).2)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hideal_b : 0 ≤ idealS f g s ∧ idealS f g s ≤ (A.card : ℚ) * Fintype.card κ * Fintype.card Z := by
    unfold idealS
    have hu : ∀ k z, 0 ≤ ∑ u : Fin ℓ → Bool, g s k z u / 2 ^ ℓ ∧ ∑ u : Fin ℓ → Bool, g s k z u / 2 ^ ℓ ≤ 1 := by
      intro k z
      refine ⟨sum_nonneg (fun u _ => div_nonneg (hg s k z u).1 (by positivity)), ?_⟩
      calc _ ≤ ∑ _u : Fin ℓ → Bool, (1 : ℚ) / 2 ^ ℓ :=
            sum_le_sum (fun u _ => div_le_div_of_nonneg_right (hg s k z u).2 (by positivity))
        _ = 1 := by rw [sum_const, card_univ, Fintype.card_fun]; simp
    have e : ((A.card : ℚ) * ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g s k z u) / 2 ^ ℓ
        = (A.card : ℚ) * ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g s k z u / 2 ^ ℓ := by
      rw [mul_div_assoc, sum_div]; congr 1
      refine sum_congr rfl (fun k _ => ?_); rw [sum_div]
      refine sum_congr rfl (fun z _ => ?_); rw [sum_div]
    rw [e]
    obtain ⟨h0, h1⟩ := hcount _ hu
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h0, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  split_ifs with hτ
  · rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · have hA : A = ∅ := card_eq_zero.mp h0
      simp [realS, idealS, ← hAdef, hA]
    have hApos : (0 : ℚ) < A.card := by exact_mod_cast hpos
    have hden : (0 : ℚ) < (A.card : ℚ) * Fintype.card κ * Fintype.card Z := by positivity
    have hreal : realS Ext f g s = realAvgQ Ext A (g s) * ((A.card : ℚ) * Fintype.card κ * Fintype.card Z) := by
      unfold realS realAvgQ; rw [div_mul_cancel₀ _ hden.ne']
    have hideal : idealS f g s = idealAvgQ (g s) * ((A.card : ℚ) * Fintype.card κ * Fintype.card Z) := by
      unfold idealS idealAvgQ; field_simp; ring
    rw [hreal, hideal, ← sub_mul, abs_mul, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right (hExt A hτ hpos (g s) (hg s)) hden.le
  · rw [one_mul]
    exact abs_sub_le_of_nonneg_of_le hreal_b.1 hreal_b.2 hideal_b.1 hideal_b.2

/-- **One round, `[0,1]`-valued tests.** For every storage function `f` and
every `[0,1]`-valued test `g` of the stored state, key, seed and pad,
`|probQ − idealQ| ≤ ε + |σ| τ / 2^N`. -/
theorem one_round (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ : ℕ) (ε : ℚ) (hε0 : 0 ≤ ε)
    (hExt : ExtractsQ Ext τ ε) (f : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ)
    (hg : ∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) :
    |probQ Ext f g - idealQ f g| ≤ ε + (Fintype.card σ * τ : ℚ) / 2 ^ N := by
  have hcK : (0 : ℚ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcZ : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  set c : ℚ := (Fintype.card κ : ℚ) * Fintype.card Z with hc
  have hcpos : 0 < c := by positivity
  have hnum_real : ∑ R : Str N, ∑ k : κ, ∑ z : Z, g (f R) k z (Ext k z R) = ∑ s : σ, realS Ext f g s := by
    rw [← sum_fiberwise univ f]
    refine sum_congr rfl (fun s _ => sum_congr rfl (fun R hR => ?_))
    rw [(mem_filter.mp hR).2]
  have hnum_ideal : (∑ R : Str N, ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g (f R) k z u) / 2 ^ ℓ
      = ∑ s : σ, idealS f g s := by
    rw [← sum_fiberwise univ f, sum_div]
    refine sum_congr rfl (fun s _ => ?_)
    unfold idealS fibreOf
    rw [show (∑ R ∈ univ.filter (fun R => f R = s), ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g (f R) k z u)
        = ∑ _R ∈ univ.filter (fun R => f R = s), ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, g s k z u from
      sum_congr rfl (fun R hR => by rw [(mem_filter.mp hR).2]), sum_const, nsmul_eq_mul]
  have hdiff : probQ Ext f g - idealQ f g = (∑ s : σ, (realS Ext f g s - idealS f g s)) / (2 ^ N * c) := by
    unfold probQ idealQ
    rw [sum_sub_distrib, ← hnum_real, ← hnum_ideal]
    field_simp
    ring
  have htotal : ∑ s : σ, ((fibreOf f s).card : ℚ) = 2 ^ N := by
    have := sum_fiberwise univ f (fun _ => (1 : ℚ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    unfold fibreOf
    rw [this, card_univ, card_str]; push_cast; ring
  have hsmall : ∑ s : σ, (if τ ≤ (fibreOf f s).card then (0 : ℚ) else ((fibreOf f s).card : ℚ))
      ≤ (Fintype.card σ : ℚ) * τ := by
    calc _ ≤ ∑ _s : σ, (τ : ℚ) := sum_le_sum (fun s _ => by
          split_ifs with h
          · positivity
          · exact_mod_cast (not_le.mp h).le)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hpow hcpos), div_le_iff₀ (mul_pos hpow hcpos)]
  calc |∑ s : σ, (realS Ext f g s - idealS f g s)|
      ≤ ∑ s : σ, |realS Ext f g s - idealS f g s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : σ, (if τ ≤ (fibreOf f s).card then ε else 1) * (((fibreOf f s).card : ℚ) * c) := by
        refine sum_le_sum (fun s _ => ?_)
        have := per_state_le Ext f g hg s τ ε hExt
        rw [hc]; linarith [this, show ((fibreOf f s).card : ℚ) * Fintype.card κ * Fintype.card Z
          = ((fibreOf f s).card : ℚ) * (Fintype.card κ * Fintype.card Z) by ring]
    _ ≤ ∑ s : σ, (ε * ((fibreOf f s).card : ℚ) +
          (if τ ≤ (fibreOf f s).card then (0 : ℚ) else ((fibreOf f s).card : ℚ))) * c := by
        refine sum_le_sum (fun s _ => ?_)
        have hA0 : (0 : ℚ) ≤ (fibreOf f s).card := Nat.cast_nonneg _
        split_ifs with h
        · apply le_of_eq; ring
        · nlinarith [mul_nonneg (mul_nonneg hε0 hA0) hcpos.le]
    _ = (ε * ∑ s : σ, ((fibreOf f s).card : ℚ) +
          ∑ s : σ, (if τ ≤ (fibreOf f s).card then (0 : ℚ) else ((fibreOf f s).card : ℚ))) * c := by
        rw [← sum_mul, sum_add_distrib, mul_sum]
    _ ≤ (ε * 2 ^ N + (Fintype.card σ : ℚ) * τ) * c := by
        rw [htotal]
        exact mul_le_mul_of_nonneg_right (by linarith) hcpos.le
    _ = (ε + (Fintype.card σ * τ : ℚ) / 2 ^ N) * (2 ^ N * c) := by
        field_simp
        ring

end OneRound

/-! ## The `T`-round game -/

section Game

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
  (Ext : κ → Z → Str N → (Fin ℓ → Bool))
  (f : σ → List (Z × (Fin ℓ → Bool)) → Str N → σ)
  (D : σ → List (Z × (Fin ℓ → Bool)) → κ → Bool)

/-- Expected output of the distinguisher over the remaining rounds, for a
fixed key `k`, current memory `st` and public transcript `tr`. Each round is
`(message, ideal?)`: an ideal round uses a uniform pad. -/
def val (k : κ) : List ((Fin ℓ → Bool) × Bool) → σ → List (Z × (Fin ℓ → Bool)) → ℚ
  | [], st, tr => ind (D st tr k)
  | (m, false) :: rs, st, tr =>
      (∑ R : Str N, ∑ z : Z, val k rs (f st tr R) (tr ++ [(z, xorVec m (Ext k z R))])) /
        ((2 : ℚ) ^ N * Fintype.card Z)
  | (m, true) :: rs, st, tr =>
      (∑ R : Str N, ∑ z : Z, ∑ u : Fin ℓ → Bool, val k rs (f st tr R) (tr ++ [(z, xorVec m u)])) /
        ((2 : ℚ) ^ N * Fintype.card Z * 2 ^ ℓ)

/-- Probability that `D` outputs `true`, over a uniform key and all rounds,
from initial memory `st₀`. -/
def P (rs : List ((Fin ℓ → Bool) × Bool)) (st₀ : σ) : ℚ :=
  (∑ k : κ, val Ext f D k rs st₀ []) / Fintype.card κ

theorem sum2_bounds {α β : Type*} [Fintype α] [Fintype β] (φ : α → β → ℚ)
    (h : ∀ x y, 0 ≤ φ x y ∧ φ x y ≤ 1) :
    0 ≤ ∑ x, ∑ y, φ x y ∧ ∑ x, ∑ y, φ x y ≤ (Fintype.card α : ℚ) * Fintype.card β := by
  refine ⟨sum_nonneg (fun x _ => sum_nonneg (fun y _ => (h x y).1)), ?_⟩
  calc _ ≤ ∑ _x : α, ∑ _y : β, (1 : ℚ) := sum_le_sum (fun x _ => sum_le_sum (fun y _ => (h x y).2))
    _ = _ := by simp

theorem sum3_bounds {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (φ : α → β → γ → ℚ)
    (h : ∀ x y w, 0 ≤ φ x y w ∧ φ x y w ≤ 1) :
    0 ≤ ∑ x, ∑ y, ∑ w, φ x y w ∧
      ∑ x, ∑ y, ∑ w, φ x y w ≤ (Fintype.card α : ℚ) * Fintype.card β * Fintype.card γ := by
  refine ⟨sum_nonneg (fun x _ => sum_nonneg (fun y _ => sum_nonneg (fun w _ => (h x y w).1))), ?_⟩
  calc _ ≤ ∑ _x : α, ∑ _y : β, ∑ _w : γ, (1 : ℚ) :=
        sum_le_sum (fun x _ => sum_le_sum (fun y _ => sum_le_sum (fun w _ => (h x y w).2)))
    _ = _ := by simp; ring

theorem val_bounds (k : κ) :
    ∀ (rs : List ((Fin ℓ → Bool) × Bool)) (st : σ) (tr : List (Z × (Fin ℓ → Bool))),
      0 ≤ val Ext f D k rs st tr ∧ val Ext f D k rs st tr ≤ 1 := by
  intro rs
  induction rs with
  | nil => intro st tr; exact ⟨ind_nonneg' _, ind_le_one' _⟩
  | cons x rs ih =>
    obtain ⟨m, b⟩ := x
    intro st tr
    have hZ : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
    have hN : (0 : ℚ) < 2 ^ N := by positivity
    have hcN : (Fintype.card (Str N) : ℚ) = 2 ^ N := by rw [card_str]; push_cast; ring
    cases b with
    | false =>
      obtain ⟨h0, h1⟩ := sum2_bounds (fun (R : Str N) (z : Z) =>
        val Ext f D k rs (f st tr R) (tr ++ [(z, xorVec m (Ext k z R))])) (fun R z => ih _ _)
      rw [hcN] at h1
      have hden : (0 : ℚ) < 2 ^ N * Fintype.card Z := by positivity
      exact ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr h1⟩
    | true =>
      obtain ⟨h0, h1⟩ := sum3_bounds (fun (R : Str N) (z : Z) (u : Fin ℓ → Bool) =>
        val Ext f D k rs (f st tr R) (tr ++ [(z, xorVec m u)])) (fun R z u => ih _ _)
      have hcL : (Fintype.card (Fin ℓ → Bool) : ℚ) = 2 ^ ℓ := by simp [Fintype.card_fun]
      rw [hcN, hcL] at h1
      have hden : (0 : ℚ) < 2 ^ N * Fintype.card Z * 2 ^ ℓ := by positivity
      exact ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr h1⟩

/-- Averaging over the key commutes with a round whose pad is uniform. -/
theorem avg_key_ideal (m : Fin ℓ → Bool) (rs : List ((Fin ℓ → Bool) × Bool)) (st : σ)
    (tr : List (Z × (Fin ℓ → Bool))) :
    (∑ k : κ, val Ext f D k ((m, true) :: rs) st tr) / Fintype.card κ
      = (∑ R : Str N, ∑ z : Z, ∑ u : Fin ℓ → Bool,
          (∑ k : κ, val Ext f D k rs (f st tr R) (tr ++ [(z, xorVec m u)])) / Fintype.card κ) /
        ((2 : ℚ) ^ N * Fintype.card Z * 2 ^ ℓ) := by
  simp only [val]
  rw [← sum_div, div_div]
  simp_rw [← sum_div]
  rw [div_div]
  congr 1
  · rw [sum_comm]; refine sum_congr rfl (fun R _ => ?_)
    rw [sum_comm]; refine sum_congr rfl (fun z _ => ?_)
    rw [sum_comm]
  · ring

/-- Averaging over the key: the first real round as a one-round game. -/
theorem avg_key_real (m : Fin ℓ → Bool) (rs : List ((Fin ℓ → Bool) × Bool)) (st : σ)
    (tr : List (Z × (Fin ℓ → Bool))) :
    (∑ k : κ, val Ext f D k ((m, false) :: rs) st tr) / Fintype.card κ
      = probQ Ext (f st tr) (fun s k z v => val Ext f D k rs s (tr ++ [(z, xorVec m v)])) := by
  simp only [val, probQ]
  rw [← sum_div, div_div]
  congr 1
  · rw [sum_comm]
  · ring

theorem avg_key_ideal_one (m : Fin ℓ → Bool) (rs : List ((Fin ℓ → Bool) × Bool)) (st : σ)
    (tr : List (Z × (Fin ℓ → Bool))) :
    (∑ k : κ, val Ext f D k ((m, true) :: rs) st tr) / Fintype.card κ
      = idealQ (f st tr) (fun s k z v => val Ext f D k rs s (tr ++ [(z, xorVec m v)])) := by
  simp only [val, idealQ]
  rw [← sum_div, div_div]
  congr 1
  · rw [sum_comm]
  · ring

/-- **Hybrid step.** After any prefix of ideal rounds, replacing one real
round by an ideal one changes the probability by at most `ε₁`, the
one-round real-versus-ideal bound. -/
theorem step (ε₁ : ℚ)
    (hone : ∀ (F : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ),
      (∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) → |probQ Ext F g - idealQ F g| ≤ ε₁) :
    ∀ (pre : List (Fin ℓ → Bool)) (m : Fin ℓ → Bool) (post : List ((Fin ℓ → Bool) × Bool))
      (st : σ) (tr : List (Z × (Fin ℓ → Bool))),
      |(∑ k : κ, val Ext f D k (pre.map (·, true) ++ (m, false) :: post) st tr) / Fintype.card κ
        - (∑ k : κ, val Ext f D k (pre.map (·, true) ++ (m, true) :: post) st tr) / Fintype.card κ|
        ≤ ε₁ := by
  intro pre
  induction pre with
  | nil =>
    intro m post st tr
    simp only [List.map_nil, List.nil_append]
    rw [avg_key_real, avg_key_ideal_one]
    exact hone _ _ (fun s k z v => val_bounds Ext f D k post s _)
  | cons m' pre ih =>
    intro m post st tr
    simp only [List.map_cons, List.cons_append]
    rw [avg_key_ideal, avg_key_ideal, ← sub_div, ← sum_sub_distrib]
    have hden : (0 : ℚ) < (2 : ℚ) ^ N * Fintype.card Z * 2 ^ ℓ := by
      have : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
      positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _R : Str N, ∑ _z : Z, ∑ _u : Fin ℓ → Bool, ε₁ := by
          refine sum_le_sum (fun R _ => ?_)
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => ?_))
          rw [← sum_sub_distrib]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun u _ => ?_))
          exact ih m post _ _
      _ = ε₁ * ((2 : ℚ) ^ N * Fintype.card Z * 2 ^ ℓ) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          push_cast; ring

/-! ## Hybrids and the main theorem -/

/-- Hybrid `j`: the first `j` rounds are ideal, the rest real. -/
def hyb (ms : List (Fin ℓ → Bool)) (j : ℕ) : List ((Fin ℓ → Bool) × Bool) :=
  (ms.take j).map (·, true) ++ (ms.drop j).map (·, false)

theorem hyb_split (ms : List (Fin ℓ → Bool)) (j : ℕ) (hj : j < ms.length) :
    hyb ms j = (ms.take j).map (·, true) ++ (ms[j], false) :: (ms.drop (j + 1)).map (·, false) ∧
    hyb ms (j + 1) = (ms.take j).map (·, true) ++ (ms[j], true) :: (ms.drop (j + 1)).map (·, false) := by
  constructor
  · simp only [hyb]
    rw [List.drop_eq_getElem_cons hj, List.map_cons]
  · simp only [hyb]
    rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
      List.append_assoc]
    rfl

/-- All rounds real minus all rounds ideal: at most `T · ε₁`. -/
theorem real_sub_ideal_le (ε₁ : ℚ)
    (hone : ∀ (F : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ),
      (∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) → |probQ Ext F g - idealQ F g| ≤ ε₁)
    (ms : List (Fin ℓ → Bool)) (st₀ : σ) :
    |P Ext f D (ms.map (·, false)) st₀ - P Ext f D (ms.map (·, true)) st₀| ≤ ms.length * ε₁ := by
  have h0 : hyb ms 0 = ms.map (·, false) := by simp [hyb]
  have hT : hyb ms ms.length = ms.map (·, true) := by simp [hyb]
  rw [← h0, ← hT, ← sum_range_sub' (fun j => P Ext f D (hyb ms j) st₀)]
  calc _ ≤ ∑ j ∈ range ms.length, |P Ext f D (hyb ms j) st₀ - P Ext f D (hyb ms (j + 1)) st₀| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range ms.length, ε₁ := by
        refine sum_le_sum (fun j hj => ?_)
        obtain ⟨e1, e2⟩ := hyb_split ms j (mem_range.mp hj)
        unfold P
        rw [e1, e2]
        exact step Ext f D ε₁ hone _ _ _ _ _
    _ = ms.length * ε₁ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- In the all-ideal game the messages do not matter. -/
theorem val_ideal_indep (k : κ) :
    ∀ (ms ms' : List (Fin ℓ → Bool)), ms.length = ms'.length →
      ∀ (st : σ) (tr : List (Z × (Fin ℓ → Bool))),
        val Ext f D k (ms.map (·, true)) st tr = val Ext f D k (ms'.map (·, true)) st tr := by
  intro ms
  induction ms with
  | nil =>
    intro ms' hlen st tr
    have : ms' = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst this; rfl
  | cons m ms ih =>
    intro ms' hlen st tr
    obtain ⟨m', ms'', rfl⟩ : ∃ m' ms'', ms' = m' :: ms'' := by
      cases ms' with
      | nil => simp at hlen
      | cons a l => exact ⟨a, l, rfl⟩
    have hlen' : ms.length = ms''.length := by simpa using hlen
    simp only [List.map_cons, val]
    congr 1
    refine sum_congr rfl (fun R _ => sum_congr rfl (fun z _ => ?_))
    rw [sum_xor_shift m (fun u => val Ext f D k (ms.map (·, true)) (f st tr R) (tr ++ [(z, u)])),
      sum_xor_shift m' (fun u => val Ext f D k (ms''.map (·, true)) (f st tr R) (tr ++ [(z, u)]))]
    exact sum_congr rfl (fun u _ => ih ms'' hlen' _ _)

/-- **Bounded key reuse.** For any two message sequences of the same length
`T`: `|P(m⃗) − P(m⃗')| ≤ 2 T ε₁`, where `ε₁` bounds one round. -/
theorem reuse_advantage_le_of (ε₁ : ℚ)
    (hone : ∀ (F : Str N → σ) (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ),
      (∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) → |probQ Ext F g - idealQ F g| ≤ ε₁)
    (ms ms' : List (Fin ℓ → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |P Ext f D (ms.map (·, false)) st₀ - P Ext f D (ms'.map (·, false)) st₀|
      ≤ 2 * ms.length * ε₁ := by
  have h1 := real_sub_ideal_le Ext f D ε₁ hone ms st₀
  have h2 := real_sub_ideal_le Ext f D ε₁ hone ms' st₀
  have hid : P Ext f D (ms.map (·, true)) st₀ = P Ext f D (ms'.map (·, true)) st₀ := by
    unfold P; congr 1
    exact sum_congr rfl (fun k _ => val_ideal_indep Ext f D k ms ms' hlen st₀ [])
  rw [← hlen] at h2
  calc _ = |(P Ext f D (ms.map (·, false)) st₀ - P Ext f D (ms.map (·, true)) st₀)
          - (P Ext f D (ms'.map (·, false)) st₀ - P Ext f D (ms'.map (·, true)) st₀)| := by
        rw [hid]; ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 * ms.length * ε₁ := by linarith

/-- **Bounded key reuse from a strong extractor.**
`|P(m⃗) − P(m⃗')| ≤ 2 T (ε + |σ| τ / 2^N)`. -/
theorem reuse_advantage_le (τ : ℕ) (ε : ℚ) (hε0 : 0 ≤ ε) (hExt : ExtractsQ Ext τ ε)
    (ms ms' : List (Fin ℓ → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |P Ext f D (ms.map (·, false)) st₀ - P Ext f D (ms'.map (·, false)) st₀|
      ≤ 2 * ms.length * (ε + (Fintype.card σ * τ : ℚ) / 2 ^ N) :=
  reuse_advantage_le_of Ext f D _ (fun F g hg => one_round Ext τ ε hε0 hExt F g hg) ms ms' hlen st₀

end Game

/-! ## The stratified extractor: `T · 2^{-128}` -/

/-- Concrete reuse budget for a million broadcast bits, 50,000 bits of storage,
and extractor error `2^-130` on flat sources of size at least `2^949870`. -/
theorem reuse_at_five_percent {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Ext : κ → Z → Str 1000000 → (Fin ℓ → Bool))
    (hExt : ExtractsQ Ext (2 ^ 949870) (1 / 2 ^ 130))
    (hσ : Fintype.card σ ≤ 2 ^ 50000)
    (f : σ → List (Z × (Fin ℓ → Bool)) → Str 1000000 → σ)
    (D : σ → List (Z × (Fin ℓ → Bool)) → κ → Bool)
    (ms ms' : List (Fin ℓ → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |P Ext f D (ms.map (·, false)) st₀
        - P Ext f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 := by
  have h1 := reuse_advantage_le Ext f D (2 ^ 949870) (1 / 2 ^ 130) (by positivity)
    hExt ms ms' hlen st₀
  refine h1.trans ?_
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ 50000 := by exact_mod_cast hσ
  have hfrac : (Fintype.card σ * ((2 ^ 949870 : ℕ) : ℚ)) / (2 : ℚ) ^ 1000000 ≤ 1 / 2 ^ 130 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    have e : (2 : ℚ) ^ 50000 * 2 ^ 949870 * 2 ^ 130 = 2 ^ 1000000 := by
      rw [← pow_add, ← pow_add]
    calc (Fintype.card σ : ℚ) * 2 ^ 949870 * 2 ^ 130 ≤ 2 ^ 50000 * 2 ^ 949870 * 2 ^ 130 := by
          rw [mul_assoc, mul_assoc (2 ^ 50000 : ℚ)]
          exact mul_le_mul_of_nonneg_right hσ' (by positivity)
      _ = 2 ^ 1000000 := e
  have hT : (0 : ℚ) ≤ (ms.length : ℚ) := Nat.cast_nonneg _
  have hstep : 2 * (ms.length : ℚ) * (1 / 2 ^ 130 + (Fintype.card σ * ((2 ^ 949870 : ℕ) : ℚ)) / (2 : ℚ) ^ 1000000)
      ≤ 2 * (ms.length : ℚ) * (1 / 2 ^ 130 + 1 / 2 ^ 130) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hfrac _) (mul_nonneg (by norm_num) hT)
  refine hstep.trans (le_of_eq ?_)
  rw [show (2 : ℚ) ^ 130 = 2 ^ 128 * 4 by rw [show (130 : ℕ) = 128 + 2 by norm_num, pow_add]; norm_num]
  field_simp
  ring

/-- **Key reuse for the 200-bit stratified key.** With memory of at most
`2^50000` states carried between rounds (plus the public transcript), fresh
million-bit broadcasts and fresh public seeds each round, adaptive storage,
and the key disclosed at the end, any two sequences of `T` 256-bit messages
are distinguished with advantage at most `T · 2^{-128}`. -/
theorem stratified_reuse {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000)
    (f : σ → List (Str (40 * 768 + 256 - 1) × (Fin 256 → Bool)) → Str 1000000 → σ)
    (D : σ → List (Str (40 * 768 + 256 - 1) × (Fin 256 → Bool)) → (Fin 40 → Fin 32) → Bool)
    (ms ms' : List (Fin 256 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |P PSIC.StratifiedKey.Ext f D (ms.map (·, false)) st₀
        - P PSIC.StratifiedKey.Ext f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  reuse_at_five_percent PSIC.StratifiedKey.Ext PSIC.StratifiedKey.stratified_extractsQ hσ f D ms ms' hlen st₀

end PSIC.KeyReuse
