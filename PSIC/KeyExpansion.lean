import PSIC.BoundedStorageStat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Key expansion: reduction to locally computable extractors (Vadhan 2004)

**Goal.** Encrypt an `ℓ`-bit message with a secret key that is *shorter*
than `ℓ`. The honest parties read only a few positions of the broadcast,
chosen by the secret key, and stretch them with an extractor.

**Why the Fourier route alone cannot do this** (see `docs/KEY_EXPANSION.md`).
The L2 / XOR-lemma bound is `½ (Σ_{S≠0} E b_S²)^{1/2}`. If the pad of one
fixed key can be computed during storage, an adversary storing it forces
`E b_S² ≥ 2^{-|key|}` for every `S`, so certifying error `2^{-t}` needs
`|key| ≳ ℓ + 2t`. That is a limit of the proof technique. A public seed
chosen after storage escapes it. See `PSIC.StratifiedKey` for a mechanized
construction with a 200-bit key and a 256-bit pad.

## This file

* `card_small_fibres` (**leakage lemma**): if the adversary stores one of
  `|σ|` states, then at most `|σ| · τ` broadcasts lie in fibres of size
  below `τ`. With `τ = ε 2^N / |σ|`, except with probability `ε`, the
  broadcast conditioned on the stored state is uniform on a set of size
  `≥ ε 2^N / |σ|`. That is min-entropy `≥ N - s - log₂(1/ε)` for `s` stored
  bits.
* `Extracts` (**strong extractor for flat sources**): for every set `A` of
  broadcasts with `|A| ≥ τ` and every distinguisher, the output
  `Ext(κ, z, R)` for `R ∈ A` and uniform key `κ` and seed `z` is
  `ε`-indistinguishable from uniform, **given `κ` and `z`**. Fibres of a
  uniform broadcast are flat, so flat sources suffice here.
* `prob_sub_ideal_le` and `bsm_of_extractor` (**BSM from any such
  extractor**): in the game where the adversary stores `f R` and then sees
  the key, the seed and `msg ⊕ Ext(κ, z, R)`, every pair of messages has
  advantage `≤ 2 (|σ| τ / 2^N + ε)`.

The key `κ` must be secret during the broadcast. The seed `z` may be public
but must be chosen **after** the broadcast, independently of what was
stored. Both are revealed to the distinguisher here. Locality (the
extractor reads only positions chosen by `κ`) matters for honest
efficiency, not for this security argument.

**Remaining milestone:** a construction with a short key, i.e. an averaging
sampler and a sampling lemma (Nisan–Zuckerman / Vadhan), plus an extractor
on the sampled bits, proved to satisfy `Extracts`.
-/

namespace PSIC.KeyExpansion

open Finset
open PSIC.BoundedStorageStat (Str card_str ind)

variable {N : ℕ}

/-! ## Leakage lemma -/

/-- The fibre of `f` through `R`. -/
def fibreOf {σ : Type*} [DecidableEq σ] (f : Str N → σ) (s : σ) : Finset (Str N) :=
  univ.filter (fun R => f R = s)

/-- **Leakage lemma.** Broadcasts whose fibre has fewer than `τ` elements
number at most `card σ · τ`. -/
theorem card_small_fibres {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ) (τ : ℕ) :
    (univ.filter (fun R => (fibreOf f (f R)).card < τ)).card ≤ Fintype.card σ * τ := by
  have hsub : univ.filter (fun R => (fibreOf f (f R)).card < τ)
      ⊆ (univ.filter (fun s : σ => (fibreOf f s).card < τ)).biUnion (fibreOf f) := by
    intro R hR
    simp only [mem_filter, mem_univ, true_and] at hR
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨f R, hR, by simp [fibreOf]⟩
  calc _ ≤ ((univ.filter (fun s : σ => (fibreOf f s).card < τ)).biUnion (fibreOf f)).card :=
        card_le_card hsub
    _ ≤ ∑ s ∈ univ.filter (fun s : σ => (fibreOf f s).card < τ), (fibreOf f s).card :=
        card_biUnion_le
    _ ≤ ∑ _s ∈ univ.filter (fun s : σ => (fibreOf f s).card < τ), τ :=
        sum_le_sum (fun s hs => (mem_filter.mp hs).2.le)
    _ ≤ Fintype.card σ * τ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_univ _)

/-! ## Strong extractors for flat sources -/

variable {κ Z : Type*} [Fintype κ] [Fintype Z] [Nonempty κ] [Nonempty Z] {ℓ : ℕ}

/-- XOR of a message with a pad. -/
def xorVec (a b : Fin ℓ → Bool) : Fin ℓ → Bool := fun j => xor (a j) (b j)

/-- Average of a distinguisher on extractor output over a flat source `A`. -/
def realAvg (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (A : Finset (Str N))
    (D : κ → Z → (Fin ℓ → Bool) → Bool) : ℚ :=
  (∑ R ∈ A, ∑ k : κ, ∑ z : Z, ind (D k z (Ext k z R))) /
    ((A.card : ℚ) * Fintype.card κ * Fintype.card Z)

/-- Average of a distinguisher on a uniform pad. -/
def idealAvg (D : κ → Z → (Fin ℓ → Bool) → Bool) : ℚ :=
  (∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D k z u)) /
    ((Fintype.card κ : ℚ) * Fintype.card Z * 2 ^ ℓ)

/-- `Ext` is a strong `(τ, ε)`-extractor for flat sources: every source of at
least `τ` broadcasts yields output `ε`-close to uniform, given key and seed. -/
def Extracts (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ : ℕ) (ε : ℚ) : Prop :=
  ∀ (A : Finset (Str N)), τ ≤ A.card → 0 < A.card →
    ∀ D : κ → Z → (Fin ℓ → Bool) → Bool, |realAvg Ext A D - idealAvg D| ≤ ε

/-- Average of a `[0,1]`-valued test on extractor output over a flat source. -/
def realAvgQ (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (A : Finset (Str N))
    (d : κ → Z → (Fin ℓ → Bool) → ℚ) : ℚ :=
  (∑ R ∈ A, ∑ k : κ, ∑ z : Z, d k z (Ext k z R)) /
    ((A.card : ℚ) * Fintype.card κ * Fintype.card Z)

/-- Average of a `[0,1]`-valued test on a uniform pad. -/
def idealAvgQ (d : κ → Z → (Fin ℓ → Bool) → ℚ) : ℚ :=
  (∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, d k z u) /
    ((Fintype.card κ : ℚ) * Fintype.card Z * 2 ^ ℓ)

/-- Strong extraction against `[0,1]`-valued tests (convex combinations of
distinguishers). Needed when a distinguisher averages over simulated future
rounds, as in `PSIC.KeyReuse`. -/
def ExtractsQ (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ : ℕ) (ε : ℚ) : Prop :=
  ∀ (A : Finset (Str N)), τ ≤ A.card → 0 < A.card →
    ∀ d : κ → Z → (Fin ℓ → Bool) → ℚ, (∀ k z v, 0 ≤ d k z v ∧ d k z v ≤ 1) →
      |realAvgQ Ext A d - idealAvgQ d| ≤ ε

theorem ind_nonneg₀ (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]
theorem ind_le_one₀ (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]

/-- `[0,1]`-valued extraction implies extraction against Boolean
distinguishers. -/
theorem ExtractsQ.extracts {Ext : κ → Z → Str N → (Fin ℓ → Bool)} {τ : ℕ} {ε : ℚ}
    (h : ExtractsQ Ext τ ε) : Extracts Ext τ ε := by
  intro A hτ hA D
  have := h A hτ hA (fun k z v => ind (D k z v)) (fun k z v =>
    ⟨ind_nonneg₀ _, ind_le_one₀ _⟩)
  exact this

/-! ## The BSM game -/

/-- Probability that `D` outputs `true` when message `msg` is encrypted with
pad `Ext(κ, z, R)`. The adversary stored `f R` and sees `κ`, `z`, ciphertext. -/
def prob {σ : Type*} (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (f : Str N → σ)
    (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) : ℚ :=
  (∑ R : Str N, ∑ k : κ, ∑ z : Z, ind (D (f R) k z (xorVec msg (Ext k z R)))) /
    ((2 : ℚ) ^ N * Fintype.card κ * Fintype.card Z)

/-- The ideal world: the pad is uniform, so the message is perfectly hidden. -/
def ideal {σ : Type*} (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) : ℚ :=
  (∑ R : Str N, ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D (f R) k z u)) /
    ((2 : ℚ) ^ N * Fintype.card κ * Fintype.card Z * 2 ^ ℓ)

theorem xorVec_invol (a b : Fin ℓ → Bool) : xorVec a (xorVec a b) = b := by
  funext j; simp [xorVec]

/-- Shifting a uniform pad by a fixed message does not change averages. -/
theorem sum_xor_shift (msg : Fin ℓ → Bool) (φ : (Fin ℓ → Bool) → ℚ) :
    ∑ u : Fin ℓ → Bool, φ (xorVec msg u) = ∑ u : Fin ℓ → Bool, φ u :=
  Fintype.sum_equiv ⟨xorVec msg, xorVec msg, xorVec_invol msg, xorVec_invol msg⟩ _ _
    (fun _ => rfl)

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]
theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

/-- Per-state real and ideal sums (unnormalized). -/
def realS {σ : Type*} [DecidableEq σ] (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (f : Str N → σ)
    (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) (s : σ) : ℚ :=
  ∑ R ∈ fibreOf f s, ∑ k : κ, ∑ z : Z, ind (D s k z (xorVec msg (Ext k z R)))

def idealS {σ : Type*} [DecidableEq σ] (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool)
    (s : σ) : ℚ :=
  ((fibreOf f s).card : ℚ) * (∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D s k z u)) / 2 ^ ℓ

omit [Nonempty κ] [Nonempty Z] in
theorem realS_bounds {σ : Type*} [DecidableEq σ] (Ext : κ → Z → Str N → (Fin ℓ → Bool))
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) (s : σ) :
    0 ≤ realS Ext f D msg s ∧
      realS Ext f D msg s ≤ ((fibreOf f s).card : ℚ) * Fintype.card κ * Fintype.card Z := by
  unfold realS
  refine ⟨sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ind_nonneg _))), ?_⟩
  calc _ ≤ ∑ _R ∈ fibreOf f s, ∑ _k : κ, ∑ _z : Z, (1 : ℚ) :=
        sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => ind_le_one _)))
    _ = _ := by simp [sum_const, card_univ]; ring

omit [Nonempty κ] [Nonempty Z] in
theorem idealS_bounds {σ : Type*} [DecidableEq σ] (f : Str N → σ)
    (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (s : σ) :
    0 ≤ idealS f D s ∧ idealS f D s ≤ ((fibreOf f s).card : ℚ) * Fintype.card κ * Fintype.card Z := by
  unfold idealS
  have h0 : (0 : ℚ) ≤ ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D s k z u) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ind_nonneg _)))
  have h1 : ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D s k z u)
      ≤ (Fintype.card κ : ℚ) * Fintype.card Z * 2 ^ ℓ := by
    calc _ ≤ ∑ _k : κ, ∑ _z : Z, ∑ _u : Fin ℓ → Bool, (1 : ℚ) :=
          sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => ind_le_one _)))
      _ = _ := by simp [sum_const, card_univ, Fintype.card_fun]; ring
  have h2 : (0 : ℚ) < 2 ^ ℓ := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h2]
  calc ((fibreOf f s).card : ℚ) * _ ≤ ((fibreOf f s).card : ℚ) * ((Fintype.card κ : ℚ) * Fintype.card Z * 2 ^ ℓ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Per-state bound: a fibre with at least `τ` elements contributes error at
most `ε · |fibre| |κ| |Z|`. Any fibre contributes at most `|fibre| |κ| |Z|`. -/
theorem per_state_le {σ : Type*} [DecidableEq σ] (Ext : κ → Z → Str N → (Fin ℓ → Bool))
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) (s : σ)
    (τ : ℕ) (ε : ℚ) (hExt : Extracts Ext τ ε) :
    |realS Ext f D msg s - idealS f D s|
      ≤ (if τ ≤ (fibreOf f s).card then ε else 1) *
          (((fibreOf f s).card : ℚ) * Fintype.card κ * Fintype.card Z) := by
  set A := fibreOf f s with hAdef
  have hcK : (0 : ℚ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcZ : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  split_ifs with hτ
  · rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · have hA : A = ∅ := card_eq_zero.mp h0
      simp [realS, idealS, ← hAdef, hA]
    set D' : κ → Z → (Fin ℓ → Bool) → Bool := fun k z y => D s k z (xorVec msg y)
    have hApos : (0 : ℚ) < A.card := by exact_mod_cast hpos
    have hden : (0 : ℚ) < (A.card : ℚ) * Fintype.card κ * Fintype.card Z := by positivity
    have hreal : realS Ext f D msg s
        = realAvg Ext A D' * ((A.card : ℚ) * Fintype.card κ * Fintype.card Z) := by
      unfold realS realAvg
      rw [div_mul_cancel₀ _ hden.ne']
    have hideal : idealS f D s
        = idealAvg D' * ((A.card : ℚ) * Fintype.card κ * Fintype.card Z) := by
      unfold idealS idealAvg
      have : ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D' k z u)
          = ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D s k z u) := by
        refine sum_congr rfl (fun k _ => sum_congr rfl (fun z _ => ?_))
        exact sum_xor_shift msg (fun u => ind (D s k z u))
      rw [this]
      field_simp
      ring
    rw [hreal, hideal, ← sub_mul, abs_mul, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right (hExt A hτ hpos D') hden.le
  · obtain ⟨r0, r1⟩ := realS_bounds Ext f D msg s
    obtain ⟨i0, i1⟩ := idealS_bounds f D s
    rw [one_mul]
    exact abs_sub_le_of_nonneg_of_le r0 r1 i0 i1

omit [Nonempty κ] [Nonempty Z] in
theorem num_real_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (Ext : κ → Z → Str N → (Fin ℓ → Bool))
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) :
    ∑ R : Str N, ∑ k : κ, ∑ z : Z, ind (D (f R) k z (xorVec msg (Ext k z R)))
      = ∑ s : σ, realS Ext f D msg s := by
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun R hR => ?_))
  have : f R = s := (mem_filter.mp hR).2
  rw [this]

omit [Nonempty κ] [Nonempty Z] in
theorem num_ideal_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (f : Str N → σ)
    (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) :
    (∑ R : Str N, ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool, ind (D (f R) k z u)) / 2 ^ ℓ
      = ∑ s : σ, idealS f D s := by
  rw [← sum_fiberwise univ f, sum_div]
  refine sum_congr rfl (fun s _ => ?_)
  unfold idealS fibreOf
  rw [show (∑ R ∈ univ.filter (fun R => f R = s), ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool,
      ind (D (f R) k z u))
      = ∑ _R ∈ univ.filter (fun R => f R = s), ∑ k : κ, ∑ z : Z, ∑ u : Fin ℓ → Bool,
      ind (D s k z u) from
    sum_congr rfl (fun R hR => by rw [(mem_filter.mp hR).2]), sum_const, nsmul_eq_mul]

/-- **Real vs ideal.** If `Ext` is a strong `(τ, ε)`-extractor for flat
sources, then for every storage function `f` and distinguisher `D`,
`|prob msg - ideal| ≤ ε + |σ| τ / 2^N`. -/
theorem prob_sub_ideal_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ : ℕ) (ε : ℚ) (hε0 : 0 ≤ ε) (hExt : Extracts Ext τ ε)
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (msg : Fin ℓ → Bool) :
    |prob Ext f D msg - ideal f D| ≤ ε + (Fintype.card σ * τ : ℚ) / 2 ^ N := by
  have hcK : (0 : ℚ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcZ : (0 : ℚ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  set c : ℚ := (Fintype.card κ : ℚ) * Fintype.card Z with hc
  have hcpos : 0 < c := by positivity
  have hdiff : prob Ext f D msg - ideal f D
      = (∑ s : σ, (realS Ext f D msg s - idealS f D s)) / (2 ^ N * c) := by
    unfold prob ideal
    rw [sum_sub_distrib, ← num_real_eq, ← num_ideal_eq]
    field_simp
    ring
  -- total size of small fibres
  have hsmall : ∑ s : σ, (if τ ≤ (fibreOf f s).card then (0 : ℚ) else ((fibreOf f s).card : ℚ))
      ≤ (Fintype.card σ : ℚ) * τ := by
    calc _ ≤ ∑ _s : σ, (τ : ℚ) := sum_le_sum (fun s _ => by
          split_ifs with h
          · positivity
          · exact_mod_cast (not_le.mp h).le)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have htotal : ∑ s : σ, ((fibreOf f s).card : ℚ) = 2 ^ N := by
    have := sum_fiberwise univ f (fun _ => (1 : ℚ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    unfold fibreOf
    rw [this, card_univ, card_str]; push_cast; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hpow hcpos), div_le_iff₀ (mul_pos hpow hcpos)]
  calc |∑ s : σ, (realS Ext f D msg s - idealS f D s)|
      ≤ ∑ s : σ, |realS Ext f D msg s - idealS f D s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : σ, (if τ ≤ (fibreOf f s).card then ε else 1) * (((fibreOf f s).card : ℚ) * c) := by
        refine sum_le_sum (fun s _ => ?_)
        have := per_state_le Ext f D msg s τ ε hExt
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

/-- **BSM from any strong extractor.** Every pair of messages is
distinguished with advantage at most `2 (ε + |σ| τ / 2^N)`. -/
theorem bsm_of_extractor {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ : ℕ) (ε : ℚ) (hε0 : 0 ≤ ε) (hExt : Extracts Ext τ ε)
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (m₀ m₁ : Fin ℓ → Bool) :
    |prob Ext f D m₁ - prob Ext f D m₀| ≤ 2 * (ε + (Fintype.card σ * τ : ℚ) / 2 ^ N) := by
  have h1 := prob_sub_ideal_le Ext τ ε hε0 hExt f D m₁
  have h0 := prob_sub_ideal_le Ext τ ε hε0 hExt f D m₀
  calc |prob Ext f D m₁ - prob Ext f D m₀|
      = |(prob Ext f D m₁ - ideal f D) - (prob Ext f D m₀ - ideal f D)| := by ring_nf
    _ ≤ |prob Ext f D m₁ - ideal f D| + |prob Ext f D m₀ - ideal f D| := abs_sub _ _
    _ ≤ 2 * (ε + (Fintype.card σ * τ : ℚ) / 2 ^ N) := by linarith

/-- Parameter form: with `|σ| ≤ 2^s` and `τ · 2^{s} ≤ δ · 2^N` (the extractor
needs min-entropy `log₂ τ ≤ N - s - log₂(1/δ)`), advantage `≤ 2 (ε + δ)`. -/
theorem bsm_of_extractor_params {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Ext : κ → Z → Str N → (Fin ℓ → Bool)) (τ s : ℕ) (ε δ : ℚ) (hε0 : 0 ≤ ε)
    (hExt : Extracts Ext τ ε) (hσ : Fintype.card σ ≤ 2 ^ s) (hτ : (τ : ℚ) * 2 ^ s ≤ δ * 2 ^ N)
    (f : Str N → σ) (D : σ → κ → Z → (Fin ℓ → Bool) → Bool) (m₀ m₁ : Fin ℓ → Bool) :
    |prob Ext f D m₁ - prob Ext f D m₀| ≤ 2 * (ε + δ) := by
  refine (bsm_of_extractor Ext τ ε hε0 hExt f D m₀ m₁).trans ?_
  have hpow : (0 : ℚ) < 2 ^ N := by positivity
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ s := by exact_mod_cast hσ
  have : (Fintype.card σ * τ : ℚ) / 2 ^ N ≤ δ := by
    rw [div_le_iff₀ hpow]
    calc (Fintype.card σ * τ : ℚ) ≤ 2 ^ s * τ :=
          mul_le_mul_of_nonneg_right hσ' (Nat.cast_nonneg _)
      _ = τ * 2 ^ s := by ring
      _ ≤ δ * 2 ^ N := hτ
  linarith

end PSIC.KeyExpansion
