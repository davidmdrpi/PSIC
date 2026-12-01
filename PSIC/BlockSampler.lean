import PSIC.LeftoverHash
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Block-sampler extractor: steps 1–3 of draft PR #2

This file formalizes the sampler part of the "sample then extract" argument
in `docs/STRATIFIED_EXTRACTOR.md` (draft PR #2). It is stated for general
parameters and instantiated at the PR's numbers in `PSIC.StratifiedKey`.

* **Prefix-tree counting** (`card_prefix_tree`): if at each position the
  allowed values, given the earlier ones, number at most `M β`, there are at
  most `∏ M β` sequences.
* **Step 1** (`card_many_heavy`): strings of a flat source with at least `m`
  heavy blocks are few.
* **Step 2** (`card_bad_keys`): for a string with few heavy blocks, few keys
  select fewer than two light blocks. Uses AM–GM (`amgm_prod`).
* **Step 3** (`card_two_light`): two prescribed light block values occur
  together with probability `≤ 2^{-2h}`, for arbitrarily dependent blocks.
-/

namespace PSIC.BlockSampler

open Finset

/-! ## Prefix-tree counting -/

/-- Counting sequences whose every entry lies in a set determined by the
earlier entries. -/
theorem card_prefix_tree {W : Type*} [Fintype W] [DecidableEq W] [Inhabited W] :
    ∀ (B : ℕ) (S : Fin B → (Fin B → W) → Finset W) (M : Fin B → ℕ),
      (∀ β w, (S β w).card ≤ M β) →
      (∀ β w w', (∀ γ, γ < β → w γ = w' γ) → S β w = S β w') →
      (univ.filter (fun w : Fin B → W => ∀ β, w β ∈ S β w)).card ≤ ∏ β, M β := by
  intro B
  induction B with
  | zero =>
    intro S M _ _
    rw [Fin.prod_univ_zero]
    calc _ ≤ (univ : Finset (Fin 0 → W)).card := card_le_univ _
      _ = 1 := by simp
  | succ B ih =>
    intro S M hM hpre
    set S0 : Finset W := S 0 (fun _ => default) with hS0
    have hS0eq : ∀ w, S 0 w = S0 := fun w => hpre 0 w _ (fun γ hγ => absurd hγ (Fin.not_lt_zero γ))
    have hsplit : (univ.filter (fun w : Fin (B + 1) → W => ∀ β, w β ∈ S β w)).card
        = ∑ w0 ∈ S0, (univ.filter (fun w' : Fin B → W =>
            ∀ β' : Fin B, w' β' ∈ S β'.succ (Fin.cons w0 w'))).card := by
      rw [card_filter]
      rw [← (Fin.consEquiv (fun _ : Fin (B + 1) => W)).sum_comp, Fintype.sum_prod_type]
      rw [← sum_filter_add_sum_filter_not univ (fun w0 => w0 ∈ S0)]
      have h0 : ∑ w0 ∈ univ.filter (fun w0 => ¬ w0 ∈ S0), ∑ w' : Fin B → W,
          (if ∀ β, (Fin.consEquiv (fun _ : Fin (B + 1) => W) (w0, w')) β ∈
            S β ((Fin.consEquiv (fun _ : Fin (B + 1) => W)) (w0, w')) then 1 else 0) = 0 := by
        refine sum_eq_zero (fun w0 hw0 => sum_eq_zero (fun w' _ => ?_))
        rw [if_neg]
        intro hall
        have := hall 0
        simp only [Fin.consEquiv_apply, Fin.cons_zero, hS0eq] at this
        exact (mem_filter.mp hw0).2 this
      rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl (fun w0 hw0 => ?_)
      rw [card_filter]
      refine sum_congr rfl (fun w' _ => ?_)
      congr 1
      apply propext
      simp only [Fin.consEquiv_apply]
      constructor
      · intro hall β'
        have := hall β'.succ
        rwa [Fin.cons_succ] at this
      · intro hall β
        refine Fin.cases ?_ (fun β' => ?_) β
        · rw [Fin.cons_zero, hS0eq]; exact hw0
        · rw [Fin.cons_succ]; exact hall β'
    rw [hsplit, Fin.prod_univ_succ]
    have hinner : ∀ w0 ∈ S0, (univ.filter (fun w' : Fin B → W =>
        ∀ β' : Fin B, w' β' ∈ S β'.succ (Fin.cons w0 w'))).card ≤ ∏ β' : Fin B, M β'.succ := by
      intro w0 _
      refine ih (fun β' w' => S β'.succ (Fin.cons w0 w')) (fun β' => M β'.succ)
        (fun β' w' => hM _ _) (fun β' w w' hpw => ?_)
      apply hpre
      intro γ hγ
      induction γ using Fin.cases with
      | zero => simp
      | succ γ' =>
        simp only [Fin.cons_succ]
        exact hpw γ' (Fin.succ_lt_succ_iff.mp hγ)
    calc ∑ w0 ∈ S0, _ ≤ ∑ _w0 ∈ S0, ∏ β' : Fin B, M β'.succ := sum_le_sum hinner
      _ = S0.card * ∏ β' : Fin B, M β'.succ := by rw [sum_const, smul_eq_mul]
      _ ≤ M 0 * ∏ β' : Fin B, M β'.succ := by
          refine Nat.mul_le_mul_right _ ?_
          have := hM 0 (fun _ => default); rwa [← hS0] at this

/-! ## Heavy and light block values -/

section Heavy

variable {Ω W : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype W] [DecidableEq W] {B : ℕ}
  (Φ : Ω → Fin B → W) (A : Finset Ω) (h : ℕ)

/-- The prefix of a block sequence before position `β`. -/
def pre (β : Fin B) (w : Fin B → W) : Fin B → Option W :=
  fun γ => if γ < β then some (w γ) else none

theorem pre_eq_of_agree (β : Fin B) (w w' : Fin B → W) (hw : ∀ γ, γ < β → w γ = w' γ) :
    pre β w = pre β w' := by
  funext γ; unfold pre; split_ifs with hγ
  · rw [hw γ hγ]
  · rfl

/-- Number of source strings with prefix `p` before `β`. -/
def clsCount (β : Fin B) (p : Fin B → Option W) : ℕ :=
  (A.filter (fun x => pre β (Φ x) = p)).card

/-- Number of those whose block `β` equals `v`. -/
def valCount (β : Fin B) (p : Fin B → Option W) (v : W) : ℕ :=
  (A.filter (fun x => pre β (Φ x) = p ∧ Φ x β = v)).card

/-- `v` is heavy at prefix `p`: its conditional probability exceeds `2^{-h}`. -/
def heavyAt (β : Fin B) (p : Fin B → Option W) (v : W) : Prop :=
  clsCount Φ A β p < 2 ^ h * valCount Φ A β p v

instance (β : Fin B) (p : Fin B → Option W) (v : W) : Decidable (heavyAt Φ A h β p v) := by
  unfold heavyAt; infer_instance

/-- Block `β` of `x` is heavy (given the earlier blocks of `x`). -/
def heavy (β : Fin B) (x : Ω) : Prop := heavyAt Φ A h β (pre β (Φ x)) (Φ x β)

instance (β : Fin B) (x : Ω) : Decidable (heavy Φ A h β x) := by unfold heavy; infer_instance

theorem sum_valCount (β : Fin B) (p : Fin B → Option W) :
    ∑ v, valCount Φ A β p v = clsCount Φ A β p := by
  unfold valCount clsCount
  rw [card_eq_sum_card_fiberwise (f := fun x => Φ x β) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl (fun v _ => ?_)
  rw [filter_filter]

/-- At most `2^h` values are heavy at any prefix. -/
theorem card_heavyAt (β : Fin B) (p : Fin B → Option W) :
    (univ.filter (fun v => heavyAt Φ A h β p v)).card ≤ 2 ^ h := by
  set H := univ.filter (fun v => heavyAt Φ A h β p v)
  set n := clsCount Φ A β p
  have hsum : H.card * n ≤ 2 ^ h * n := by
    calc H.card * n = ∑ _v ∈ H, n := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ H, 2 ^ h * valCount Φ A β p v :=
          sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
      _ = 2 ^ h * ∑ v ∈ H, valCount Φ A β p v := by rw [mul_sum]
      _ ≤ 2 ^ h * ∑ v, valCount Φ A β p v :=
          Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))
      _ = 2 ^ h * n := by rw [sum_valCount]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- empty class: nothing is heavy
    have : H = ∅ := by
      refine eq_empty_of_forall_not_mem (fun v hv => ?_)
      have hh := (mem_filter.mp hv).2
      unfold heavyAt at hh
      have hle : valCount Φ A β p v ≤ clsCount Φ A β p := by
        unfold valCount clsCount
        exact card_le_card (fun x hx => by
          simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩)
      have hc : clsCount Φ A β p = 0 := h0
      rw [hc] at hh hle
      have : valCount Φ A β p v = 0 := Nat.le_zero.mp hle
      rw [this] at hh; simp at hh
    rw [this]; simp
  · exact Nat.le_of_mul_le_mul_right hsum hpos

/-! ## Step 1: few strings have many heavy blocks -/

/-- Strings of `A` that are heavy at every block of `I`. -/
theorem card_all_heavy [Inhabited W] (F : ℕ) (hF : ∀ w, (univ.filter (fun x => Φ x = w)).card ≤ F)
    (I : Finset (Fin B)) :
    (A.filter (fun x => ∀ β ∈ I, heavy Φ A h β x)).card
      ≤ (∏ β, if β ∈ I then 2 ^ h else Fintype.card W) * F := by
  classical
  set S : Fin B → (Fin B → W) → Finset W := fun β w =>
    if β ∈ I then univ.filter (fun v => heavyAt Φ A h β (pre β w) v) else univ
  set T := univ.filter (fun w : Fin B → W => ∀ β, w β ∈ S β w)
  have hT : T.card ≤ ∏ β, if β ∈ I then 2 ^ h else Fintype.card W := by
    refine card_prefix_tree B S _ (fun β w => ?_) (fun β w w' hw => ?_)
    · simp only [S]; split_ifs
      · exact card_heavyAt Φ A h β _
      · exact (card_univ).le
    · simp only [S]; rw [pre_eq_of_agree β w w' hw]
  have hsub : A.filter (fun x => ∀ β ∈ I, heavy Φ A h β x) ⊆ univ.filter (fun x => Φ x ∈ T) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    simp only [T, S, mem_filter, mem_univ, true_and]
    intro β
    split_ifs with hβ
    · simp only [mem_filter, mem_univ, true_and]; exact hx.2 β hβ
    · exact mem_univ _
  calc _ ≤ (univ.filter (fun x => Φ x ∈ T)).card := card_le_card hsub
    _ = ∑ w ∈ T, ((univ.filter (fun x => Φ x ∈ T)).filter (fun x => Φ x = w)).card :=
        card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp hx).2)
    _ ≤ ∑ _w ∈ T, F := by
        refine sum_le_sum (fun w hw => ?_)
        refine le_trans (card_le_card (fun x hx => ?_)) (hF w)
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
    _ = T.card * F := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hT

/-- **Step 1.** Strings with at least `m` heavy blocks number at most
`C(B, m) · max_I ∏ ... · F`, written with an explicit per-set bound `G`. -/
theorem card_many_heavy [Inhabited W] (F : ℕ) (hF : ∀ w, (univ.filter (fun x => Φ x = w)).card ≤ F)
    (m G : ℕ) (hG : ∀ I : Finset (Fin B), I.card = m →
      (∏ β, if β ∈ I then 2 ^ h else Fintype.card W) ≤ G) :
    (A.filter (fun x => m ≤ (univ.filter (fun β => heavy Φ A h β x)).card)).card
      ≤ B.choose m * (G * F) := by
  classical
  have hsub : A.filter (fun x => m ≤ (univ.filter (fun β => heavy Φ A h β x)).card)
      ⊆ (powersetCard m (univ : Finset (Fin B))).biUnion
          (fun I => A.filter (fun x => ∀ β ∈ I, heavy Φ A h β x)) := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hx.2
    simp only [mem_biUnion, mem_powersetCard, mem_filter]
    refine ⟨I, ⟨subset_univ _, hIc⟩, hx.1, fun β hβ => ?_⟩
    have := hI hβ
    simpa using this
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ I ∈ powersetCard m (univ : Finset (Fin B)),
          (A.filter (fun x => ∀ β ∈ I, heavy Φ A h β x)).card := card_biUnion_le
    _ ≤ ∑ _I ∈ powersetCard m (univ : Finset (Fin B)), G * F := by
        refine sum_le_sum (fun I hI => ?_)
        refine (card_all_heavy Φ A h F hF I).trans (Nat.mul_le_mul_right _ ?_)
        exact hG I (mem_powersetCard.mp hI).2
    _ = B.choose m * (G * F) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Step 3: two light values are unlikely together -/

/-- A light value at block `β`, inside any event `Q` decided by the prefix,
has conditional probability at most `2^{-h}`. -/
theorem card_light_le (β : Fin B) (w : W) (Q : Ω → Prop) [DecidablePred Q]
    (hQ : ∀ x x', pre β (Φ x) = pre β (Φ x') → (Q x ↔ Q x')) :
    (A.filter (fun x => Q x ∧ Φ x β = w ∧ ¬ heavy Φ A h β x)).card * 2 ^ h
      ≤ (A.filter Q).card := by
  classical
  set P := A.image (fun x => pre β (Φ x))
  rw [card_eq_sum_card_fiberwise (f := fun x => pre β (Φ x)) (t := P)
      (fun x hx => mem_image.mpr ⟨x, (mem_filter.mp hx).1, rfl⟩),
    card_eq_sum_card_fiberwise (f := fun x => pre β (Φ x)) (t := P)
      (fun x hx => mem_image.mpr ⟨x, (mem_filter.mp hx).1, rfl⟩), sum_mul]
  refine sum_le_sum (fun p _ => ?_)
  simp only [filter_filter]
  by_cases hex : ∃ x0 ∈ A, Q x0 ∧ pre β (Φ x0) = p
  · obtain ⟨x0, hx0A, hQx0, hpx0⟩ := hex
    by_cases hH : heavyAt Φ A h β p w
    · have : A.filter (fun x => (Q x ∧ Φ x β = w ∧ ¬ heavy Φ A h β x) ∧ pre β (Φ x) = p) = ∅ := by
        refine filter_eq_empty_iff.mpr (fun x _ hx => ?_)
        apply hx.1.2.2
        unfold heavy; rw [hx.2, hx.1.2.1]; exact hH
      rw [this]; simp
    · have e1 : A.filter (fun x => (Q x ∧ Φ x β = w ∧ ¬ heavy Φ A h β x) ∧ pre β (Φ x) = p)
          = A.filter (fun x => pre β (Φ x) = p ∧ Φ x β = w) := by
        refine filter_congr (fun x hxA => ?_)
        constructor
        · rintro ⟨⟨_, hw, _⟩, hp⟩; exact ⟨hp, hw⟩
        · rintro ⟨hp, hw⟩
          refine ⟨⟨(hQ x x0 (hp.trans hpx0.symm)).mpr hQx0, hw, ?_⟩, hp⟩
          unfold heavy; rw [hp, hw]; exact hH
      have e2 : A.filter (fun x => Q x ∧ pre β (Φ x) = p) = A.filter (fun x => pre β (Φ x) = p) := by
        refine filter_congr (fun x _ => ?_)
        constructor
        · exact fun h => h.2
        · exact fun hp => ⟨(hQ x x0 (hp.trans hpx0.symm)).mpr hQx0, hp⟩
      rw [e1, e2]
      unfold heavyAt at hH
      have := not_lt.mp hH
      unfold valCount clsCount at this
      rw [mul_comm]; exact this
  · have : A.filter (fun x => (Q x ∧ Φ x β = w ∧ ¬ heavy Φ A h β x) ∧ pre β (Φ x) = p) = ∅ := by
      refine filter_eq_empty_iff.mpr (fun x hxA hx => hex ⟨x, hxA, hx.1.1, hx.2⟩)
    rw [this]; simp

/-- **Step 3.** For blocks `β₁ < β₂` and values `w₁, w₂`, strings in which
both prescribed values occur and are light make up at most a `2^{-2h}`
fraction of `A`. The blocks may be arbitrarily dependent. -/
theorem card_two_light (β₁ β₂ : Fin B) (hβ : β₁ < β₂) (w₁ w₂ : W) :
    (A.filter (fun x => (Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) ∧ Φ x β₂ = w₂ ∧ ¬ heavy Φ A h β₂ x)).card
      * (2 ^ h * 2 ^ h) ≤ A.card := by
  classical
  -- the first condition is decided by the prefix before `β₂`
  have hQ : ∀ x x', pre β₂ (Φ x) = pre β₂ (Φ x') →
      ((Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) ↔ (Φ x' β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x')) := by
    intro x x' hp
    have hb : Φ x β₁ = Φ x' β₁ := by
      have := congrFun hp β₁
      simp only [pre, if_pos hβ] at this
      exact Option.some.inj this
    have hp1 : pre β₁ (Φ x) = pre β₁ (Φ x') := by
      funext γ
      unfold pre
      split_ifs with hγ
      · have := congrFun hp γ
        simp only [pre, if_pos (hγ.trans hβ)] at this
        rw [Option.some.inj this]
      · rfl
    unfold heavy
    rw [hb, hp1]
  have h2 := card_light_le Φ A h β₂ w₂ (fun x => Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) hQ
  have h1 := card_light_le Φ A h β₁ w₁ (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [true_and, filter_true_of_mem (fun _ _ => trivial)] at h1
  have e : A.filter (fun x => (Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) ∧ Φ x β₂ = w₂ ∧ ¬ heavy Φ A h β₂ x)
      = A.filter (fun x => (Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) ∧ Φ x β₂ = w₂ ∧ ¬ heavy Φ A h β₂ x) := rfl
  calc _ = (A.filter (fun x => (Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x) ∧ Φ x β₂ = w₂ ∧
          ¬ heavy Φ A h β₂ x)).card * 2 ^ h * 2 ^ h := by ring
    _ ≤ (A.filter (fun x => Φ x β₁ = w₁ ∧ ¬ heavy Φ A h β₁ x)).card * 2 ^ h :=
        Nat.mul_le_mul_right _ h2
    _ ≤ A.card := h1

end Heavy

/-! ## AM–GM -/

/-- Two-term AM–GM with weights `n` and `1`, from Bernoulli's inequality:
`(n+1)^{n+1} · y · A^n ≤ (y + n A)^{n+1}`. -/
theorem amgm_step (n : ℕ) (y A : ℚ) (hy : 0 ≤ y) (hA : 0 ≤ A) :
    ((n : ℚ) + 1) ^ (n + 1) * y * A ^ n ≤ (y + n * A) ^ (n + 1) := by
  rcases hA.lt_or_eq with hApos | hA0
  · set M : ℚ := (y + n * A) / (n + 1) with hM
    have hn1 : (0 : ℚ) < n + 1 := by positivity
    have hM0 : 0 ≤ M := by positivity
    have hyM : y = (n + 1) * M - n * A := by rw [hM]; field_simp
    set t : ℚ := (M - A) / A with ht
    have ht2 : -2 ≤ t := by
      rw [ht, le_div_iff₀ hApos]; nlinarith
    have hbern := one_add_mul_le_pow ht2 n
    have h1t : 1 + t = M / A := by rw [ht]; field_simp
    rw [h1t, div_pow] at hbern
    -- M^n ≥ A^n (1 + n t)
    have hAn : 0 < A ^ n := pow_pos hApos n
    have hMn : A ^ n * (1 + n * t) ≤ M ^ n := by
      have := mul_le_mul_of_nonneg_left hbern hAn.le
      rwa [mul_div_cancel₀ _ hAn.ne'] at this
    -- M (1 + n t) ≥ y
    have hkey : y ≤ M * (1 + n * t) := by
      have : M * (1 + n * t) - y = n * (M - A) ^ 2 / A := by
        rw [hyM, ht]; field_simp; ring
      have : 0 ≤ n * (M - A) ^ 2 / A := by positivity
      linarith
    have hfin : y * A ^ n ≤ M ^ (n + 1) := by
      calc y * A ^ n ≤ M * (1 + n * t) * A ^ n := mul_le_mul_of_nonneg_right hkey hAn.le
        _ = M * (A ^ n * (1 + n * t)) := by ring
        _ ≤ M * M ^ n := mul_le_mul_of_nonneg_left hMn hM0
        _ = M ^ (n + 1) := by ring
    have : y + n * A = (n + 1) * M := by rw [hM]; field_simp
    rw [this, mul_pow]
    calc ((n : ℚ) + 1) ^ (n + 1) * y * A ^ n = ((n : ℚ) + 1) ^ (n + 1) * (y * A ^ n) := by ring
      _ ≤ ((n : ℚ) + 1) ^ (n + 1) * M ^ (n + 1) := mul_le_mul_of_nonneg_left hfin (by positivity)
  · subst hA0
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [zero_pow (by omega), mul_zero]; positivity

/-- **AM–GM**: `|s|^{|s|} ∏_s x ≤ (Σ_s x)^{|s|}` for nonnegative `x`. -/
theorem amgm_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.card : ℚ) ^ s.card * ∏ i ∈ s, x i ≤ (∑ i ∈ s, x i) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert ha ih =>
    rename_i a s
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (mem_insert_of_mem hi)
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have IH := ih hxs
    rw [card_insert_of_not_mem ha, prod_insert ha, sum_insert ha]
    rcases s.eq_empty_or_nonempty with hs0 | hsne
    · subst hs0; simp
    set n := s.card
    set S := ∑ i ∈ s, x i
    have hS : 0 ≤ S := sum_nonneg hxs
    have hP : 0 ≤ ∏ i ∈ s, x i := Finset.prod_nonneg hxs
    have hn : 0 < n := card_pos.mpr hsne
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hnn : (0 : ℚ) < (n : ℚ) ^ n := by positivity
    -- ∏_s x ≤ (S/n)^n
    have hprod : ∏ i ∈ s, x i ≤ (S / n) ^ n := by
      rw [div_pow, le_div_iff₀ hnn, mul_comm]; exact IH
    have hstep := amgm_step n (x a) (S / n) hxa (by positivity)
    rw [mul_div_cancel₀ _ hnq.ne'] at hstep
    push_cast
    calc ((n : ℚ) + 1) ^ (n + 1) * (x a * ∏ i ∈ s, x i)
        ≤ ((n : ℚ) + 1) ^ (n + 1) * (x a * (S / n) ^ n) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hxa) (by positivity)
      _ = ((n : ℚ) + 1) ^ (n + 1) * x a * (S / n) ^ n := by ring
      _ ≤ (x a + S) ^ (n + 1) := hstep

/-! ## Step 2: few keys select fewer than two light blocks -/

section Keys

variable {B r c : ℕ} (idx : Fin r → Fin c → Fin B)
  (hidx : ∀ i a j b, idx i a = idx j b → i = j ∧ a = b)
  (H : Fin B → Prop) [DecidablePred H]

/-- Heavy columns in row `i`. -/
def rowHeavy (i : Fin r) : Finset (Fin c) := univ.filter (fun a => H (idx i a))

include hidx in
theorem sum_rowHeavy_le :
    ∑ i, (rowHeavy idx H i).card ≤ (univ.filter H).card := by
  classical
  have e : ∑ i, (rowHeavy idx H i).card
      = ((univ : Finset (Fin r × Fin c)).filter (fun p => H (idx p.1 p.2))).card := by
    rw [card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl (fun i _ => ?_)
    rw [rowHeavy, card_filter]
  rw [e]
  refine card_le_card_of_injOn (fun p => idx p.1 p.2) (fun p hp => ?_) (fun p _ q _ hpq => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
  · obtain ⟨h1, h2⟩ := hidx _ _ _ _ hpq
    exact Prod.ext h1 h2

/-- **Step 2 (counting).** Keys selecting at most one light block number at
most `Σ_{r₀} c · ∏_{i ≠ r₀} b_i`, where `b_i` is the number of heavy columns
in row `i`. -/
theorem card_bad_keys (hr : 0 < r) :
    ((univ : Finset (Fin r → Fin c)).filter
        (fun k => (univ.filter (fun i => ¬ H (idx i (k i)))).card ≤ 1)).card
      ≤ ∑ r₀ : Fin r, c * ∏ i ∈ univ.erase r₀, (rowHeavy idx H i).card := by
  classical
  have hsub : (univ : Finset (Fin r → Fin c)).filter
        (fun k => (univ.filter (fun i => ¬ H (idx i (k i)))).card ≤ 1)
      ⊆ univ.biUnion (fun r₀ : Fin r => Fintype.piFinset
          (fun i => if i = r₀ then (univ : Finset (Fin c)) else rowHeavy idx H i)) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    set L := univ.filter (fun i => ¬ H (idx i (k i)))
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin r, ∀ i, i ≠ r₀ → i ∉ L := by
      rcases L.eq_empty_or_nonempty with hL | ⟨i₀, hi₀⟩
      · exact ⟨⟨0, hr⟩, fun i _ => by rw [hL]; exact not_mem_empty i⟩
      · exact ⟨i₀, fun i hi hiL => hi (card_le_one.mp hk i hiL i₀ hi₀)⟩
    simp only [mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨r₀, fun i => ?_⟩
    split_ifs with hi
    · exact mem_univ _
    · have := hr₀ i hi
      simp only [L, mem_filter, mem_univ, true_and, not_not] at this
      simp only [rowHeavy, mem_filter, mem_univ, true_and]; exact this
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ r₀ : Fin r, (Fintype.piFinset (fun i => if i = r₀ then (univ : Finset (Fin c))
          else rowHeavy idx H i)).card := card_biUnion_le
    _ = ∑ r₀ : Fin r, c * ∏ i ∈ univ.erase r₀, (rowHeavy idx H i).card := by
        refine sum_congr rfl (fun r₀ _ => ?_)
        have e : ∀ i ∈ univ.erase r₀, ((if i = r₀ then (univ : Finset (Fin c))
            else rowHeavy idx H i).card) = (rowHeavy idx H i).card :=
          fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
        rw [Fintype.card_piFinset, ← mul_prod_erase univ (fun i => (if i = r₀ then
          (univ : Finset (Fin c)) else rowHeavy idx H i).card) (mem_univ r₀), prod_congr rfl e]
        simp

include hidx in
/-- **Step 2.** If at most `M` blocks are heavy and `r ≥ 2`, the fraction of
keys selecting fewer than two light blocks is at most
`r · (M / ((r-1) c))^{r-1}`. -/
theorem frac_bad_keys (hr : 2 ≤ r) (hc : 0 < c) (M : ℕ) (hM : (univ.filter H).card ≤ M) :
    (((univ : Finset (Fin r → Fin c)).filter
        (fun k => (univ.filter (fun i => ¬ H (idx i (k i)))).card ≤ 1)).card : ℚ) / (c : ℚ) ^ r
      ≤ r * ((M : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) := by
  classical
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have hr1 : (0 : ℚ) < (r - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hcount := card_bad_keys idx H (by omega : 0 < r)
  have hrow : ∀ r₀ : Fin r, (∏ i ∈ univ.erase r₀, ((rowHeavy idx H i).card : ℚ))
      ≤ ((M : ℚ) / (r - 1 : ℕ)) ^ (r - 1) := by
    intro r₀
    have hcard : (univ.erase r₀).card = r - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have ham := amgm_prod (univ.erase r₀) (fun i => ((rowHeavy idx H i).card : ℚ))
      (fun _ _ => Nat.cast_nonneg _)
    rw [hcard] at ham
    have hsum : (∑ i ∈ univ.erase r₀, ((rowHeavy idx H i).card : ℚ)) ≤ M := by
      have h1 : (∑ i ∈ univ.erase r₀, (rowHeavy idx H i).card) ≤ ∑ i, (rowHeavy idx H i).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have h2 := (h1.trans (sum_rowHeavy_le idx hidx H)).trans hM
      exact_mod_cast h2
    have hpow : (∑ i ∈ univ.erase r₀, ((rowHeavy idx H i).card : ℚ)) ^ (r - 1) ≤ (M : ℚ) ^ (r - 1) :=
      pow_le_pow_left₀ (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hsum _
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact ham.trans hpow
  rw [div_le_iff₀ (by positivity)]
  have hcount' : (((univ : Finset (Fin r → Fin c)).filter
        (fun k => (univ.filter (fun i => ¬ H (idx i (k i)))).card ≤ 1)).card : ℚ)
      ≤ ∑ r₀ : Fin r, (c : ℚ) * ∏ i ∈ univ.erase r₀, ((rowHeavy idx H i).card : ℚ) := by
    exact_mod_cast hcount
  calc _ ≤ ∑ r₀ : Fin r, (c : ℚ) * ∏ i ∈ univ.erase r₀, ((rowHeavy idx H i).card : ℚ) := hcount'
    _ ≤ ∑ _r₀ : Fin r, (c : ℚ) * ((M : ℚ) / (r - 1 : ℕ)) ^ (r - 1) :=
        sum_le_sum (fun r₀ _ => mul_le_mul_of_nonneg_left (hrow r₀) hcq.le)
    _ = r * ((M : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) * (c : ℚ) ^ r := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, div_mul_eq_div_div]
        have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hr1' : ((r : ℚ) - 1) ≠ 0 := by
          have : (2 : ℚ) ≤ r := by exact_mod_cast hr
          linarith
        rw [hcast, div_pow, div_pow,
          show (c : ℚ) ^ r = (c : ℚ) ^ (r - 1) * c by rw [← pow_succ]; congr 1; omega]
        have hcr : (c : ℚ) ^ (r - 1) ≠ 0 := by positivity
        have hrr : ((r : ℚ) - 1) ^ (r - 1) ≠ 0 := pow_ne_zero _ hr1'
        field_simp
        ring

end Keys

/-! ## The construction: blocks, key, sample, Toeplitz hash -/

section Construction

open PSIC.BoundedStorageStat (Str)
open PSIC.LeftoverHash (toeplitz)

variable {N r c b : ℕ} (addr : Fin (r * c) → Fin b → Fin N)

/-- Block values of a broadcast. -/
def blocks (x : Str N) : Fin (r * c) → Str b := fun β t => x (addr β t)

/-- Block in row `i`, column `a` (row-major). -/
def idx (i : Fin r) (a : Fin c) : Fin (r * c) := finProdFinEquiv (i, a)

theorem idx_inj (i : Fin r) (a : Fin c) (j : Fin r) (a' : Fin c) (h : idx i a = idx j a') :
    i = j ∧ a = a' := by
  have := finProdFinEquiv.injective h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem idx_lt {i j : Fin r} (hij : i < j) (a a' : Fin c) : idx i a < idx j a' := by
  show (finProdFinEquiv (i, a)).val < (finProdFinEquiv (j, a')).val
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  have ha := a.isLt
  have h1 : c * (i.val + 1) ≤ c * j.val := Nat.mul_le_mul_left _ hij
  nlinarith

/-- The `b` bits of row `i` in a flattened sample. -/
def rowOf (y : Str (r * b)) (i : Fin r) : Str b := fun t => y (finProdFinEquiv (i, t))

/-- The secret key selects one block per row; the sample concatenates them
(bit index `row · b + bit`). -/
def sample (k : Fin r → Fin c) (x : Str N) : Str (r * b) :=
  fun j => blocks addr x (idx (finProdFinEquiv.symm j).1 (k (finProdFinEquiv.symm j).1))
    (finProdFinEquiv.symm j).2

theorem rowOf_sample (k : Fin r → Fin c) (x : Str N) (i : Fin r) :
    rowOf (sample addr k x) i = blocks addr x (idx i (k i)) := by
  funext t; simp [rowOf, sample]

/-- The extractor: Toeplitz hash of the sample with a public seed. -/
def ext (ℓ : ℕ) (k : Fin r → Fin c) (z : Str (r * b + ℓ - 1)) (x : Str N) : Fin ℓ → Bool :=
  toeplitz (r * b) ℓ z (sample addr k x)

variable (A : Finset (Str N)) (h m : ℕ)

/-- The good event: few heavy blocks, and at least two selected light blocks. -/
def good (k : Fin r → Fin c) (x : Str N) : Prop :=
  (univ.filter (fun β => heavy (blocks addr) A h β x)).card < m ∧
    2 ≤ (univ.filter (fun i => ¬ heavy (blocks addr) A h (idx i (k i)) x)).card

instance (k : Fin r → Fin c) (x : Str N) : Decidable (good addr A h m k x) := by
  unfold good; infer_instance

/-- **Atom bound (step 3 applied).** For each key and sample value, the
good strings producing that sample make up at most `r² · 2^{-2h}` of `A`. -/
theorem card_good_atom (k : Fin r → Fin c) (y : Str (r * b)) :
    (A.filter (fun x => sample addr k x = y ∧ good addr A h m k x)).card * (2 ^ h * 2 ^ h)
      ≤ r * r * A.card := by
  classical
  set pairs := (univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  have hsub : A.filter (fun x => sample addr k x = y ∧ good addr A h m k x)
      ⊆ pairs.biUnion (fun p => A.filter (fun x =>
          (blocks addr x (idx p.1 (k p.1)) = rowOf y p.1 ∧ ¬ heavy (blocks addr) A h (idx p.1 (k p.1)) x) ∧
          blocks addr x (idx p.2 (k p.2)) = rowOf y p.2 ∧ ¬ heavy (blocks addr) A h (idx p.2 (k p.2)) x)) := by
    intro x hx
    simp only [mem_filter] at hx
    obtain ⟨hxA, hsy, -, hlight⟩ := hx
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hlight
    simp only [mem_filter, mem_univ, true_and] at hi hj
    have hrow : ∀ i', blocks addr x (idx i' (k i')) = rowOf y i' := by
      intro i'; rw [← hsy, rowOf_sample]
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, pairs]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨(i, j), hlt, hxA, ⟨hrow i, hi⟩, hrow j, hj⟩
    · exact ⟨(j, i), hgt, hxA, ⟨hrow j, hj⟩, hrow i, hi⟩
  have hpairs : pairs.card ≤ r * r := by
    calc pairs.card ≤ (univ : Finset (Fin r × Fin r)).card := card_le_univ _
      _ = r * r := by simp
  calc _ ≤ (pairs.biUnion _).card * (2 ^ h * 2 ^ h) := Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (∑ p ∈ pairs, (A.filter (fun x =>
          (blocks addr x (idx p.1 (k p.1)) = rowOf y p.1 ∧ ¬ heavy (blocks addr) A h (idx p.1 (k p.1)) x) ∧
          blocks addr x (idx p.2 (k p.2)) = rowOf y p.2 ∧
          ¬ heavy (blocks addr) A h (idx p.2 (k p.2)) x)).card) * (2 ^ h * 2 ^ h) :=
        Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ p ∈ pairs, (A.filter (fun x =>
          (blocks addr x (idx p.1 (k p.1)) = rowOf y p.1 ∧ ¬ heavy (blocks addr) A h (idx p.1 (k p.1)) x) ∧
          blocks addr x (idx p.2 (k p.2)) = rowOf y p.2 ∧
          ¬ heavy (blocks addr) A h (idx p.2 (k p.2)) x)).card * (2 ^ h * 2 ^ h) := by rw [sum_mul]
    _ ≤ ∑ _p ∈ pairs, A.card := by
        refine sum_le_sum (fun p hp => ?_)
        have hlt : p.1 < p.2 := (mem_filter.mp hp).2
        exact card_two_light (blocks addr) A h _ _ (idx_lt hlt _ _) _ _
    _ = pairs.card * A.card := by rw [sum_const, smul_eq_mul]
    _ ≤ r * r * A.card := Nat.mul_le_mul_right _ hpairs

end Construction

/-! ## Composition: the block sampler with Toeplitz hashing extracts -/

section Compose

open PSIC.BoundedStorageStat (Str ind)
open PSIC.LeftoverHash (toeplitz mass sum_mass lhl_l1 toeplitz_universal ind_le_one' ind_nonneg')

variable {N r c b : ℕ} (addr : Fin (r * c) → Fin b → Fin N)

theorem sum_fiber_comp {Y : Type*} [DecidableEq Y] [Fintype Y] (A : Finset (Str N))
    (s : Str N → Y) (φ : Y → ℚ) :
    ∑ x ∈ A, φ (s x) = ∑ y, ((A.filter (fun x => s x = y)).card : ℚ) * φ y := by
  rw [← sum_fiberwise A s]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]

theorem sum_weight_hash {Y Z V : Type*} [Fintype Y] [Fintype Z] [Fintype V] [DecidableEq V]
    (hh : Z → Y → V) (w : Y → ℚ) (d : V → ℚ) (z : Z) :
    ∑ y, w y * d (hh z y) = ∑ v, d v * mass hh w z v := by
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_eq_single (hh z y)]
  · rw [if_pos rfl]; ring
  · intro v _ hv; rw [if_neg (Ne.symm hv)]; ring
  · intro hv; exact absurd (mem_univ _) hv

theorem mass_add {Y Z V : Type*} [Fintype Y] [DecidableEq V] (hh : Z → Y → V) (w₁ w₂ : Y → ℚ)
    (z : Z) (v : V) : mass hh (fun y => w₁ y + w₂ y) z v = mass hh w₁ z v + mass hh w₂ z v := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  split_ifs <;> ring

set_option maxHeartbeats 2000000 in
/-- **The block-sampler extractor is a strong extractor for flat sources**,
against `[0,1]`-valued tests (`ExtractsQ`).
Error budget: `p₁` (many heavy blocks), `p₂` (fewer than two light blocks
selected), and `t₀` (hashing the good mass, from the leftover hash lemma). -/
theorem ext_extractsQ (ℓ : ℕ) [NeZero c] (h m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (F G : ℕ) (hF : ∀ w, (univ.filter (fun x : Str N => blocks addr x = w)).card ≤ F)
    (hG : ∀ I : Finset (Fin (r * c)), I.card = m →
      (∏ β, if β ∈ I then 2 ^ h else Fintype.card (Str b)) ≤ G)
    (τ : ℕ) (p₁ t₀ ε : ℚ)
    (hp₁ : ((r * c).choose m * (G * F) : ℚ) ≤ p₁ * τ) (hp₁0 : 0 ≤ p₁)
    (ht₀ : 0 ≤ t₀) (ht₀sq : (2 : ℚ) ^ ℓ * (r * r) ≤ t₀ ^ 2 * (2 ^ h * 2 ^ h))
    (hε : p₁ + r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) + t₀ ≤ ε) :
    PSIC.KeyExpansion.ExtractsQ (κ := Fin r → Fin c) (Z := Str (r * b + ℓ - 1))
      (ext addr ℓ) τ ε := by
  classical
  intro A hτA hA d hd
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  set n : ℚ := (A.card : ℚ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hA
  set cK : ℚ := (Fintype.card (Fin r → Fin c) : ℚ) with hcK
  set cZ : ℚ := (Fintype.card (Str (r * b + ℓ - 1)) : ℚ) with hcZ
  set L : ℚ := (2 : ℚ) ^ ℓ with hL
  have hcKpos : 0 < cK := by rw [hcK]; exact_mod_cast Fintype.card_pos
  have hcZpos : 0 < cZ := by rw [hcZ]; exact_mod_cast Fintype.card_pos
  have hLpos : 0 < L := by positivity
  have hcardV : (Fintype.card (Fin ℓ → Bool) : ℚ) = L := by simp [hL, Fintype.card_fun]
  set hh := toeplitz (r * b) ℓ
  -- good / bad counts
  set cq : (Fin r → Fin c) → Str (r * b) → ℚ := fun k y =>
    ((A.filter (fun x => sample addr k x = y ∧ good addr A h m k x)).card : ℚ)
  set cr : (Fin r → Fin c) → Str (r * b) → ℚ := fun k y =>
    ((A.filter (fun x => sample addr k x = y ∧ ¬ good addr A h m k x)).card : ℚ)
  set Gk : (Fin r → Fin c) → ℚ := fun k => ((A.filter (fun x => good addr A h m k x)).card : ℚ)
  have hcnt : ∀ k y, ((A.filter (fun x => sample addr k x = y)).card : ℚ) = cq k y + cr k y := by
    intro k y
    simp only [cq, cr]
    rw [← filter_filter, ← filter_filter]
    exact_mod_cast (filter_card_add_filter_neg_card_eq_card _).symm
  have hsumq : ∀ k, ∑ y, cq k y = Gk k := by
    intro k
    have e : (A.filter (fun x => good addr A h m k x)).card
        = ∑ y, ((A.filter (fun x => good addr A h m k x)).filter (fun x => sample addr k x = y)).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_univ (sample addr k x))
    simp only [cq, Gk]
    rw [e]; push_cast
    refine sum_congr rfl (fun y _ => ?_)
    rw [filter_filter]
    congr 2
    ext x; simp [and_comm]
  have hsumr : ∀ k, ∑ y, cr k y = n - Gk k := by
    intro k
    have e : A.card = ∑ y, (A.filter (fun x => sample addr k x = y)).card :=
      card_eq_sum_card_fiberwise (fun x _ => mem_univ (sample addr k x))
    have h1 : ∑ y, (cq k y + cr k y) = n := by
      simp_rw [← hcnt]; rw [hn, e]; push_cast; rfl
    rw [sum_add_distrib, hsumq] at h1
    linarith
  have hq0 : ∀ k y, 0 ≤ cq k y := fun k y => Nat.cast_nonneg _
  have hr0 : ∀ k y, 0 ≤ cr k y := fun k y => Nat.cast_nonneg _
  have hG0 : ∀ k, 0 ≤ Gk k := fun k => Nat.cast_nonneg _
  have hGn : ∀ k, Gk k ≤ n := fun k => by
    simp only [Gk, hn]; exact_mod_cast card_le_card (filter_subset _ _)
  -- atom bound on good counts
  have hatom : ∀ k y, cq k y * (2 ^ h * 2 ^ h) ≤ r * r * n := by
    intro k y
    have := card_good_atom addr A h m k y
    simp only [cq, hn]; exact_mod_cast this
  -- per key: real minus ideal
  set dd : (Fin r → Fin c) → Str (r * b + ℓ - 1) → (Fin ℓ → Bool) → ℚ := fun k z v => d k z v
  have hreal_k : ∀ k z, ∑ x ∈ A, dd k z (ext addr ℓ k z x)
      = ∑ v, dd k z v * (mass hh (cq k) z v + mass hh (cr k) z v) := by
    intro k z
    have e1 := sum_fiber_comp A (sample addr k) (fun y => dd k z (hh z y))
    simp only [ext] at e1 ⊢
    rw [e1]
    simp_rw [hcnt, ← mass_add]
    exact sum_weight_hash hh (fun y => cq k y + cr k y) (dd k z) z
  -- the hashing term
  have hterm1 : ∀ k, |∑ z, ∑ v, dd k z v * (mass hh (cq k) z v - Gk k / L)| ≤ cZ * n * t₀ := by
    intro k
    have hl1 := lhl_l1 hh (toeplitz_universal (r * b) ℓ) (cq k) (hq0 k)
    rw [hsumq, hcardV, ← hcZ] at hl1
    have hsq : ∑ y, cq k y ^ 2 ≤ (r * r * n / (2 ^ h * 2 ^ h)) * n := by
      calc ∑ y, cq k y ^ 2 ≤ ∑ y, (r * r * n / (2 ^ h * 2 ^ h)) * cq k y := by
            refine sum_le_sum (fun y _ => ?_)
            rw [sq]
            refine mul_le_mul_of_nonneg_right ?_ (hq0 k y)
            rw [le_div_iff₀ (by positivity)]; exact hatom k y
        _ = (r * r * n / (2 ^ h * 2 ^ h)) * Gk k := by rw [← mul_sum, hsumq]
        _ ≤ (r * r * n / (2 ^ h * 2 ^ h)) * n := mul_le_mul_of_nonneg_left (hGn k) (by positivity)
    have hbound : (∑ z, ∑ v, |mass hh (cq k) z v - Gk k / L|) ^ 2 ≤ (cZ * n * t₀) ^ 2 := by
      calc _ ≤ cZ ^ 2 * L * ∑ y, cq k y ^ 2 := hl1
        _ ≤ cZ ^ 2 * L * ((r * r * n / (2 ^ h * 2 ^ h)) * n) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = cZ ^ 2 * n ^ 2 * (L * (r * r) / (2 ^ h * 2 ^ h)) := by ring
        _ ≤ cZ ^ 2 * n ^ 2 * t₀ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]; exact ht₀sq
        _ = (cZ * n * t₀) ^ 2 := by ring
    have habs : ∑ z, ∑ v, |mass hh (cq k) z v - Gk k / L| ≤ cZ * n * t₀ :=
      (pow_le_pow_iff_left₀ (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
        (by positivity) (by norm_num)).mp hbound
    refine le_trans ?_ habs
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => ?_))
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun v _ => ?_))
    rw [abs_mul, abs_of_nonneg (hd _ _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd _ _ _).2
  -- the bad-mass term
  have hmass0 : ∀ k z v, 0 ≤ mass hh (cr k) z v := fun k z v =>
    sum_nonneg (fun y _ => by split_ifs; exact hr0 k y; exact le_rfl)
  have hterm2 : ∀ k, |∑ z, ∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L)|
      ≤ cZ * (n - Gk k) := by
    intro k
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ z, |∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L)| ≤ n - Gk k := by
      intro z
      have hsplit : ∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L)
          = ∑ v, dd k z v * mass hh (cr k) z v - ∑ v, dd k z v * ((n - Gk k) / L) := by
        rw [← sum_sub_distrib]; refine sum_congr rfl (fun v _ => by ring)
      rw [hsplit]
      have hnG : 0 ≤ n - Gk k := by linarith [hGn k]
      have e0 : 0 ≤ ∑ v, dd k z v * mass hh (cr k) z v :=
        sum_nonneg (fun v _ => mul_nonneg (hd _ _ _).1 (hmass0 k z v))
      have e1 : ∑ v, dd k z v * mass hh (cr k) z v ≤ n - Gk k := by
        calc _ ≤ ∑ v, mass hh (cr k) z v :=
              sum_le_sum (fun v _ => mul_le_of_le_one_left (hmass0 k z v) (hd _ _ _).2)
          _ = n - Gk k := by rw [sum_mass, hsumr]
      have f0 : 0 ≤ ∑ v, dd k z v * ((n - Gk k) / L) :=
        sum_nonneg (fun v _ => mul_nonneg (hd _ _ _).1 (by positivity))
      have f1 : ∑ v, dd k z v * ((n - Gk k) / L) ≤ n - Gk k := by
        calc _ ≤ ∑ _v : Fin ℓ → Bool, (n - Gk k) / L :=
              sum_le_sum (fun v _ => mul_le_of_le_one_left (by positivity) (hd _ _ _).2)
          _ = n - Gk k := by
              rw [sum_const, card_univ, nsmul_eq_mul, hcardV]; field_simp
      exact abs_sub_le_of_nonneg_of_le e0 e1 f0 f1
    calc _ ≤ ∑ _z : Str (r * b + ℓ - 1), (n - Gk k) := sum_le_sum (fun z _ => hper z)
      _ = cZ * (n - Gk k) := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- bad keys, averaged
  have hcKr : cK = (c : ℚ) ^ r := by simp [hcK, Fintype.card_fun]
  have hbad : ∑ k, (n - Gk k) ≤ cK * n * (p₁ + r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1)) := by
    set p₂ : ℚ := r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1)
    have e1 : ∀ k, n - Gk k = ((A.filter (fun x => ¬ good addr A h m k x)).card : ℚ) := by
      intro k
      have := filter_card_add_filter_neg_card_eq_card (s := A) (fun x => good addr A h m k x)
      simp only [Gk, hn]
      rw [← this]; push_cast; ring
    have e2 : ∑ k, ((A.filter (fun x => ¬ good addr A h m k x)).card : ℚ)
        = ∑ x ∈ A, ((univ.filter (fun k : Fin r → Fin c => ¬ good addr A h m k x)).card : ℚ) := by
      simp_rw [card_filter]; push_cast; rw [sum_comm]
    set many := A.filter (fun x => m ≤ (univ.filter (fun β => heavy (blocks addr) A h β x)).card)
    have hmany : (many.card : ℚ) ≤ p₁ * n := by
      have h1 := card_many_heavy (blocks addr) A h F hF m G hG
      have h2 : ((r * c).choose m * (G * F) : ℚ) ≤ p₁ * n := by
        refine hp₁.trans (mul_le_mul_of_nonneg_left ?_ hp₁0)
        rw [hn]; exact_mod_cast hτA
      refine le_trans ?_ h2
      exact_mod_cast h1
    have hx : ∀ x ∈ A, ((univ.filter (fun k : Fin r → Fin c => ¬ good addr A h m k x)).card : ℚ)
        ≤ (if x ∈ many then cK else 0) + p₂ * cK := by
      intro x hxA
      by_cases hxm : x ∈ many
      · rw [if_pos hxm]
        have : ((univ.filter (fun k : Fin r → Fin c => ¬ good addr A h m k x)).card : ℚ) ≤ cK := by
          rw [hcK]; exact_mod_cast card_le_univ _
        have : 0 ≤ p₂ * cK := by positivity
        linarith
      · rw [if_neg hxm, zero_add]
        have hfew : (univ.filter (fun β => heavy (blocks addr) A h β x)).card ≤ m - 1 := by
          have : ¬ m ≤ (univ.filter (fun β => heavy (blocks addr) A h β x)).card := by
            intro hle; exact hxm (mem_filter.mpr ⟨hxA, hle⟩)
          omega
        have heq : univ.filter (fun k : Fin r → Fin c => ¬ good addr A h m k x)
            = univ.filter (fun k : Fin r → Fin c =>
                (univ.filter (fun i => ¬ heavy (blocks addr) A h (idx i (k i)) x)).card ≤ 1) := by
          refine filter_congr (fun k _ => ?_)
          unfold good
          have : (univ.filter (fun β => heavy (blocks addr) A h β x)).card < m := by omega
          constructor
          · intro hng; by_contra hc2; exact hng ⟨this, by omega⟩
          · intro h1 hg; omega
        rw [heq]
        have := frac_bad_keys (idx (r := r) (c := c)) idx_inj
          (fun β => heavy (blocks addr) A h β x) hr hc (m - 1) hfew
        rw [div_le_iff₀ (by positivity), ← hcKr] at this
        simpa [p₂] using this
    calc ∑ k, (n - Gk k) = ∑ x ∈ A, ((univ.filter (fun k : Fin r → Fin c => ¬ good addr A h m k x)).card : ℚ) := by
          simp_rw [e1]; exact e2
      _ ≤ ∑ x ∈ A, ((if x ∈ many then cK else 0) + p₂ * cK) := sum_le_sum hx
      _ = cK * many.card + n * (p₂ * cK) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← hn, sum_ite_mem, sum_const, nsmul_eq_mul]
          have : A ∩ many = many := inter_eq_right.mpr (filter_subset _ _)
          rw [this]; ring
      _ ≤ cK * (p₁ * n) + n * (p₂ * cK) := by
          have := mul_le_mul_of_nonneg_left hmany hcKpos.le
          linarith
      _ = cK * n * (p₁ + p₂) := by ring
  -- assemble
  have hnum : (∑ x ∈ A, ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), dd k z (ext addr ℓ k z x))
      - (∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), ∑ v, dd k z v) * (n / L)
      = ∑ k : Fin r → Fin c, (∑ z, ∑ v, dd k z v * (mass hh (cq k) z v - Gk k / L)
          + ∑ z, ∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L)) := by
    have h1 : (∑ x ∈ A, ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), dd k z (ext addr ℓ k z x))
        = ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1),
            ∑ v, dd k z v * (mass hh (cq k) z v + mass hh (cr k) z v) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun z _ => hreal_k k z)
    have h2 : (∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), ∑ v, dd k z v) * (n / L)
        = ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), ∑ v, dd k z v * (n / L) := by
      simp_rw [sum_mul]
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun z _ => ?_)
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    ring
  have hreal : PSIC.KeyExpansion.realAvgQ (ext addr ℓ) A d
      = (∑ x ∈ A, ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), dd k z (ext addr ℓ k z x)) / (n * cK * cZ) := rfl
  have hideal : PSIC.KeyExpansion.idealAvgQ (Z := Str (r * b + ℓ - 1)) (κ := Fin r → Fin c) d
      = (∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), ∑ v, dd k z v) / (cK * cZ * L) := by
    unfold PSIC.KeyExpansion.idealAvgQ; rw [hL]
  rw [hreal, hideal]
  have hdiff : (∑ x ∈ A, ∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), dd k z (ext addr ℓ k z x)) / (n * cK * cZ)
      - (∑ k : Fin r → Fin c, ∑ z : Str (r * b + ℓ - 1), ∑ v, dd k z v) / (cK * cZ * L)
      = (∑ k : Fin r → Fin c, (∑ z, ∑ v, dd k z v * (mass hh (cq k) z v - Gk k / L)
          + ∑ z, ∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L))) / (n * cK * cZ) := by
    rw [← hnum]; field_simp; ring
  have hden : 0 < n * cK * cZ := mul_pos (mul_pos hnpos hcKpos) hcZpos
  rw [hdiff, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc _ ≤ ∑ k : Fin r → Fin c, (|∑ z, ∑ v, dd k z v * (mass hh (cq k) z v - Gk k / L)|
          + |∑ z, ∑ v, dd k z v * (mass hh (cr k) z v - (n - Gk k) / L)|) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => abs_add _ _))
    _ ≤ ∑ k : Fin r → Fin c, (cZ * n * t₀ + cZ * (n - Gk k)) :=
        sum_le_sum (fun k _ => add_le_add (hterm1 k) (hterm2 k))
    _ = cK * cZ * n * t₀ + cZ * ∑ k : Fin r → Fin c, (n - Gk k) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hcK, ← mul_sum]; ring
    _ ≤ cK * cZ * n * t₀ + cZ * (cK * n * (p₁ + r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1))) := by
        have := mul_le_mul_of_nonneg_left hbad hcZpos.le
        linarith
    _ = (p₁ + r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) + t₀) * (n * cK * cZ) := by ring
    _ ≤ ε * (n * cK * cZ) := mul_le_mul_of_nonneg_right hε hden.le

/-- Boolean form (`Extracts`). -/
theorem ext_extracts (ℓ : ℕ) [NeZero c] (h m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (F G : ℕ) (hF : ∀ w, (univ.filter (fun x : Str N => blocks addr x = w)).card ≤ F)
    (hG : ∀ I : Finset (Fin (r * c)), I.card = m →
      (∏ β, if β ∈ I then 2 ^ h else Fintype.card (Str b)) ≤ G)
    (τ : ℕ) (p₁ t₀ ε : ℚ)
    (hp₁ : ((r * c).choose m * (G * F) : ℚ) ≤ p₁ * τ) (hp₁0 : 0 ≤ p₁)
    (ht₀ : 0 ≤ t₀) (ht₀sq : (2 : ℚ) ^ ℓ * (r * r) ≤ t₀ ^ 2 * (2 ^ h * 2 ^ h))
    (hε : p₁ + r * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) + t₀ ≤ ε) :
    PSIC.KeyExpansion.Extracts (κ := Fin r → Fin c) (Z := Str (r * b + ℓ - 1))
      (ext addr ℓ) τ ε :=
  (ext_extractsQ addr ℓ h m hr hm F G hF hG τ p₁ t₀ ε hp₁ hp₁0 ht₀ ht₀sq hε).extracts

end Compose

/-! ## Helper bounds for instantiation -/

section Helpers

open PSIC.BoundedStorageStat (Str)

/-- Disjoint blocks: each fibre of the block map has at most
`2^{N - B b}` broadcasts (the unread tail). -/
theorem card_fiber_blocks {N r c b : ℕ} (addr : Fin (r * c) → Fin b → Fin N)
    (hinj : ∀ β t β' t', addr β t = addr β' t' → β = β' ∧ t = t') (w : Fin (r * c) → Str b) :
    (univ.filter (fun x : Str N => blocks addr x = w)).card ≤ 2 ^ (N - r * c * b) := by
  classical
  set Img := (univ : Finset (Fin (r * c) × Fin b)).image (fun p => addr p.1 p.2)
  have hImg : Img.card = r * c * b := by
    rw [card_image_of_injective _ (fun p q hpq => Prod.ext (hinj _ _ _ _ hpq).1 (hinj _ _ _ _ hpq).2)]
    simp
  set T := (univ : Finset (Fin N)) \ Img
  have hT : T.card = N - r * c * b := by
    rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin, hImg]
  have hinjOn : Set.InjOn (fun x : Str N => (fun j : T => x j))
      (univ.filter (fun x : Str N => blocks addr x = w) : Set (Str N)) := by
    intro x hx x' hx' hxx'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hx'
    funext j
    by_cases hj : j ∈ Img
    · obtain ⟨p, -, rfl⟩ := mem_image.mp hj
      have h1 := congrFun (congrFun hx p.1) p.2
      have h2 := congrFun (congrFun hx' p.1) p.2
      simp only [blocks] at h1 h2
      rw [h1, h2]
    · have := congrFun hxx' ⟨j, by simp [T, hj]⟩
      simpa using this
  calc _ ≤ (univ : Finset (T → Bool)).card :=
        card_le_card_of_injOn _ (fun _ _ => mem_coe.mpr (mem_univ _)) hinjOn
    _ = 2 ^ (N - r * c * b) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hT]

theorem prod_ite_mem_const {B : ℕ} (I : Finset (Fin B)) (a d : ℕ) :
    (∏ β, if β ∈ I then a else d) = a ^ I.card * d ^ (B - I.card) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
    filter_mem_eq_inter, univ_inter, card_sdiff (subset_univ I), card_univ, Fintype.card_fin]

end Helpers

end PSIC.BlockSampler
