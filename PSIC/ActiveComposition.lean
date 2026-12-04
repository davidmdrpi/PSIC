import PSIC.KeyReuse

/-! Chronological composition with arbitrary adaptive, key-independent history
updates. A real round and an ideal round may expose different feedback. The
only one-round premise is closeness for every bounded continuation; it is
instantiated for the concrete record MAC in ActiveRecord. -/
namespace PSIC.ActiveComposition
open Finset PSIC.KeyReuse
open PSIC.BoundedStorageStat (Str ind card_str)
variable {N ℓ : ℕ} {κ Z σ H : Type*}
  [Fintype κ] [Nonempty κ] [Fintype Z] [Nonempty Z]
  [Fintype σ] [DecidableEq σ]
  (Ext : κ → Z → Str N → (Fin ℓ → Bool))
  (f : σ → H → Str N → σ)
  (realStep idealStep : σ → H → Z → (Fin ℓ → Bool) → H)
  (D : σ → H → κ → Bool)

/-- Expected output of the distinguisher over the remaining rounds, for a
fixed key `k`, current memory `st` and public transcript `tr`. Each round is
`(unit label, ideal?)`: an ideal round uses a uniform pad. -/
def val (k : κ) : List (Unit × Bool) → σ → H → ℚ
  | [], st, tr => ind (D st tr k)
  | (_, false) :: rs, st, tr =>
      (∑ R : Str N, ∑ z : Z, val k rs (f st tr R) (realStep (f st tr R) tr z (Ext k z R))) /
        ((2 : ℚ) ^ N * Fintype.card Z)
  | (_, true) :: rs, st, tr =>
      (∑ R : Str N, ∑ z : Z, ∑ u : Fin ℓ → Bool, val k rs (f st tr R) (idealStep (f st tr R) tr z u)) /
        ((2 : ℚ) ^ N * Fintype.card Z * 2 ^ ℓ)

/-- Probability that `D` outputs `true`, over a uniform key and all rounds,
from initial memory `st₀`. -/
def P (rs : List (Unit × Bool)) (st₀ : σ) (tr₀ : H) : ℚ :=
  (∑ k : κ, val Ext f realStep idealStep D k rs st₀ tr₀) / Fintype.card κ

theorem val_bounds (k : κ) :
    ∀ (rs : List (Unit × Bool)) (st : σ) (tr : H),
      0 ≤ val Ext f realStep idealStep D k rs st tr ∧ val Ext f realStep idealStep D k rs st tr ≤ 1 := by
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
        val Ext f realStep idealStep D k rs (f st tr R) (realStep (f st tr R) tr z (Ext k z R))) (fun R z => ih _ _)
      rw [hcN] at h1
      have hden : (0 : ℚ) < 2 ^ N * Fintype.card Z := by positivity
      exact ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr h1⟩
    | true =>
      obtain ⟨h0, h1⟩ := sum3_bounds (fun (R : Str N) (z : Z) (u : Fin ℓ → Bool) =>
        val Ext f realStep idealStep D k rs (f st tr R) (idealStep (f st tr R) tr z u)) (fun R z u => ih _ _)
      have hcL : (Fintype.card (Fin ℓ → Bool) : ℚ) = 2 ^ ℓ := by simp [Fintype.card_fun]
      rw [hcN, hcL] at h1
      have hden : (0 : ℚ) < 2 ^ N * Fintype.card Z * 2 ^ ℓ := by positivity
      exact ⟨div_nonneg h0 hden.le, (div_le_one hden).mpr h1⟩

/-- Averaging over the key commutes with a round whose pad is uniform. -/
theorem avg_key_ideal (m : Unit) (rs : List (Unit × Bool)) (st : σ)
    (tr : H) :
    (∑ k : κ, val Ext f realStep idealStep D k ((m, true) :: rs) st tr) / Fintype.card κ
      = (∑ R : Str N, ∑ z : Z, ∑ u : Fin ℓ → Bool,
          (∑ k : κ, val Ext f realStep idealStep D k rs (f st tr R) (idealStep (f st tr R) tr z u)) / Fintype.card κ) /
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
theorem avg_key_real (m : Unit) (rs : List (Unit × Bool)) (st : σ)
    (tr : H) :
    (∑ k : κ, val Ext f realStep idealStep D k ((m, false) :: rs) st tr) / Fintype.card κ
      = probQ Ext (f st tr) (fun s k z v => val Ext f realStep idealStep D k rs s (realStep s tr z v)) := by
  simp only [val, probQ]
  rw [← sum_div, div_div]
  congr 1
  · rw [sum_comm]
  · ring

theorem avg_key_ideal_one (m : Unit) (rs : List (Unit × Bool)) (st : σ)
    (tr : H) :
    (∑ k : κ, val Ext f realStep idealStep D k ((m, true) :: rs) st tr) / Fintype.card κ
      = idealQ (f st tr) (fun s k z v => val Ext f realStep idealStep D k rs s (idealStep s tr z v)) := by
  simp only [val, idealQ]
  rw [← sum_div, div_div]
  congr 1
  · rw [sum_comm]
  · ring

/-- **Hybrid step.** After any prefix of ideal rounds, replacing one real
round by an ideal one changes the probability by at most `ε₁`, the
one-round real-versus-ideal bound. -/
theorem step (ε₁ : ℚ)
    (hone : ∀ (st : σ) (tr : H) (V : σ → κ → H → ℚ),
      (∀ s k h, 0 ≤ V s k h ∧ V s k h ≤ 1) →
      |probQ Ext (f st tr) (fun s k z v => V s k (realStep s tr z v)) -
        idealQ (f st tr) (fun s k z v => V s k (idealStep s tr z v))| ≤ ε₁) :
    ∀ (pre : List Unit) (m : Unit) (post : List (Unit × Bool))
      (st : σ) (tr : H),
      |(∑ k : κ, val Ext f realStep idealStep D k (pre.map (·, true) ++ (m, false) :: post) st tr) / Fintype.card κ
        - (∑ k : κ, val Ext f realStep idealStep D k (pre.map (·, true) ++ (m, true) :: post) st tr) / Fintype.card κ|
        ≤ ε₁ := by
  intro pre
  induction pre with
  | nil =>
    intro m post st tr
    simp only [List.map_nil, List.nil_append]
    rw [avg_key_real, avg_key_ideal_one]
    exact hone st tr (fun s k h => val Ext f realStep idealStep D k post s h)
      (fun s k h => val_bounds Ext f realStep idealStep D k post s h)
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
def hyb (ms : List Unit) (j : ℕ) : List (Unit × Bool) :=
  (ms.take j).map (·, true) ++ (ms.drop j).map (·, false)

theorem hyb_split (ms : List Unit) (j : ℕ) (hj : j < ms.length) :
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
    (hone : ∀ (st : σ) (tr : H) (V : σ → κ → H → ℚ),
      (∀ s k h, 0 ≤ V s k h ∧ V s k h ≤ 1) →
      |probQ Ext (f st tr) (fun s k z v => V s k (realStep s tr z v)) -
        idealQ (f st tr) (fun s k z v => V s k (idealStep s tr z v))| ≤ ε₁)
    (ms : List Unit) (st₀ : σ) (tr₀ : H) :
    |P Ext f realStep idealStep D (ms.map (·, false)) st₀ tr₀ - P Ext f realStep idealStep D (ms.map (·, true)) st₀ tr₀| ≤ ms.length * ε₁ := by
  have h0 : hyb ms 0 = ms.map (·, false) := by simp [hyb]
  have hT : hyb ms ms.length = ms.map (·, true) := by simp [hyb]
  rw [← h0, ← hT, ← sum_range_sub' (fun j => P Ext f realStep idealStep D (hyb ms j) st₀ tr₀)]
  calc _ ≤ ∑ j ∈ range ms.length, |P Ext f realStep idealStep D (hyb ms j) st₀ tr₀ - P Ext f realStep idealStep D (hyb ms (j + 1)) st₀ tr₀| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range ms.length, ε₁ := by
        refine sum_le_sum (fun j hj => ?_)
        obtain ⟨e1, e2⟩ := hyb_split ms j (mem_range.mp hj)
        unfold P
        rw [e1, e2]
        exact step Ext f realStep idealStep D ε₁ hone _ _ _ _ _
    _ = ms.length * ε₁ := by rw [sum_const, card_range, nsmul_eq_mul]


/-- The all-ideal game does not evaluate the real transition at all. -/
theorem ideal_independent (other : σ → H → Z → (Fin ℓ → Bool) → H)
    (ms : List Unit) (st : σ) (h : H) :
    P Ext f realStep idealStep D (ms.map (·, true)) st h =
      P Ext f other idealStep D (ms.map (·, true)) st h := by
  have hv : ∀ (rs : List Unit) (k : κ) (s : σ) (tr : H),
      val Ext f realStep idealStep D k (rs.map (·, true)) s tr =
      val Ext f other idealStep D k (rs.map (·, true)) s tr := by
    intro rs
    induction rs with
    | nil => intros; rfl
    | cons r rs ih =>
      intro k s tr
      simp only [List.map_cons, val]
      simp_rw [ih]
  unfold P
  simp_rw [hv]

/-- An invariant of ideal transitions rules out the corresponding bad event. -/
theorem ideal_zero (clean : H → Prop)
    (hstep : ∀ s h z v, clean h → clean (idealStep s h z v))
    (hD : ∀ s h k, clean h → D s h k = false)
    (ms : List Unit) (st : σ) (h : H) (hc : clean h) :
    P Ext f realStep idealStep D (ms.map (·, true)) st h = 0 := by
  have hv : ∀ (rs : List Unit) (k : κ) (s : σ) (tr : H), clean tr →
      val Ext f realStep idealStep D k (rs.map (·, true)) s tr = 0 := by
    intro rs
    induction rs with
    | nil => intro k s tr ht; simp [val, hD s tr k ht, ind]
    | cons r rs ih =>
      intro k s tr ht
      simp only [List.map_cons, val]
      have hz : ∀ (R : Str N) (z : Z) (v : Fin ℓ → Bool),
          val Ext f realStep idealStep D k (rs.map (·, true)) (f s tr R)
            (idealStep (f s tr R) tr z v) = 0 :=
        fun R z v => ih k _ _ (hstep _ tr z v ht)
      simp_rw [hz]
      simp only [sum_const_zero, zero_div]
  unfold P
  simp_rw [hv ms _ st h hc]
  simp only [sum_const_zero, zero_div]

/-- A message selected after storage can shift a uniform pad without changing
any bounded continuation's ideal expectation. -/
theorem idealQ_xor (F : Str N → σ) (m : σ → Z → (Fin ℓ → Bool))
    (g : σ → κ → Z → (Fin ℓ → Bool) → ℚ) :
    idealQ F (fun s k z v => g s k z (PSIC.KeyExpansion.xorVec (m s z) v)) = idealQ F g := by
  unfold idealQ
  congr 1
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  exact PSIC.KeyExpansion.sum_xor_shift (m (F R) z) (g (F R) k z)

end PSIC.ActiveComposition
