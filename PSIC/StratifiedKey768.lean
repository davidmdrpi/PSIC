import PSIC.StratifiedKey512

/-! A 768-bit strong extractor on the 192-bit-key lab layout for record authentication. -/
namespace PSIC.StratifiedKey768
open PSIC.BoundedStorageStat (Str)
open PSIC.BlockSampler
open PSIC.StratifiedKey512 (addr addr_inj)

/-- Hash the selected 48 blocks to a 768-bit pad. -/
abbrev Ext := ext addr 768

/-- Strong extraction against rational tests in the unit interval. -/
theorem stratified_extractsQ :
    PSIC.KeyExpansion.ExtractsQ (κ := Fin 48 → Fin 16) (Z := Str (48 * 1024 + 768 - 1))
      Ext (2 ^ 949870) (1 / 2 ^ 130) := by
  refine ext_extractsQ addr 768 523 102 (by norm_num) (by norm_num)
    (2 ^ 213568) ((2 ^ 523) ^ 102 * (2 ^ 1024) ^ 666) ?hF ?hG (2 ^ 949870)
    (1 / 2 ^ 204) (1 / 2 ^ 133) (1 / 2 ^ 130) ?hp₁ (by positivity) (by positivity) ?ht ?hε
  case hF =>
    intro w
    refine (card_fiber_blocks addr addr_inj w).trans (le_of_eq ?_)
    rw [show 1000000 - 48 * 16 * 1024 = 213568 by norm_num]
  case hG =>
    intro I hI
    rw [prod_ite_mem_const, hI, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      show 48 * 16 - 102 = 666 by norm_num]
  case hp₁ =>
    have hC : (((48 * 16).choose 102 : ℕ) : ℚ) ≤ 2 ^ 768 := by
      exact_mod_cast PSIC.StratifiedKey.choose_le_two_pow (48 * 16) 102 (by norm_num)
    have hGF : ((((2 ^ 523) ^ 102 * (2 ^ 1024) ^ 666 : ℕ) : ℚ) * ((2 ^ 213568 : ℕ) : ℚ))
        = (2 : ℚ) ^ 948898 := by
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        show 523 * 102 + 1024 * 666 + 213568 = 948898 by norm_num]
    have hrhs : (1 / (2 : ℚ) ^ 204) * ((2 ^ 949870 : ℕ) : ℚ) = 2 ^ 768 * 2 ^ 948898 := by
      push_cast
      rw [← pow_add, show 949870 = 204 + (768 + 948898) by norm_num, pow_add]
      field_simp
    rw [hGF, hrhs]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  case ht =>
    norm_num
  case hε =>
    norm_num

/-- Two-sided one-round replacement, for active continuations. -/
theorem one_round_distance {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000) (f : Str 1000000 → σ)
    (g : σ → (Fin 48 → Fin 16) → Str (48 * 1024 + 768 - 1) → (Fin 768 → Bool) → ℚ)
    (hg : ∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) :
    |PSIC.KeyReuse.probQ Ext f g - PSIC.KeyReuse.idealQ f g| ≤ 1 / 2 ^ 129 := by
  have h := PSIC.KeyReuse.one_round Ext (2 ^ 949870) (1 / 2 ^ 130)
    (by positivity) stratified_extractsQ f g hg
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
  have hs : (1:ℚ)/2^130 + 1/2^130 = 1/2^129 := by norm_num
  linarith only [h, hfrac, hs]

/-- Any bounded one-round acceptance test transfers from an ideal independent pad
to the extracted pad at additive cost at most 2^-129. -/
theorem accepted_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000) (f : Str 1000000 → σ)
    (g : σ → (Fin 48 → Fin 16) → Str (48 * 1024 + 768 - 1) → (Fin 768 → Bool) → ℚ)
    (hg : ∀ s k z v, 0 ≤ g s k z v ∧ g s k z v ≤ 1) {B : ℚ}
    (hi : PSIC.KeyReuse.idealQ f g ≤ B) : PSIC.KeyReuse.probQ Ext f g ≤ B + 1 / 2 ^ 129 := by
  have h := one_round_distance hσ f g hg
  have hu := (abs_le.mp h).2
  linarith only [hu, hi]

end PSIC.StratifiedKey768
