import PSIC.KeyReuse

/-!
# A 192-bit sampling key for a 512-bit pad

The first 786,432 bits of a uniform million-bit broadcast are arranged into
48 rows of 16 blocks of 1,024 bits. Four secret bits per row select one
block. A late, independent 49,663-bit Toeplitz seed hashes the 49,152
sampled bits. See `docs/STRATIFIED_EXTRACTOR.md` for both profiles.
-/

namespace PSIC.StratifiedKey512

open PSIC.BoundedStorageStat (Str)
open PSIC.BlockSampler

/-- Block `β` (row-major), bit `t` sits at broadcast position `1024 β + t`. -/
def addr : Fin (48 * 16) → Fin 1024 → Fin 1000000 :=
  fun β t => ⟨β.val * 1024 + t.val, by have := β.isLt; have := t.isLt; omega⟩

theorem addr_inj (β : Fin (48 * 16)) (t : Fin 1024) (β' : Fin (48 * 16)) (t' : Fin 1024)
    (h : addr β t = addr β' t') : β = β' ∧ t = t' := by
  have hv := congrArg Fin.val h
  simp only [addr] at hv
  have := t.isLt; have := t'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Hash the selected 48 blocks to a 512-bit pad. -/
abbrev Ext := ext addr 512

/-- Strong extraction against rational tests in the unit interval. -/
theorem stratified_extractsQ :
    PSIC.KeyExpansion.ExtractsQ (κ := Fin 48 → Fin 16) (Z := Str (48 * 1024 + 512 - 1))
      Ext (2 ^ 949870) (1 / 2 ^ 130) := by
  refine ext_extractsQ addr 512 400 99 (by norm_num) (by norm_num)
    (2 ^ 213568) ((2 ^ 400) ^ 99 * (2 ^ 1024) ^ 669) ?hF ?hG (2 ^ 949870)
    (1 / 2 ^ 10878) (1 / 2 ^ 138) (1 / 2 ^ 130) ?hp₁ (by positivity) (by positivity) ?ht ?hε
  case hF =>
    intro w
    refine (card_fiber_blocks addr addr_inj w).trans (le_of_eq ?_)
    rw [show 1000000 - 48 * 16 * 1024 = 213568 by norm_num]
  case hG =>
    intro I hI
    rw [prod_ite_mem_const, hI, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      show 48 * 16 - 99 = 669 by norm_num]
  case hp₁ =>
    have hC : (((48 * 16).choose 99 : ℕ) : ℚ) ≤ 2 ^ 768 := by
      exact_mod_cast PSIC.StratifiedKey.choose_le_two_pow (48 * 16) 99 (by norm_num)
    have hGF : ((((2 ^ 400) ^ 99 * (2 ^ 1024) ^ 669 : ℕ) : ℚ) * ((2 ^ 213568 : ℕ) : ℚ))
        = (2 : ℚ) ^ 938224 := by
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        show 400 * 99 + 1024 * 669 + 213568 = 938224 by norm_num]
    have hrhs : (1 / (2 : ℚ) ^ 10878) * ((2 ^ 949870 : ℕ) : ℚ) = 2 ^ 768 * 2 ^ 938224 := by
      push_cast
      rw [← pow_add, show 949870 = 10878 + (768 + 938224) by norm_num, pow_add]
      field_simp
    rw [hGF, hrhs]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  case ht =>
    norm_num
  case hε =>
    norm_num

/-- One-use message-pair advantage with at most 50,000 stored bits. -/
theorem stratified_bsm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000) (f : Str 1000000 → σ)
    (D : σ → (Fin 48 → Fin 16) → Str (48 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob Ext f D m₁ - PSIC.KeyExpansion.prob Ext f D m₀| ≤ 1 / 2 ^ 128 := by
  have h := PSIC.KeyExpansion.bsm_of_extractor_params Ext (2 ^ 949870) 50000 (1 / 2 ^ 130)
    (1 / 2 ^ 130) (by positivity) stratified_extractsQ.extracts hσ ?hτ f D m₀ m₁
  · refine h.trans (le_of_eq ?_)
    norm_num
  · push_cast
    have e : (1 / (2 : ℚ) ^ 130) * 2 ^ 1000000 = 2 ^ 949870 * 2 ^ 50000 := by
      rw [show (1000000 : ℕ) = 130 + (949870 + 50000) by norm_num, pow_add, pow_add]
      field_simp
    exact e.ge

/-- Reuse the 192-bit key across fresh broadcasts and late public seeds. -/
theorem stratified_reuse {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000)
    (f : σ → List (Str (48 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 1000000 → σ)
    (D : σ → List (Str (48 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 48 → Fin 16) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P Ext f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P Ext f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  PSIC.KeyReuse.reuse_at_five_percent Ext stratified_extractsQ hσ f D ms ms' hlen st₀

end PSIC.StratifiedKey512
