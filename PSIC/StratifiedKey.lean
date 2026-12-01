import PSIC.BlockSampler
import Mathlib.Data.Nat.Choose.Sum

/-!
# A 200-bit secret for a 256-bit pad (draft PR #2, mechanized)

Parameters of `docs/STRATIFIED_EXTRACTOR.md` (draft PR #2):

* broadcast `N = 1,000,000` bits; the first `983,040` bits form 40 rows of
  32 consecutive blocks of 768 bits;
* secret key: one column per row, `Fin 40 → Fin 32` (200 bits);
* sample: the 40 selected blocks, 30,720 bits, bit index `row · 768 + bit`;
* public seed: 30,975 bits, chosen after storage; Toeplitz hash to 256 bits;
* heavy threshold `2^{-272}`, at most 107 heavy blocks.

Results:

* `stratified_extracts`: the construction is a strong extractor for every
  flat source of size `≥ 2^949870`, with error `≤ 2^{-130}`
  (`KeyExpansion.Extracts`). This is the PR's `FlatSourceGuarantee`.
* `stratified_bsm`: against any adversary storing at most 50,000 bits,
  every pair of 256-bit messages is distinguished with advantage
  `≤ 2^{-128}`. **200 secret bits protect a 256-bit message**: key expansion.

The error budget differs slightly from the PR's write-up: step 3 is bounded
with `r² = 1600` pairs instead of `C(40,2) = 780`, and the hashing term is
taken without the factor `½`. Both bounds still fit: total
`2^{-2158} + 40 (107/1248)^{39} + 2^{-138} < 2^{-130}`.

Index conventions agree with the PR's `StratifiedExtractor.lean`:
`address row col bit = (row·32 + col)·768 + bit` and the Toeplitz entry
for output `i`, sample bit `j` is seed bit `j + 255 − i`.
-/

namespace PSIC.StratifiedKey

open Finset
open PSIC.BoundedStorageStat (Str)
open PSIC.BlockSampler

/-- Block `β` (row-major), bit `t` sits at broadcast position `768 β + t`. -/
def addr : Fin (40 * 32) → Fin 768 → Fin 1000000 :=
  fun β t => ⟨β.val * 768 + t.val, by have := β.isLt; have := t.isLt; omega⟩

theorem addr_inj (β : Fin (40 * 32)) (t : Fin 768) (β' : Fin (40 * 32)) (t' : Fin 768)
    (h : addr β t = addr β' t') : β = β' ∧ t = t' := by
  have hv := congrArg Fin.val h
  simp only [addr] at hv
  have := t.isLt; have := t'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem choose_le_two_pow (n k : ℕ) (hk : k ≤ n) : n.choose k ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  exact single_le_sum (f := fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The extractor: Toeplitz hash (256 output bits) of the keyed sample. -/
abbrev Ext := ext addr 256

/-- **The PR's `FlatSourceGuarantee`**, against `[0,1]`-valued tests. -/
theorem stratified_extractsQ :
    PSIC.KeyExpansion.ExtractsQ (κ := Fin 40 → Fin 32) (Z := Str (40 * 768 + 256 - 1))
      Ext (2 ^ 949870) (1 / 2 ^ 130) := by
  refine ext_extractsQ addr 256 272 108 (by norm_num) (by norm_num)
    (2 ^ 16960) ((2 ^ 272) ^ 108 * (2 ^ 768) ^ 1172) ?hF ?hG (2 ^ 949870)
    (1 / 2 ^ 2158) (1 / 2 ^ 138) (1 / 2 ^ 130) ?hp₁ (by positivity) (by positivity) ?ht ?hε
  case hF =>
    intro w
    refine (card_fiber_blocks addr addr_inj w).trans (le_of_eq ?_)
    rw [show 1000000 - 40 * 32 * 768 = 16960 by norm_num]
  case hG =>
    intro I hI
    rw [prod_ite_mem_const, hI, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      show 40 * 32 - 108 = 1172 by norm_num]
  case hp₁ =>
    have hC : (((40 * 32).choose 108 : ℕ) : ℚ) ≤ 2 ^ 1280 := by
      exact_mod_cast choose_le_two_pow (40 * 32) 108 (by norm_num)
    have hGF : ((((2 ^ 272) ^ 108 * (2 ^ 768) ^ 1172 : ℕ) : ℚ) * ((2 ^ 16960 : ℕ) : ℚ))
        = (2 : ℚ) ^ 946432 := by
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
        show 272 * 108 + 768 * 1172 + 16960 = 946432 by norm_num]
    have hrhs : (1 / (2 : ℚ) ^ 2158) * ((2 ^ 949870 : ℕ) : ℚ) = 2 ^ 1280 * 2 ^ 946432 := by
      push_cast
      rw [← pow_add, show 949870 = 2158 + (1280 + 946432) by norm_num, pow_add]
      field_simp
    rw [hGF, hrhs]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  case ht =>
    norm_num
  case hε =>
    norm_num

/-- **The PR's `FlatSourceGuarantee`** (Boolean distinguishers). -/
theorem stratified_extracts :
    PSIC.KeyExpansion.Extracts (κ := Fin 40 → Fin 32) (Z := Str (40 * 768 + 256 - 1))
      Ext (2 ^ 949870) (1 / 2 ^ 130) :=
  stratified_extractsQ.extracts

/-- **Key expansion, end to end.** A 200-bit secret key encrypts a 256-bit
message. Against any adversary that stores at most 50,000 bits of the
million-bit broadcast (any storage function, any distinguisher, the key and
the public seed disclosed afterwards), every pair of messages is
distinguished with advantage at most `2^{-128}`. -/
theorem stratified_bsm {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2 ^ 50000) (f : Str 1000000 → σ)
    (D : σ → (Fin 40 → Fin 32) → Str (40 * 768 + 256 - 1) → (Fin 256 → Bool) → Bool)
    (m₀ m₁ : Fin 256 → Bool) :
    |PSIC.KeyExpansion.prob Ext f D m₁ - PSIC.KeyExpansion.prob Ext f D m₀| ≤ 1 / 2 ^ 128 := by
  have h := PSIC.KeyExpansion.bsm_of_extractor_params Ext (2 ^ 949870) 50000 (1 / 2 ^ 130)
    (1 / 2 ^ 130) (by positivity) stratified_extracts hσ ?hτ f D m₀ m₁
  · refine h.trans (le_of_eq ?_)
    norm_num
  · push_cast
    have e : (1 / (2 : ℚ) ^ 130) * 2 ^ 1000000 = 2 ^ 949870 * 2 ^ 50000 := by
      rw [show (1000000 : ℕ) = 130 + (949870 + 50000) by norm_num, pow_add, pow_add]
      field_simp
    exact e.ge

end PSIC.StratifiedKey
