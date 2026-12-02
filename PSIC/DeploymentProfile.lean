import PSIC.StratifiedKey512

/-!
# Deployment-scale profiles

The stratified sampler of `BlockSampler` is parametric. This file states it
once, for any broadcast length `N`, storage bound `s`, `r` rows of `c` blocks
of `b` bits, and an `ℓ`-bit Toeplitz pad, under hypotheses that are plain
arithmetic on natural numbers. Concrete deployment profiles then only have to
check those numbers.

* `profile_extractsQ`: strong extraction with error `2^-130` from every flat
  source of size `2^(N - s - 130)`.
* `profile_bsm`: one use against any adversary storing at most `s` bits:
  message-pair advantage `≤ 2^-128`.
* `profile_reuse`: one key over `T` fresh broadcasts and late seeds, with
  adaptive storage carried between rounds: advantage `≤ T · 2^-128`.

The hypotheses, with `e₁, e₂, e₃` the exponents of the three error terms:

* `H₁` (heavy blocks): `r c + e₁ + s + 130 + m h ≤ m b`. The `N - r c b`
  bits outside the blocks cancel, so `N` can be arbitrarily large at fixed
  honest work `r b`.
* `H₂` (selection): `r (m-1)^(r-1) 2^e₂ ≤ ((r-1) c)^(r-1)`.
* `H₃` (hashing): `2^ℓ r² 2^(2 e₃) ≤ 2^(2 h)`.
* `H₄`: `2^-e₁ + 2^-e₂ + 2^-e₃ ≤ 2^-130`.

`scripts/deployment_params.py` solves the same inequalities with exact
integers and generated the instances at the end of this file.
-/

namespace PSIC.DeploymentProfile

open Finset
open PSIC.BoundedStorageStat (Str)
open PSIC.BlockSampler

/-- Row-major block layout in the first `r c b` bits of an `N`-bit broadcast. -/
def layout {N r c b : ℕ} (hN : r * c * b ≤ N) : Fin (r * c) → Fin b → Fin N :=
  fun β t => ⟨β.val * b + t.val, by
    have hβ : β.val + 1 ≤ r * c := β.isLt
    calc β.val * b + t.val < β.val * b + b := Nat.add_lt_add_left t.isLt _
      _ = (β.val + 1) * b := by ring
      _ ≤ (r * c) * b := Nat.mul_le_mul_right _ hβ
      _ ≤ N := hN⟩

theorem layout_inj {N r c b : ℕ} (hN : r * c * b ≤ N) (β : Fin (r * c)) (t : Fin b)
    (β' : Fin (r * c)) (t' : Fin b) (h : layout hN β t = layout hN β' t') : β = β' ∧ t = t' := by
  have hv : β.val * b + t.val = β'.val * b + t'.val := congrArg Fin.val h
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have hdiv : ∀ (x : ℕ) (y : Fin b), (x * b + y.val) / b = x := fun x y => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt y.isLt, zero_add]
  have hmod : ∀ (x : ℕ) (y : Fin b), (x * b + y.val) % b = y.val := fun x y => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · rw [← hdiv β.val t, hv, hdiv]
  · rw [← hmod β.val t, hv, hmod]

/-- The deployment extractor: Toeplitz hash of the keyed sample. -/
abbrev Ext {N r c b : ℕ} (hN : r * c * b ≤ N) (ℓ : ℕ) := ext (layout hN) ℓ

/-- Exponent bookkeeping for the heavy-block count. -/
theorem heavy_exponent {N r c b : ℕ} (hN : r * c * b ≤ N) (hb m s e₁ : ℕ) (hmrc : m ≤ r * c)
    (H₁ : r * c + e₁ + s + 130 + m * hb ≤ m * b) :
    r * c + (hb * m + b * (r * c - m) + (N - r * c * b)) + e₁ ≤ N - s - 130 := by
  have h1 : b * (r * c - m) + m * b = r * c * b := by
    rw [Nat.mul_sub, Nat.mul_comm b (r * c), Nat.mul_comm m b]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left b hmrc |>.trans (le_of_eq (Nat.mul_comm b (r * c))))
  have h2 : hb * m = m * hb := Nat.mul_comm _ _
  omega

theorem profile_extractsQ {N r c b : ℕ} (hN : r * c * b ≤ N) (ℓ hb m s e₁ e₂ e₃ : ℕ)
    [NeZero c] (hr : 2 ≤ r) (hm : 1 ≤ m) (hmrc : m ≤ r * c)
    (H₁ : r * c + e₁ + s + 130 + m * hb ≤ m * b)
    (H₂ : r * (m - 1) ^ (r - 1) * 2 ^ e₂ ≤ ((r - 1) * c) ^ (r - 1))
    (H₃ : 2 ^ ℓ * (r * r) * 2 ^ (2 * e₃) ≤ 2 ^ (2 * hb))
    (H₄ : (1 : ℚ) / 2 ^ e₁ + 1 / 2 ^ e₂ + 1 / 2 ^ e₃ ≤ 1 / 2 ^ 130) :
    PSIC.KeyExpansion.ExtractsQ (κ := Fin r → Fin c) (Z := Str (r * b + ℓ - 1))
      (Ext hN ℓ) (2 ^ (N - s - 130)) (1 / 2 ^ 130) := by
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hE := heavy_exponent hN hb m s e₁ hmrc H₁
  refine ext_extractsQ (layout hN) ℓ hb m hr hm (2 ^ (N - r * c * b))
    ((2 ^ hb) ^ m * (2 ^ b) ^ (r * c - m)) ?hF ?hG (2 ^ (N - s - 130))
    (1 / 2 ^ e₁) (1 / 2 ^ e₃) (1 / 2 ^ 130) ?hp₁ (by positivity) (by positivity) ?ht ?hε
  case hF =>
    exact fun w => card_fiber_blocks (layout hN) (layout_inj hN) w
  case hG =>
    intro I hI
    rw [prod_ite_mem_const, hI, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  case hp₁ =>
    have hC : (((r * c).choose m : ℕ) : ℚ) ≤ 2 ^ (r * c) := by
      exact_mod_cast PSIC.StratifiedKey.choose_le_two_pow (r * c) m hmrc
    have hGF : ((((2 ^ hb) ^ m * (2 ^ b) ^ (r * c - m) : ℕ) : ℚ) * ((2 ^ (N - r * c * b) : ℕ) : ℚ))
        = (2 : ℚ) ^ (hb * m + b * (r * c - m) + (N - r * c * b)) := by
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    have hpow : (2 : ℚ) ^ (r * c) * 2 ^ (hb * m + b * (r * c - m) + (N - r * c * b)) * 2 ^ e₁
        ≤ 2 ^ (N - s - 130) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hE
    rw [hGF]
    push_cast
    calc (((r * c).choose m : ℕ) : ℚ) * 2 ^ (hb * m + b * (r * c - m) + (N - r * c * b))
        ≤ 2 ^ (r * c) * 2 ^ (hb * m + b * (r * c - m) + (N - r * c * b)) :=
          mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ 1 / 2 ^ e₁ * 2 ^ (N - s - 130) := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          exact hpow
  case ht =>
    have h3 : ((2 ^ ℓ * (r * r) * 2 ^ (2 * e₃) : ℕ) : ℚ) ≤ ((2 ^ (2 * hb) : ℕ) : ℚ) := by
      exact_mod_cast H₃
    push_cast at h3
    rw [div_pow, one_pow, ← pow_add, ← two_mul, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity), ← pow_mul, mul_comm e₃ 2]
    exact h3
  case hε =>
    have hr1 : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < r - 1 by omega)
    have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hA : (0 : ℚ) < (((r - 1 : ℕ) : ℚ) * c) ^ (r - 1) := pow_pos (mul_pos hr1 hc0) _
    have h2 : (r : ℚ) * (((m - 1 : ℕ) : ℚ) / ((r - 1 : ℕ) * c)) ^ (r - 1) ≤ 1 / 2 ^ e₂ := by
      have h2' : ((r * (m - 1) ^ (r - 1) * 2 ^ e₂ : ℕ) : ℚ) ≤ ((((r - 1) * c) ^ (r - 1) : ℕ) : ℚ) :=
        Nat.cast_le.mpr H₂
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2'
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ hA (by positivity), one_mul]
      exact h2'
    linarith

theorem profile_bsm {N r c b : ℕ} (hN : r * c * b ≤ N) (ℓ hb m s e₁ e₂ e₃ : ℕ)
    [NeZero c] (hr : 2 ≤ r) (hm : 1 ≤ m) (hmrc : m ≤ r * c) (hs : s + 130 ≤ N)
    (H₁ : r * c + e₁ + s + 130 + m * hb ≤ m * b)
    (H₂ : r * (m - 1) ^ (r - 1) * 2 ^ e₂ ≤ ((r - 1) * c) ^ (r - 1))
    (H₃ : 2 ^ ℓ * (r * r) * 2 ^ (2 * e₃) ≤ 2 ^ (2 * hb))
    (H₄ : (1 : ℚ) / 2 ^ e₁ + 1 / 2 ^ e₂ + 1 / 2 ^ e₃ ≤ 1 / 2 ^ 130)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ s) (f : Str N → σ)
    (D : σ → (Fin r → Fin c) → Str (r * b + ℓ - 1) → (Fin ℓ → Bool) → Bool)
    (m₀ m₁ : Fin ℓ → Bool) :
    |PSIC.KeyExpansion.prob (Ext hN ℓ) f D m₁ - PSIC.KeyExpansion.prob (Ext hN ℓ) f D m₀|
      ≤ 1 / 2 ^ 128 := by
  have hX := profile_extractsQ hN ℓ hb m s e₁ e₂ e₃ hr hm hmrc H₁ H₂ H₃ H₄
  have h := PSIC.KeyExpansion.bsm_of_extractor_params (Ext hN ℓ) (2 ^ (N - s - 130)) s
    (1 / 2 ^ 130) (1 / 2 ^ 130) (by positivity) hX.extracts hσ ?hτ f D m₀ m₁
  · refine h.trans (le_of_eq ?_)
    norm_num
  · push_cast
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_assoc, ← pow_add, ← pow_add]
    exact le_of_eq (congrArg _ (by omega))

theorem profile_reuse {N r c b : ℕ} (hN : r * c * b ≤ N) (ℓ hb m s e₁ e₂ e₃ : ℕ)
    [NeZero c] (hr : 2 ≤ r) (hm : 1 ≤ m) (hmrc : m ≤ r * c) (hs : s + 130 ≤ N)
    (H₁ : r * c + e₁ + s + 130 + m * hb ≤ m * b)
    (H₂ : r * (m - 1) ^ (r - 1) * 2 ^ e₂ ≤ ((r - 1) * c) ^ (r - 1))
    (H₃ : 2 ^ ℓ * (r * r) * 2 ^ (2 * e₃) ≤ 2 ^ (2 * hb))
    (H₄ : (1 : ℚ) / 2 ^ e₁ + 1 / 2 ^ e₂ + 1 / 2 ^ e₃ ≤ 1 / 2 ^ 130)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ s)
    (f : σ → List (Str (r * b + ℓ - 1) × (Fin ℓ → Bool)) → Str N → σ)
    (D : σ → List (Str (r * b + ℓ - 1) × (Fin ℓ → Bool)) → (Fin r → Fin c) → Bool)
    (ms ms' : List (Fin ℓ → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext hN ℓ) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext hN ℓ) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 := by
  have hX := profile_extractsQ hN ℓ hb m s e₁ e₂ e₃ hr hm hmrc H₁ H₂ H₃ H₄
  have h1 := PSIC.KeyReuse.reuse_advantage_le (Ext hN ℓ) f D (2 ^ (N - s - 130)) (1 / 2 ^ 130)
    (by positivity) hX ms ms' hlen st₀
  refine h1.trans ?_
  have hσ' : (Fintype.card σ : ℚ) ≤ 2 ^ s := by exact_mod_cast hσ
  have hfrac : (Fintype.card σ * ((2 ^ (N - s - 130) : ℕ) : ℚ)) / (2 : ℚ) ^ N ≤ 1 / 2 ^ 130 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    calc (Fintype.card σ : ℚ) * 2 ^ (N - s - 130) * 2 ^ 130 ≤ 2 ^ s * 2 ^ (N - s - 130) * 2 ^ 130 := by
          gcongr
      _ = 2 ^ N := by rw [← pow_add, ← pow_add]; exact congrArg _ (by omega)
  have hlen0 : (0 : ℚ) ≤ ms.length := by positivity
  calc 2 * ms.length * (1 / 2 ^ 130 + (Fintype.card σ * ((2 ^ (N - s - 130) : ℕ) : ℚ)) / 2 ^ N)
      ≤ 2 * ms.length * (1 / 2 ^ 130 + 1 / 2 ^ 130) := by gcongr
    _ = (ms.length : ℚ) / 2 ^ 128 := by ring

/-! ## Deployment profiles

Generated by `scripts/deployment_params.py --write-lean`; `--check-lean` (run in
CI) confirms they match the solver. Each profile gives a one-use theorem and a
key-reuse theorem. -/

-- BEGIN GENERATED PROFILES

/-- 50,000-bit (lab) adversary storing 5% of the broadcast: 1,000,000 broadcast bits (125 KB), 40 rows of 24 blocks of 1,024 bits; honest reads 5,120 bytes. -/
theorem lab_5_layout : 40 * 24 * 1024 ≤ 1000000 := by norm_num

theorem lab_5_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 50000)
    (f : Str 1000000 → σ) (D : σ → (Fin 40 → Fin 24) → Str (40 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext lab_5_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext lab_5_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm lab_5_layout 512 394 82 50000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem lab_5_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 50000)
    (f : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 1000000 → σ)
    (D : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 40 → Fin 24) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext lab_5_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext lab_5_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse lab_5_layout 512 394 82 50000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 TB adversary storing 5% of the broadcast: 160,000,000,000,000 broadcast bits (20 TB), 40 rows of 3,906,250,000 blocks of 1,024 bits; honest reads 5,120 bytes. -/
theorem tb_5_layout : 40 * 3906250000 * 1024 ≤ 160000000000000 := by norm_num

theorem tb_5_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : Str 160000000000000 → σ) (D : σ → (Fin 40 → Fin 3906250000) → Str (40 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext tb_5_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext tb_5_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm tb_5_layout 512 394 12946428572 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem tb_5_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 160000000000000 → σ)
    (D : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 40 → Fin 3906250000) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext tb_5_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext tb_5_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse tb_5_layout 512 394 12946428572 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 TB adversary storing 25% of the broadcast: 32,000,000,000,000 broadcast bits (4 TB), 110 rows of 284,090,909 blocks of 1,024 bits; honest reads 14,080 bytes. -/
theorem tb_25_layout : 110 * 284090909 * 1024 ≤ 32000000000000 := by norm_num

theorem tb_25_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : Str 32000000000000 → σ) (D : σ → (Fin 110 → Fin 284090909) → Str (110 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext tb_25_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext tb_25_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm tb_25_layout 512 395 12768282990 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem tb_25_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 32000000000000 → σ)
    (D : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 110 → Fin 284090909) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext tb_25_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext tb_25_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse tb_25_layout 512 395 12768282990 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 TB adversary storing 50% of the broadcast: 16,000,000,000,000 broadcast bits (2 TB), 206 rows of 37,924,757 blocks of 2,048 bits; honest reads 52,736 bytes. -/
theorem tb_50_layout : 206 * 37924757 * 2048 ≤ 16000000000000 := by norm_num

theorem tb_50_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : Str 16000000000000 → σ) (D : σ → (Fin 206 → Fin 37924757) → Str (206 * 2048 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext tb_50_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext tb_50_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm tb_50_layout 512 396 4847344129 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem tb_50_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → Str 16000000000000 → σ)
    (D : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → (Fin 206 → Fin 37924757) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext tb_50_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext tb_50_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse tb_50_layout 512 396 4847344129 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 TB adversary storing 75% of the broadcast: 10,666,666,666,666 broadcast bits (1.33 TB), 535 rows of 4,867,601 blocks of 4,096 bits; honest reads 273,920 bytes. -/
theorem tb_75_layout : 535 * 4867601 * 4096 ≤ 10666666666666 := by norm_num

theorem tb_75_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : Str 10666666666666 → σ) (D : σ → (Fin 535 → Fin 4867601) → Str (535 * 4096 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext tb_75_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext tb_75_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm tb_75_layout 512 398 2164035741 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem tb_75_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000)
    (f : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → Str 10666666666666 → σ)
    (D : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → (Fin 535 → Fin 4867601) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext tb_75_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext tb_75_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse tb_75_layout 512 398 2164035741 8000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 PB adversary storing 5% of the broadcast: 160,000,000,000,000,000 broadcast bits (20 PB), 40 rows of 3,906,250,000,000 blocks of 1,024 bits; honest reads 5,120 bytes. -/
theorem pb_5_layout : 40 * 3906250000000 * 1024 ≤ 160000000000000000 := by norm_num

theorem pb_5_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : Str 160000000000000000 → σ) (D : σ → (Fin 40 → Fin 3906250000000) → Str (40 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext pb_5_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext pb_5_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm pb_5_layout 512 394 12946428571429 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem pb_5_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 160000000000000000 → σ)
    (D : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 40 → Fin 3906250000000) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext pb_5_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext pb_5_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse pb_5_layout 512 394 12946428571429 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 PB adversary storing 25% of the broadcast: 32,000,000,000,000,000 broadcast bits (4 PB), 110 rows of 284,090,909,090 blocks of 1,024 bits; honest reads 14,080 bytes. -/
theorem pb_25_layout : 110 * 284090909090 * 1024 ≤ 32000000000000000 := by norm_num

theorem pb_25_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : Str 32000000000000000 → σ) (D : σ → (Fin 110 → Fin 284090909090) → Str (110 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext pb_25_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext pb_25_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm pb_25_layout 512 395 12768282988872 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem pb_25_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 32000000000000000 → σ)
    (D : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 110 → Fin 284090909090) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext pb_25_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext pb_25_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse pb_25_layout 512 395 12768282988872 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 PB adversary storing 50% of the broadcast: 16,000,000,000,000,000 broadcast bits (2 PB), 206 rows of 37,924,757,281 blocks of 2,048 bits; honest reads 52,736 bytes. -/
theorem pb_50_layout : 206 * 37924757281 * 2048 ≤ 16000000000000000 := by norm_num

theorem pb_50_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : Str 16000000000000000 → σ) (D : σ → (Fin 206 → Fin 37924757281) → Str (206 * 2048 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext pb_50_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext pb_50_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm pb_50_layout 512 396 4847344128330 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem pb_50_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → Str 16000000000000000 → σ)
    (D : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → (Fin 206 → Fin 37924757281) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext pb_50_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext pb_50_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse pb_50_layout 512 396 4847344128330 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 PB adversary storing 75% of the broadcast: 10,666,666,666,666,666 broadcast bits (1.33 PB), 535 rows of 4,867,601,246 blocks of 4,096 bits; honest reads 273,920 bytes. -/
theorem pb_75_layout : 535 * 4867601246 * 4096 ≤ 10666666666666666 := by norm_num

theorem pb_75_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : Str 10666666666666666 → σ) (D : σ → (Fin 535 → Fin 4867601246) → Str (535 * 4096 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext pb_75_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext pb_75_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm pb_75_layout 512 398 2164035740040 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem pb_75_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000)
    (f : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → Str 10666666666666666 → σ)
    (D : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → (Fin 535 → Fin 4867601246) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext pb_75_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext pb_75_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse pb_75_layout 512 398 2164035740040 8000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 EB adversary storing 5% of the broadcast: 160,000,000,000,000,000,000 broadcast bits (20 EB), 40 rows of 3,906,250,000,000,000 blocks of 1,024 bits; honest reads 5,120 bytes. -/
theorem eb_5_layout : 40 * 3906250000000000 * 1024 ≤ 160000000000000000000 := by norm_num

theorem eb_5_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : Str 160000000000000000000 → σ) (D : σ → (Fin 40 → Fin 3906250000000000) → Str (40 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext eb_5_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext eb_5_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm eb_5_layout 512 394 12946428571428572 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem eb_5_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 160000000000000000000 → σ)
    (D : σ → List (Str (40 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 40 → Fin 3906250000000000) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext eb_5_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext eb_5_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse eb_5_layout 512 394 12946428571428572 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 EB adversary storing 25% of the broadcast: 32,000,000,000,000,000,000 broadcast bits (4 EB), 110 rows of 284,090,909,090,909 blocks of 1,024 bits; honest reads 14,080 bytes. -/
theorem eb_25_layout : 110 * 284090909090909 * 1024 ≤ 32000000000000000000 := by norm_num

theorem eb_25_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : Str 32000000000000000000 → σ) (D : σ → (Fin 110 → Fin 284090909090909) → Str (110 * 1024 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext eb_25_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext eb_25_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm eb_25_layout 512 395 12768282988871225 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem eb_25_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → Str 32000000000000000000 → σ)
    (D : σ → List (Str (110 * 1024 + 512 - 1) × (Fin 512 → Bool)) → (Fin 110 → Fin 284090909090909) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext eb_25_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext eb_25_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse eb_25_layout 512 395 12768282988871225 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 EB adversary storing 50% of the broadcast: 16,000,000,000,000,000,000 broadcast bits (2 EB), 206 rows of 37,924,757,281,553 blocks of 2,048 bits; honest reads 52,736 bytes. -/
theorem eb_50_layout : 206 * 37924757281553 * 2048 ≤ 16000000000000000000 := by norm_num

theorem eb_50_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : Str 16000000000000000000 → σ) (D : σ → (Fin 206 → Fin 37924757281553) → Str (206 * 2048 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext eb_50_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext eb_50_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm eb_50_layout 512 396 4847344128329298 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem eb_50_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → Str 16000000000000000000 → σ)
    (D : σ → List (Str (206 * 2048 + 512 - 1) × (Fin 512 → Bool)) → (Fin 206 → Fin 37924757281553) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext eb_50_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext eb_50_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse eb_50_layout 512 396 4847344128329298 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

/-- 1 EB adversary storing 75% of the broadcast: 10,666,666,666,666,666,666 broadcast bits (1.33 EB), 535 rows of 4,867,601,246,105 blocks of 4,096 bits; honest reads 273,920 bytes. -/
theorem eb_75_layout : 535 * 4867601246105 * 4096 ≤ 10666666666666666666 := by norm_num

theorem eb_75_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : Str 10666666666666666666 → σ) (D : σ → (Fin 535 → Fin 4867601246105) → Str (535 * 4096 + 512 - 1) → (Fin 512 → Bool) → Bool)
    (m₀ m₁ : Fin 512 → Bool) :
    |PSIC.KeyExpansion.prob (Ext eb_75_layout 512) f D m₁
      - PSIC.KeyExpansion.prob (Ext eb_75_layout 512) f D m₀| ≤ 1 / 2 ^ 128 :=
  profile_bsm eb_75_layout 512 398 2164035740039662 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D m₀ m₁

theorem eb_75_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2 ^ 8000000000000000000)
    (f : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → Str 10666666666666666666 → σ)
    (D : σ → List (Str (535 * 4096 + 512 - 1) × (Fin 512 → Bool)) → (Fin 535 → Fin 4867601246105) → Bool)
    (ms ms' : List (Fin 512 → Bool)) (hlen : ms.length = ms'.length) (st₀ : σ) :
    |PSIC.KeyReuse.P (Ext eb_75_layout 512) f D (ms.map (·, false)) st₀
        - PSIC.KeyReuse.P (Ext eb_75_layout 512) f D (ms'.map (·, false)) st₀|
      ≤ (ms.length : ℚ) / 2 ^ 128 :=
  profile_reuse eb_75_layout 512 398 2164035740039662 8000000000000000000 132 132 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hσ f D ms ms' hlen st₀

-- END GENERATED PROFILES

end PSIC.DeploymentProfile
