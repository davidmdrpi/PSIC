import PSIC.KeyExpansion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pi

/-!
# The leftover hash lemma

For a **two-universal** family `h : Z → Y → V` (distinct inputs collide
for at most a `1/|V|` fraction of seeds) and any nonnegative weights `q` on
`Y` (a sub-probability distribution, not necessarily normalized), write
`q_z(v) = Σ_{y : h_z y = v} q_y` and `a = Σ_y q_y`, `L = |V|`.

* `lhl_sq` (collision form):

      Σ_z Σ_v (q_z(v) − a/L)² ≤ |Z| · Σ_y q_y².

* `lhl_l1` (statistical-distance form, squared, no square roots):

      (Σ_z Σ_v |q_z(v) − a/L|)² ≤ |Z|² · L · Σ_y q_y².

  With `max_y q_y ≤ u` this gives `E_z Σ_v |q_z(v) − a/L| ≤ √(L u a)`, which is
  step 4 of `docs/STRATIFIED_EXTRACTOR.md` (PR #2).
* `lhl_flat` (strong extractor for flat sources): for every set `A` and every
  distinguisher that sees the seed,
  `(real − ideal)² ≤ L / |A|`.
* `lhl_extracts`: the same bound in the `KeyExpansion.Extracts` format.
* `linear_universal`: the family of all linear maps `{0,1}^N → {0,1}^ℓ`
  (one random parity set per output bit) is two-universal.

The extractor on its own reads the whole input, so applied directly to the
broadcast it is not a bounded-storage scheme. It is the "extract" half of
sample-then-extract (milestone M4 in `docs/KEY_EXPANSION.md`).
-/

namespace PSIC.LeftoverHash

open Finset

variable {Y Z V : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype V] [DecidableEq V]

/-- Two-universality: distinct inputs collide on at most `|Z| / |V|` seeds. -/
def Universal (h : Z → Y → V) : Prop :=
  ∀ y y', y ≠ y' →
    ((univ.filter (fun z => h z y = h z y')).card : ℚ) * Fintype.card V ≤ Fintype.card Z

/-- Mass of the output value `v` under seed `z`. -/
def mass (h : Z → Y → V) (q : Y → ℚ) (z : Z) (v : V) : ℚ :=
  ∑ y, if h z y = v then q y else 0

theorem sum_mass (h : Z → Y → V) (q : Y → ℚ) (z : Z) : ∑ v, mass h q z v = ∑ y, q y := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_ite_eq]; simp

theorem sum_mass_sq (h : Z → Y → V) (q : Y → ℚ) (z : Z) :
    ∑ v, mass h q z v ^ 2 = ∑ y, ∑ y', q y * q y' * (if h z y = h z y' then 1 else 0) := by
  unfold mass
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun y' _ => ?_)
  by_cases hyy : h z y = h z y'
  · rw [if_pos hyy]
    rw [sum_eq_single (h z y)]
    · rw [if_pos rfl, if_pos hyy.symm]; ring
    · intro v _ hv; rw [if_neg (Ne.symm hv)]; ring
    · intro hv; exact absurd (mem_univ _) hv
  · rw [if_neg hyy, mul_zero]
    refine sum_eq_zero (fun v _ => ?_)
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hyy
    · ring
    · ring
    · ring

/-- **Leftover hash lemma, collision form.** -/
theorem lhl_sq (h : Z → Y → V) (hU : Universal h) (q : Y → ℚ) (hq : ∀ y, 0 ≤ q y)
    [Nonempty V] :
    ∑ z, ∑ v, (mass h q z v - (∑ y, q y) / Fintype.card V) ^ 2
      ≤ Fintype.card Z * ∑ y, q y ^ 2 := by
  set L : ℚ := (Fintype.card V : ℚ) with hL
  set a : ℚ := ∑ y, q y with ha
  set cZ : ℚ := (Fintype.card Z : ℚ) with hcZ
  have hLpos : 0 < L := by rw [hL]; exact_mod_cast Fintype.card_pos
  -- per seed: Σ_v (m - a/L)² = Σ_v m² - a²/L
  have hper : ∀ z, ∑ v, (mass h q z v - a / L) ^ 2 = ∑ v, mass h q z v ^ 2 - a ^ 2 / L := by
    intro z
    have e : ∀ v, (mass h q z v - a / L) ^ 2 = mass h q z v ^ 2 - 2 * (a / L) * mass h q z v + (a / L) ^ 2 := by
      intro v; ring
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_mass, ← ha, sum_const, card_univ,
      nsmul_eq_mul, ← hL]
    field_simp
    ring
  simp_rw [hper]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hcZ]
  simp_rw [sum_mass_sq]
  -- swap the seed sum inside
  have hswap : ∑ z, ∑ y, ∑ y', q y * q y' * (if h z y = h z y' then (1 : ℚ) else 0)
      = ∑ y, ∑ y', q y * q y' * ((univ.filter (fun z => h z y = h z y')).card : ℚ) := by
    rw [sum_comm]
    refine sum_congr rfl (fun y _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun y' _ => ?_)
    rw [← mul_sum, sum_boole]
  rw [hswap]
  -- bound each collision count
  have hcount : ∀ y y', q y * q y' * ((univ.filter (fun z => h z y = h z y')).card : ℚ)
      ≤ q y * q y' * (cZ / L) + (if y = y' then q y * q y' * (cZ - cZ / L) else 0) := by
    intro y y'
    have hqq : 0 ≤ q y * q y' := mul_nonneg (hq y) (hq y')
    by_cases hyy : y = y'
    · subst hyy
      rw [if_pos rfl]
      have : (univ.filter (fun z => h z y = h z y)) = univ := by ext z; simp
      rw [this, card_univ, ← hcZ]
      ring_nf; exact le_refl _
    · rw [if_neg hyy, add_zero]
      have hu := hU y y' hyy
      rw [← hL, ← hcZ] at hu
      have : ((univ.filter (fun z => h z y = h z y')).card : ℚ) ≤ cZ / L := by
        rw [le_div_iff₀ hLpos]; exact hu
      exact mul_le_mul_of_nonneg_left this hqq
  have hsum : ∑ y, ∑ y', q y * q y' * ((univ.filter (fun z => h z y = h z y')).card : ℚ)
      ≤ (cZ / L) * a ^ 2 + (cZ - cZ / L) * ∑ y, q y ^ 2 := by
    calc _ ≤ ∑ y, ∑ y', (q y * q y' * (cZ / L) + (if y = y' then q y * q y' * (cZ - cZ / L) else 0)) :=
          sum_le_sum (fun y _ => sum_le_sum (fun y' _ => hcount y y'))
      _ = (cZ / L) * a ^ 2 + (cZ - cZ / L) * ∑ y, q y ^ 2 := by
          simp_rw [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
          rw [ha, sq, sum_mul_sum, mul_sum, mul_sum]
          congr 1
          · refine sum_congr rfl (fun y _ => ?_)
            rw [mul_sum]
            refine sum_congr rfl (fun y' _ => ?_)
            ring
          · refine sum_congr rfl (fun y _ => ?_)
            ring
  have hL1 : (1 : ℚ) ≤ L := by rw [hL]; exact_mod_cast Fintype.card_pos
  have hq2 : 0 ≤ ∑ y, q y ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hcZ0 : 0 ≤ cZ := Nat.cast_nonneg _
  have : cZ / L * ∑ y, q y ^ 2 ≥ 0 := by positivity
  calc _ ≤ (cZ / L) * a ^ 2 + (cZ - cZ / L) * ∑ y, q y ^ 2 - cZ * (a ^ 2 / L) := by linarith
    _ = cZ * ∑ y, q y ^ 2 - cZ / L * ∑ y, q y ^ 2 := by ring
    _ ≤ cZ * ∑ y, q y ^ 2 := by linarith

/-- **Leftover hash lemma, L1 form** (squared, root-free). -/
theorem lhl_l1 (h : Z → Y → V) (hU : Universal h) (q : Y → ℚ) (hq : ∀ y, 0 ≤ q y) [Nonempty V] :
    (∑ z, ∑ v, |mass h q z v - (∑ y, q y) / Fintype.card V|) ^ 2
      ≤ (Fintype.card Z : ℚ) ^ 2 * Fintype.card V * ∑ y, q y ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Z × V)))
    (f := fun p => |mass h q p.1 p.2 - (∑ y, q y) / Fintype.card V|)
  rw [← univ_product_univ, sum_product, sum_product] at hcs
  simp_rw [sq_abs] at hcs
  have h2 := lhl_sq h hU q hq
  rw [card_product, card_univ, card_univ] at hcs
  push_cast at hcs
  calc _ ≤ (Fintype.card Z : ℚ) * Fintype.card V *
          ∑ z, ∑ v, (mass h q z v - (∑ y, q y) / Fintype.card V) ^ 2 := hcs
    _ ≤ (Fintype.card Z : ℚ) * Fintype.card V * (Fintype.card Z * ∑ y, q y ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ## Strong extractor for flat sources -/

open PSIC.BoundedStorageStat (ind)

theorem ind_le_one' (b : Bool) : ind b ≤ 1 := by cases b <;> simp [ind]
theorem ind_nonneg' (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

/-- **Leftover hash lemma, flat sources.** For every nonempty `A ⊆ Y` and
every distinguisher that sees the seed,
`(real − ideal)² ≤ |V| / |A|`. -/
theorem lhl_flat (h : Z → Y → V) (hU : Universal h) [Nonempty V] [Nonempty Z]
    (A : Finset Y) (hA : 0 < A.card) (D : Z → V → Bool) :
    ((∑ y ∈ A, ∑ z, ind (D z (h z y))) / ((A.card : ℚ) * Fintype.card Z)
      - (∑ z, ∑ v, ind (D z v)) / ((Fintype.card Z : ℚ) * Fintype.card V)) ^ 2
      ≤ (Fintype.card V : ℚ) / A.card := by
  set n : ℚ := (A.card : ℚ) with hn
  set cZ : ℚ := (Fintype.card Z : ℚ) with hcZ
  set L : ℚ := (Fintype.card V : ℚ) with hL
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hA
  have hcZpos : 0 < cZ := by rw [hcZ]; exact_mod_cast Fintype.card_pos
  have hLpos : 0 < L := by rw [hL]; exact_mod_cast Fintype.card_pos
  set q : Y → ℚ := fun y => if y ∈ A then 1 / n else 0 with hqdef
  have hq0 : ∀ y, 0 ≤ q y := fun y => by simp only [hqdef]; split_ifs <;> positivity
  have hqa : ∑ y, q y = 1 := by
    simp only [hqdef]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hn]
    field_simp
  have hq2 : ∑ y, q y ^ 2 = 1 / n := by
    simp only [hqdef]
    have : ∀ y, (if y ∈ A then 1 / n else 0) ^ 2 = if y ∈ A then 1 / n ^ 2 else 0 := by
      intro y; split_ifs <;> ring
    simp_rw [this]
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← hn]
    field_simp; ring
  -- the difference as a weighted sum of mass deviations
  have hreal : ∀ z, ∑ v, ind (D z v) * mass h q z v = (∑ y ∈ A, ind (D z (h z y))) / n := by
    intro z
    unfold mass
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ y, ∑ v, ind (D z v) * (if h z y = v then q y else 0) = ind (D z (h z y)) * q y := by
      intro y
      rw [sum_eq_single (h z y)]
      · rw [if_pos rfl]
      · intro v _ hv; rw [if_neg (Ne.symm hv), mul_zero]
      · intro hv; exact absurd (mem_univ _) hv
    simp_rw [this]
    simp only [hqdef, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, sum_div]
    refine sum_congr rfl (fun y _ => ?_)
    ring
  have hdiff : (∑ y ∈ A, ∑ z, ind (D z (h z y))) / (n * cZ) - (∑ z, ∑ v, ind (D z v)) / (cZ * L)
      = (∑ z, ∑ v, ind (D z v) * (mass h q z v - (∑ y, q y) / L)) / cZ := by
    rw [hqa]
    have e1 : ∑ z, ∑ v, ind (D z v) * (mass h q z v - 1 / L)
        = (∑ z, ∑ y ∈ A, ind (D z (h z y))) / n - (∑ z, ∑ v, ind (D z v)) / L := by
      simp_rw [mul_sub, sum_sub_distrib, hreal]
      rw [sum_div, sum_div]
      congr 1
      refine sum_congr rfl (fun z _ => ?_)
      rw [sum_div]
      refine sum_congr rfl (fun v _ => ?_)
      ring
    rw [e1, sum_comm (s := A)]
    field_simp
    ring
  rw [hdiff, div_pow, div_le_div_iff₀ (by positivity) hnpos]
  have hbound : |∑ z, ∑ v, ind (D z v) * (mass h q z v - (∑ y, q y) / L)|
      ≤ ∑ z, ∑ v, |mass h q z v - (∑ y, q y) / L| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => ?_))
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun v _ => ?_))
    rw [abs_mul, abs_of_nonneg (ind_nonneg' _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (ind_le_one' _)
  have hl1 := lhl_l1 h hU q hq0
  rw [← hcZ, ← hL, hq2] at hl1
  have hsq : (∑ z, ∑ v, ind (D z v) * (mass h q z v - (∑ y, q y) / L)) ^ 2
      ≤ cZ ^ 2 * L * (1 / n) := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hbound 2).trans hl1
  calc (∑ z, ∑ v, ind (D z v) * (mass h q z v - (∑ y, q y) / L)) ^ 2 * n
      ≤ cZ ^ 2 * L * (1 / n) * n := mul_le_mul_of_nonneg_right hsq hnpos.le
    _ = L * cZ ^ 2 := by field_simp; ring

/-- The leftover hash lemma in the `KeyExpansion.Extracts` format: with no
secret key (`κ = Unit`) and a public seed, a two-universal family into
`V = {0,1}^ℓ` is a strong `(τ, ε)`-extractor whenever `2^ℓ ≤ ε² τ`. -/
theorem lhl_extracts {N ℓ : ℕ} {Zs : Type*} [Fintype Zs] [Nonempty Zs]
    (h : Zs → PSIC.BoundedStorageStat.Str N → (Fin ℓ → Bool)) (hU : Universal h)
    (τ : ℕ) (ε : ℚ) (hε : 0 ≤ ε) (hτ : (2 : ℚ) ^ ℓ ≤ ε ^ 2 * τ) :
    PSIC.KeyExpansion.Extracts (κ := Unit) (fun _ z R => h z R) τ ε := by
  intro A hτA hA D
  have hcard : (Fintype.card (Fin ℓ → Bool) : ℚ) = 2 ^ ℓ := by
    simp [Fintype.card_fun]
  have key := lhl_flat h hU A hA (fun z v => D () z v)
  rw [hcard] at key
  have hreal : PSIC.KeyExpansion.realAvg (κ := Unit) (fun _ z R => h z R) A D
      = (∑ y ∈ A, ∑ z, ind (D () z (h z y))) / ((A.card : ℚ) * Fintype.card Zs) := by
    unfold PSIC.KeyExpansion.realAvg
    simp
  have hideal : PSIC.KeyExpansion.idealAvg (κ := Unit) (Z := Zs) (ℓ := ℓ) D
      = (∑ z, ∑ v, ind (D () z v)) / ((Fintype.card Zs : ℚ) * 2 ^ ℓ) := by
    unfold PSIC.KeyExpansion.idealAvg
    simp [Fintype.card_fun]
  rw [hreal, hideal]
  have hApos : (0 : ℚ) < A.card := by exact_mod_cast hA
  have hτA' : (τ : ℚ) ≤ A.card := by exact_mod_cast hτA
  have hfin : (2 : ℚ) ^ ℓ / A.card ≤ ε ^ 2 := by
    rw [div_le_iff₀ hApos]
    calc (2 : ℚ) ^ ℓ ≤ ε ^ 2 * τ := hτ
      _ ≤ ε ^ 2 * A.card := mul_le_mul_of_nonneg_left hτA' (sq_nonneg _)
  have := key.trans hfin
  rw [← sq_abs] at this
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hε (by norm_num)).mp this

/-! ## A two-universal family: all linear maps -/

open PSIC.BoundedStorageStat (Str pad sgn chi sgn_pad sum_chi_mul_chi)

/-- One uniformly random parity set per output bit. -/
def linHash (N ℓ : ℕ) : (Fin ℓ → Finset (Fin N)) → Str N → (Fin ℓ → Bool) :=
  fun z R j => pad (z j) R

theorem count_pad_eq {N : ℕ} (y y' : Str N) (hy : y ≠ y') :
    ∑ K : Finset (Fin N), (if pad K y = pad K y' then (1 : ℚ) else 0) = 2 ^ N / 2 := by
  have e : ∀ K : Finset (Fin N), (if pad K y = pad K y' then (1 : ℚ) else 0)
      = (1 + chi K y * chi K y') / 2 := by
    intro K
    rw [← sgn_pad, ← sgn_pad]
    cases pad K y <;> cases pad K y' <;> norm_num [sgn]
  simp_rw [e, ← sum_div, sum_add_distrib, sum_chi_mul_chi, if_neg hy, add_zero, sum_const,
    card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- **The linear-map family is two-universal.** -/
theorem linear_universal (N ℓ : ℕ) : Universal (linHash N ℓ) := by
  intro y y' hy
  have hcount : ((univ.filter (fun z => linHash N ℓ z y = linHash N ℓ z y')).card : ℚ)
      = (2 ^ N / 2 : ℚ) ^ ℓ := by
    rw [← sum_boole]
    have e : ∀ z : Fin ℓ → Finset (Fin N),
        (if linHash N ℓ z y = linHash N ℓ z y' then (1 : ℚ) else 0)
          = ∏ j, (if pad (z j) y = pad (z j) y' then (1 : ℚ) else 0) := by
      intro z
      rw [prod_boole]
      simp [linHash, funext_iff]
    simp_rw [e]
    have h2 := Finset.prod_univ_sum (fun _ : Fin ℓ => (univ : Finset (Finset (Fin N))))
      (fun _ K => if pad K y = pad K y' then (1 : ℚ) else 0)
    rw [Fintype.piFinset_univ] at h2
    rw [← h2]
    simp_rw [count_pad_eq y y' hy]
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [hcount]
  simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [div_pow, div_mul_cancel₀ _ (by positivity)]

/-! ## A two-universal family: Toeplitz matrices (the hash of PR #2) -/

/-- Seed index of the Toeplitz entry in output row `i`, input column `j`. -/
def tIdx (n ℓ : ℕ) (j : Fin n) (i : Fin ℓ) : Fin (n + ℓ - 1) :=
  ⟨j.val + (ℓ - 1 - i.val), by have := j.isLt; have := i.isLt; omega⟩

/-- Toeplitz hash: output bit `i` is `⊕_j y_j z_{j + ℓ - 1 - i}`. -/
def toeplitz (n ℓ : ℕ) (z : Str (n + ℓ - 1)) (y : Str n) : Fin ℓ → Bool :=
  fun i => pad (univ.filter (fun j => z (tIdx n ℓ j i))) y

/-- Sign factor of one Toeplitz entry against the difference vector `v`. -/
def tF {n ℓ : ℕ} (z : Str (n + ℓ - 1)) (v : Str n) (i : Fin ℓ) (j : Fin n) : ℚ :=
  if z (tIdx n ℓ j i) && v j then -1 else 1

theorem sgn_xor' (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

theorem ite_pad_eq {n ℓ : ℕ} (z : Str (n + ℓ - 1)) (y y' : Str n) (i : Fin ℓ) :
    (if toeplitz n ℓ z y i = toeplitz n ℓ z y' i then (1 : ℚ) else 0)
      = (1 + ∏ j, tF z (fun j => xor (y j) (y' j)) i j) / 2 := by
  have e1 : (if toeplitz n ℓ z y i = toeplitz n ℓ z y' i then (1 : ℚ) else 0)
      = (1 + sgn (toeplitz n ℓ z y i) * sgn (toeplitz n ℓ z y' i)) / 2 := by
    cases toeplitz n ℓ z y i <;> cases toeplitz n ℓ z y' i <;> norm_num [sgn]
  rw [e1]
  congr 2
  unfold toeplitz
  rw [sgn_pad, sgn_pad]
  unfold chi
  rw [← prod_mul_distrib, prod_filter]
  refine prod_congr rfl (fun j _ => ?_)
  unfold tF
  by_cases hz : z (tIdx n ℓ j i)
  · simp only [hz, if_true, Bool.true_and]
    rw [← sgn_xor']
    cases xor (y j) (y' j) <;> simp [sgn]
  · simp [hz]

/-- The pivot cancellation: for a nonzero difference and a nonempty set of
output rows, the signed sum over all seeds vanishes. -/
theorem sum_prod_tF_eq_zero {n ℓ : ℕ} (v : Str n) (hv : ∃ j, v j = true)
    (S : Finset (Fin ℓ)) (hS : S.Nonempty) :
    ∑ z : Str (n + ℓ - 1), ∏ i ∈ S, ∏ j, tF z v i j = 0 := by
  classical
  set supp := univ.filter (fun j => v j = true) with hsupp
  have hsuppne : supp.Nonempty := by
    obtain ⟨j, hj⟩ := hv; exact ⟨j, by simp [hsupp, hj]⟩
  set j0 := supp.max' hsuppne
  set i0 := S.min' hS
  set mstar := tIdx n ℓ j0 i0
  have hj0 : v j0 = true := by
    have := supp.max'_mem hsuppne; simpa [hsupp] using this
  have hi0 : i0 ∈ S := S.min'_mem hS
  -- uniqueness of the pivot pair
  have huniq : ∀ i ∈ S, ∀ j, tIdx n ℓ j i = mstar → v j = true → i = i0 ∧ j = j0 := by
    intro i hi j hidx hvj
    have hjle : j ≤ j0 := supp.le_max' j (by simp [hsupp, hvj])
    have hile : i0 ≤ i := S.min'_le i hi
    have hval := congrArg Fin.val hidx
    simp only [tIdx, mstar] at hval
    have h1 : j.val ≤ j0.val := hjle
    have h2 : i0.val ≤ i.val := hile
    have := i.isLt; have := i0.isLt
    constructor
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  -- the flip involution at the pivot
  set flip : Str (n + ℓ - 1) → Str (n + ℓ - 1) := fun z => Function.update z mstar (!z mstar)
  have hinv : Function.Involutive flip := by
    intro z; funext m
    by_cases hm : m = mstar
    · subst hm; simp [flip]
    · simp [flip, Function.update_of_ne hm]
  have hflipF : ∀ z i j, tF (flip z) v i j
      = (if tIdx n ℓ j i = mstar ∧ v j = true then -1 else 1) * tF z v i j := by
    intro z i j
    unfold tF
    by_cases hm : tIdx n ℓ j i = mstar
    · by_cases hvj : v j = true
      · simp only [flip, hm, Function.update_self, hvj, and_self, if_true, Bool.and_true]
        cases z mstar <;> simp
      · simp [hvj]
    · simp [flip, hm, Function.update_of_ne hm]
  have hsign : ∏ i ∈ S, ∏ j, (if tIdx n ℓ j i = mstar ∧ v j = true then (-1 : ℚ) else 1) = -1 := by
    rw [prod_eq_single_of_mem i0 hi0]
    · rw [prod_eq_single j0]
      · simp [mstar, hj0]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨h1, h2⟩
        exact hj (huniq i0 hi0 j h1 h2).2
      · intro h; exact absurd (mem_univ _) h
    · intro i hi hne
      refine prod_eq_one (fun j _ => ?_)
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hne (huniq i hi j h1 h2).1
  have hneg : ∀ z, ∏ i ∈ S, ∏ j, tF (flip z) v i j = -∏ i ∈ S, ∏ j, tF z v i j := by
    intro z
    simp_rw [hflipF, prod_mul_distrib]
    rw [hsign]; ring
  have hsum : ∑ z, ∏ i ∈ S, ∏ j, tF z v i j = ∑ z, ∏ i ∈ S, ∏ j, tF (flip z) v i j :=
    (Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)).symm
  simp_rw [hneg, sum_neg_distrib] at hsum
  linarith

/-- **The Toeplitz family is two-universal**, with exactly
`|Z| / 2^ℓ` colliding seeds for every pair of distinct inputs. -/
theorem toeplitz_universal (n ℓ : ℕ) : Universal (toeplitz n ℓ) := by
  intro y y' hy
  set v : Str n := fun j => xor (y j) (y' j)
  have hv : ∃ j, v j = true := by
    by_contra hc
    push_neg at hc
    apply hy; funext j
    have := hc j
    simp only [v, Bool.not_eq_true] at this
    cases hyj : y j <;> cases hy'j : y' j <;> simp_all
  have hcount : ((univ.filter (fun z => toeplitz n ℓ z y = toeplitz n ℓ z y')).card : ℚ)
      = (2 : ℚ) ^ (n + ℓ - 1) / 2 ^ ℓ := by
    rw [← sum_boole]
    have e : ∀ z : Str (n + ℓ - 1),
        (if toeplitz n ℓ z y = toeplitz n ℓ z y' then (1 : ℚ) else 0)
          = (∑ S : Finset (Fin ℓ), ∏ i ∈ S, ∏ j, tF z v i j) / 2 ^ ℓ := by
      intro z
      have hb : (if toeplitz n ℓ z y = toeplitz n ℓ z y' then (1 : ℚ) else 0)
          = ∏ i, (if toeplitz n ℓ z y i = toeplitz n ℓ z y' i then (1 : ℚ) else 0) := by
        rw [prod_boole]; simp [funext_iff]
      rw [hb]
      simp_rw [ite_pad_eq]
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_one_add,
        powerset_univ]
    simp_rw [e, ← sum_div]
    rw [sum_comm]
    rw [sum_eq_single (∅ : Finset (Fin ℓ))]
    · simp [card_univ, Fintype.card_fun]
    · intro S _ hS
      exact sum_prod_tF_eq_zero v hv S (nonempty_iff_ne_empty.mpr hS)
    · intro h; exact absurd (mem_univ _) h
  rw [hcount]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]

end PSIC.LeftoverHash
