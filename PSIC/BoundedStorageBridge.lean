import PSIC.BoundedStorage
import PSIC.Hypercontractivity

/-!
# Bridge: the list-key scheme and the finite-set analysis

`PSIC.BoundedStorage` defines the scheme with a key given as a **list** of
positions, with the pad computed by folding XOR. Lists may repeat
positions. The statistical analysis (`PSIC.BoundedStorageStat`,
`PSIC.Hypercontractivity`) uses **finite sets** and the parity of the true
positions. This file connects the two:

* `pad_eq_of_distinct`: for a list without repetitions, the list pad equals
  the finite-set pad of `L.toFinset`.
* `listAdvantage_eq`: in the game where a uniform `k`-subset `K` is drawn and
  the scheme is run with the list `K.toList`, the advantage equals
  `BoundedStorageStat.advantage`. Every bound proved there therefore
  applies to the scheme's own `enc`. For example,
  `list_advantage_le_of_params` gives the exact parameter condition.
-/

namespace PSIC.BoundedStorageBridge

open Finset
open PSIC.BoundedStorageStat (Str sgn chi keys sgn_pad ind advantage)

variable {N : ℕ}

theorem sgn_xor (a b : Bool) : sgn (Bool.xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

theorem sgn_injective {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> norm_num [sgn] at h ⊢

theorem distinct_of_nodup : ∀ (L : List (Fin N)), L.Nodup → PSIC.BoundedStorage.Distinct L
  | [], _ => trivial
  | j :: L, h => by
    rw [List.nodup_cons] at h
    exact ⟨h.1, distinct_of_nodup L h.2⟩

theorem sgn_list_pad (R : Str N) :
    ∀ L : List (Fin N), PSIC.BoundedStorage.Distinct L →
      sgn (PSIC.BoundedStorage.pad R L) = chi L.toFinset R
  | [], _ => by simp [PSIC.BoundedStorage.pad, chi, sgn]
  | j :: L, h => by
    have hd : j ∉ L ∧ PSIC.BoundedStorage.Distinct L := h
    have hj : j ∉ L.toFinset := by simpa using hd.1
    show sgn (Bool.xor (R j) (PSIC.BoundedStorage.pad R L)) = chi (j :: L).toFinset R
    rw [sgn_xor, sgn_list_pad R L hd.2, List.toFinset_cons]
    unfold chi
    rw [prod_insert hj]

/-- **List pad = finite-set pad** for keys without repetitions. -/
theorem pad_eq_of_distinct (R : Str N) (L : List (Fin N)) (hL : PSIC.BoundedStorage.Distinct L) :
    PSIC.BoundedStorage.pad R L = PSIC.BoundedStorageStat.pad L.toFinset R :=
  sgn_injective (by rw [sgn_list_pad R L hL, sgn_pad])

theorem enc_toList (R : Str N) (K : Finset (Fin N)) (m : Bool) :
    PSIC.BoundedStorage.enc R K.toList m = xor m (PSIC.BoundedStorageStat.pad K R) := by
  unfold PSIC.BoundedStorage.enc
  rw [pad_eq_of_distinct R K.toList (distinct_of_nodup _ (nodup_toList K)), toList_toFinset]

/-- Probability that `D` outputs `true` in the game run with the scheme's own
list-key encryption, with key `K.toList` for a uniform `k`-subset `K`.
(`Finset.toList` is noncomputable, which is irrelevant for the proofs.) -/
noncomputable def listProb {σ : Type*} (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ)
    (m : Bool) : ℚ :=
  (∑ K ∈ keys N k, ∑ R : Str N, ind (D (f R) K (PSIC.BoundedStorage.enc R K.toList m))) /
    ((2 : ℚ) ^ N * (N.choose k : ℚ))

noncomputable def listAdvantage {σ : Type*} (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k : ℕ) : ℚ :=
  listProb f D k true - listProb f D k false

/-- The list-key game has exactly the advantage analysed in
`BoundedStorageStat`. -/
theorem listAdvantage_eq {σ : Type*} (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool)
    (k : ℕ) : listAdvantage f D k = advantage f D k := by
  unfold listAdvantage listProb advantage PSIC.BoundedStorageStat.prob
  simp_rw [enc_toList]

/-- The exact parameter condition, transported to the scheme's `enc`. -/
theorem list_advantage_le_of_params (m : ℕ) (hm : 1 ≤ m) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (f : Str N → σ) (D : σ → Finset (Fin N) → Bool → Bool) (k s t : ℕ)
    (hk : k ≤ N) (hσ : Fintype.card σ ≤ 2 ^ s)
    (hP : (2 * m - 1) ^ (m * k) * 2 ^ (s + 2 * m * t) ≤ (N.choose k) ^ m) :
    listAdvantage f D k ^ (2 * m) ≤ 1 / 4 ^ (m * t) := by
  rw [listAdvantage_eq]
  exact PSIC.Hypercontractivity.advantage_le_of_params m hm f D k s t hk hσ hP

end PSIC.BoundedStorageBridge
