import PSIC.OneTimePad

/-!
# Bounded-storage model (BSM) encryption

Maurer (1992); Aumann–Ding–Rabin (2002); Dziembowski–Maurer (2002); Vadhan (2004).

**Setting.** A long random string `R : Bits N` is broadcast (from a satellite,
a beacon, a public source of randomness). It is too long for anyone to
store in full. The honest parties share a short secret key: a list `K` of
`k` positions. While `R` streams past they keep only the `k` bits `R i`,
`i ∈ K`, and use their XOR as a one-time pad.

The adversary may compute **any** function `f` of `R` (unbounded
computation, any algorithm a superintelligence could find), but may keep
only the result `f R` in bounded memory. Later it may even learn `K`.
That is *everlasting security*: what was not stored when `R` passed is gone
for good.

**What this file proves (core Lean, no probability yet).**

* `dec_enc`: correctness.
* `pad_xor`: the pad is linear in the random string.
* `pad_unit_mem` / `pad_unit_not_mem`: flipping a single key position flips
  the pad; flipping a non-key position does not.
* `view_swap` (**hiding lemma**): if some change `Δ` of the random string
  is invisible to the adversary (`f (R ⊕ Δ) = f R`) and has odd overlap
  with the key (`pad Δ K = true`), then the world `(R, m)` and the world
  `(R ⊕ Δ, ¬m)` give the adversary *exactly the same view*: stored state,
  key and ciphertext. No procedure, however intelligent, can tell the two
  messages apart in that pair of worlds.
* `single_flip_hides`: the special case of one invisible key position.

**What is not yet proved.** The quantitative BSM theorem: if `f` outputs at
most `s ≤ γN` bits and `K` is a random `k`-subset, then the adversary's
advantage is at most about `2^{-Ω(k)}`. The proof needs probability and
min-entropy (it is a randomness-extractor argument), so it is planned
with Mathlib. The hiding lemma is the deterministic core it rests on: the
statistical theorem says that, for most `R` and `K`, enough of these
invisible, key-flipping changes exist.

Note that invisibility of a *single* position is not necessary. An adversary
that stores only the parity of all of `R` changes its state under every
single flip, yet learns nothing about the pad. In that case `Δ` flips one
key position and one non-key position, which `view_swap` covers.
-/

namespace PSIC.BoundedStorage
open PSIC.OneTimePad

variable {N : Nat}

/-- A BSM key: positions of the random string to read. -/
abbrev Key (N : Nat) := List (Fin N)

/-- XOR of the random string at the key positions. -/
def pad (R : Bits N) : Key N → Bool
  | [] => false
  | j :: K => Bool.xor (R j) (pad R K)

/-- Encrypt one bit. -/
def enc (R : Bits N) (K : Key N) (m : Bool) : Bool := Bool.xor m (pad R K)

/-- Decrypt one bit. -/
def dec (R : Bits N) (K : Key N) (c : Bool) : Bool := Bool.xor c (pad R K)

theorem dec_enc (R : Bits N) (K : Key N) (m : Bool) : dec R K (enc R K m) = m :=
  bxor_cancel m (pad R K)

/-! ## Linearity -/

theorem bxor_swap4 (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The pad is linear: `pad (R ⊕ Δ) = pad R ⊕ pad Δ`. -/
theorem pad_xor (R Δ : Bits N) (K : Key N) :
    pad (xor R Δ) K = Bool.xor (pad R K) (pad Δ K) := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    show Bool.xor (Bool.xor (R j) (Δ j)) (pad (xor R Δ) K)
      = Bool.xor (Bool.xor (R j) (pad R K)) (Bool.xor (Δ j) (pad Δ K))
    rw [ih, bxor_swap4]

/-! ## Single positions -/

/-- Key positions are distinct. -/
def Distinct : Key N → Prop
  | [] => True
  | j :: K => j ∉ K ∧ Distinct K

/-- The string with a single `1` at position `i`. -/
def unit (i : Fin N) : Bits N := fun j => decide (j = i)

theorem pad_unit_not_mem (i : Fin N) (K : Key N) (hi : i ∉ K) :
    pad (unit i) K = false := by
  induction K with
  | nil => rfl
  | cons j K ih =>
    have hK : i ∉ K := fun h => hi (by simp [h])
    have hji : j ≠ i := fun h => hi (by simp [h])
    show Bool.xor (decide (j = i)) (pad (unit i) K) = false
    rw [decide_eq_false hji, ih hK]
    all_goals rfl

theorem pad_unit_mem (i : Fin N) (K : Key N) (hd : Distinct K) (hi : i ∈ K) :
    pad (unit i) K = true := by
  induction K with
  | nil => simp at hi
  | cons j K ih =>
    have hd' : j ∉ K ∧ Distinct K := hd
    obtain ⟨hjK, hdK⟩ := hd'
    show Bool.xor (decide (j = i)) (pad (unit i) K) = true
    by_cases hji : j = i
    · have hiK : i ∉ K := by rw [← hji]; exact hjK
      rw [decide_eq_true hji, pad_unit_not_mem i K hiK]
      all_goals rfl
    · have hiK : i ∈ K := by
        simp at hi
        rcases hi with h | h
        · exact absurd h.symm hji
        · exact h
      rw [decide_eq_false hji, ih hdK hiK]
      all_goals rfl

/-! ## The hiding lemma -/

/-- Everything the adversary ever has: its stored state, the key (leaked
later), and the ciphertext. -/
def view {S : Type} (f : Bits N → S) (R : Bits N) (K : Key N) (m : Bool) :
    S × Key N × Bool :=
  (f R, K, enc R K m)

theorem bxor_not_not (a b : Bool) : Bool.xor (!a) (Bool.xor b true) = Bool.xor a b := by
  cases a <;> cases b <;> rfl

/-- **Hiding lemma.** If a change `Δ` to the random string is invisible to
the adversary's storage function and flips the pad, then encrypting `m`
under `R` and encrypting `¬m` under `R ⊕ Δ` produce identical views.
`f` is an arbitrary function: no computational assumption is made. -/
theorem view_swap {S : Type} (f : Bits N → S) (R Δ : Bits N) (K : Key N) (m : Bool)
    (hinv : f (xor R Δ) = f R) (hflip : pad Δ K = true) :
    view f (xor R Δ) K (!m) = view f R K m := by
  show (f (xor R Δ), K, Bool.xor (!m) (pad (xor R Δ) K)) = (f R, K, Bool.xor m (pad R K))
  rw [hinv, pad_xor, hflip, bxor_not_not]

/-- Any distinguisher, of any complexity, outputs the same answer on the
two swapped worlds. -/
theorem distinguisher_blind {S : Type} (f : Bits N → S) (D : S × Key N × Bool → Bool)
    (R Δ : Bits N) (K : Key N) (m : Bool)
    (hinv : f (xor R Δ) = f R) (hflip : pad Δ K = true) :
    D (view f (xor R Δ) K (!m)) = D (view f R K m) := by
  rw [view_swap f R Δ K m hinv hflip]

/-- Special case: one key position whose value the adversary's state does
not depend on. -/
theorem single_flip_hides {S : Type} (f : Bits N → S) (R : Bits N) (K : Key N) (m : Bool)
    (i : Fin N) (hd : Distinct K) (hi : i ∈ K) (hinv : f (xor R (unit i)) = f R) :
    view f (xor R (unit i)) K (!m) = view f R K m :=
  view_swap f R (unit i) K m hinv (pad_unit_mem i K hd hi)

end PSIC.BoundedStorage
