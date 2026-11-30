/-!
# Unstructured search needs N queries, against any algorithm

This is the prototype of a PSIC guarantee: a lower bound that quantifies
over **all** algorithms, so it cannot be beaten by finding a cleverer one.

Model. An oracle is `f : Nat → Bool`. An instance is either *empty*
(`f` is false everywhere) or *marked at `x`* (`f y = true` iff `y = x`),
with `x < N`. A deterministic, fully adaptive algorithm chooses each query
from the answers seen so far, and after `q` queries outputs `none`
("empty") or `some x` ("marked at x").

Theorem. If `q < N`, every such algorithm is wrong on some instance.

The quantum analogue (Bennett–Bernstein–Brassard–Vazirani: `Ω(√N)` queries,
matched by Grover) is on the roadmap; it is why PSIC key spaces are sized
for the square root of the physical budget (see `PSIC.PhysicalBounds`).
-/

namespace PSIC.QueryLowerBound

/-- A deterministic adaptive query algorithm. -/
structure SearchAlg where
  /-- Next query, as a function of the answers received so far. -/
  next : List Bool → Nat
  /-- Final answer, as a function of all answers received. -/
  out  : List Bool → Option Nat

/-- The answers the algorithm receives from oracle `f` in its first `q` steps. -/
def answers (A : SearchAlg) (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | q + 1 => answers A f q ++ [f (A.next (answers A f q))]

/-- The queries made when run on oracle `f` for `q` steps. -/
def queries (A : SearchAlg) (f : Nat → Bool) (q : Nat) : List Nat :=
  (List.range q).map (fun i => A.next (answers A f i))

/-- The empty instance. -/
def empty : Nat → Bool := fun _ => false

/-- The instance marked at `x`. -/
def marked (x : Nat) : Nat → Bool := fun y => decide (y = x)

/-- If two oracles agree on every point the algorithm queries, the algorithm
cannot tell them apart. -/
theorem answers_eq_of_agree (A : SearchAlg) (f g : Nat → Bool) :
    ∀ q, (∀ i, i < q → f (A.next (answers A f i)) = g (A.next (answers A f i))) →
      answers A f q = answers A g q := by
  intro q
  induction q with
  | zero => intro _; rfl
  | succ q ih =>
    intro h
    have hq : answers A f q = answers A g q :=
      ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlast := h q (Nat.lt_succ_self q)
    simp only [answers]
    rw [← hq, hlast]

/-- Pigeonhole: fewer than `N` numbers cannot cover `{0, …, N-1}`. -/
theorem exists_not_mem (N : Nat) :
    ∀ (l : List Nat), l.length < N → ∃ x, x < N ∧ x ∉ l := by
  induction N with
  | zero => intro l h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro l hl
    by_cases hN : N ∈ l
    · have hlen : (l.erase N).length = l.length - 1 := List.length_erase_of_mem hN
      have hpos : 0 < l.length := List.length_pos_of_mem hN
      have hlt : (l.erase N).length < N := by omega
      obtain ⟨x, hx, hxl⟩ := ih (l.erase N) hlt
      refine ⟨x, Nat.lt_succ_of_lt hx, ?_⟩
      intro hmem
      have hne : x ≠ N := Nat.ne_of_lt hx
      exact hxl ((List.mem_erase_of_ne hne).mpr hmem)
    · exact ⟨N, Nat.lt_succ_self N, hN⟩

theorem queries_length (A : SearchAlg) (f : Nat → Bool) (q : Nat) :
    (queries A f q).length = q := by
  simp [queries]

/-- If `x` is never queried on the empty instance, the algorithm sees the
same answers on the empty instance and on the instance marked at `x`. -/
theorem answers_empty_eq_marked (A : SearchAlg) (q x : Nat)
    (hnot : x ∉ queries A empty q) :
    answers A empty q = answers A (marked x) q := by
  refine answers_eq_of_agree A empty (marked x) q ?_
  intro i hi
  have hmem : A.next (answers A empty i) ∈ queries A empty q := by
    simp only [queries, List.mem_map, List.mem_range]
    exact ⟨i, hi, rfl⟩
  have hne : A.next (answers A empty i) ≠ x := by
    intro heq; rw [heq] at hmem; exact hnot hmem
  show false = decide (A.next (answers A empty i) = x)
  exact (decide_eq_false hne).symm

/-- Key lemma: with `q < N` queries there is a point `x < N` such that the
algorithm's view of the empty instance equals its view of the instance
marked at `x`. -/
theorem indistinguishable (A : SearchAlg) (N q : Nat) (hq : q < N) :
    ∃ x, x < N ∧ answers A empty q = answers A (marked x) q := by
  obtain ⟨x, hx, hnot⟩ :=
    exists_not_mem N (queries A empty q) (by rw [queries_length]; exact hq)
  exact ⟨x, hx, answers_empty_eq_marked A q x hnot⟩

/-- Whether algorithm `A` answers correctly within `q` queries on the
empty instance and on every instance marked below `N`. -/
def solvesSearch (A : SearchAlg) (N q : Nat) : Prop :=
  A.out (answers A empty q) = none ∧
  ∀ x, x < N → A.out (answers A (marked x) q) = some x

/-- **Main theorem (worst case, deterministic, exact).** Every deterministic
adaptive algorithm that makes `q < N` queries answers wrongly on at least
one of the `N + 1` instances (empty, or marked at some `x < N`). For the
average-case, success-probability version see `PSIC.SearchProbability`. -/
theorem search_lower_bound (A : SearchAlg) (N q : Nat) (hq : q < N) :
    ¬ solvesSearch A N q := by
  unfold solvesSearch
  intro h
  obtain ⟨h0, hx⟩ := h
  obtain ⟨x, hxN, heq⟩ := indistinguishable A N q hq
  have h1 := hx x hxN
  rw [← heq, h0] at h1
  cases h1

end PSIC.QueryLowerBound
