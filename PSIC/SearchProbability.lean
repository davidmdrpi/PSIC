import PSIC.QueryLowerBound
import PSIC.PhysicalBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Search: success probability against a uniform secret

`QueryLowerBound.search_lower_bound` is a worst-case statement: each
deterministic algorithm fails on *some* instance. Cryptography needs an
average-case bound. The secret is uniform, and the attacker is allowed to
succeed only with small probability.

**Theorem** (`success_count_le`). In the classical single-mark model, a
deterministic adaptive algorithm making `q` queries correctly names the
marked point on at most `q + 1` of the `N` instances. The reason: on any
instance whose marked point it never queries, it sees the same answers as
on the empty instance. It must then give the same output, so it can be
right for at most one such point, its final guess.

So the success probability for a uniform marked point is at most
`(q + 1) / N` (`success_prob_le`). This also holds for randomized algorithms,
which are averages of deterministic ones (`randomized_success_prob_le`).
-/

namespace PSIC.SearchProbability
open PSIC.QueryLowerBound

/-- Instances (marked points `x < N`) on which `A` names the marked point. -/
def successes (A : SearchAlg) (N q : Nat) : Finset Nat :=
  (Finset.range N).filter (fun x => A.out (answers A (marked x) q) = some x)

theorem success_count_le (A : SearchAlg) (N q : Nat) :
    (successes A N q).card ≤ q + 1 := by
  classical
  have hsub : successes A N q
      ⊆ (queries A empty q).toFinset ∪ (A.out (answers A empty q)).toFinset := by
    intro x hx
    simp only [successes, Finset.mem_filter] at hx
    rw [Finset.mem_union]
    by_cases hq : x ∈ queries A empty q
    · exact Or.inl (List.mem_toFinset.mpr hq)
    · right
      rw [Option.mem_toFinset, answers_empty_eq_marked A q x hq]
      exact hx.2
  calc (successes A N q).card
      ≤ ((queries A empty q).toFinset ∪ (A.out (answers A empty q)).toFinset).card :=
        Finset.card_le_card hsub
    _ ≤ (queries A empty q).toFinset.card + (A.out (answers A empty q)).toFinset.card :=
        Finset.card_union_le _ _
    _ ≤ q + 1 := by
        apply Nat.add_le_add
        · exact (List.toFinset_card_le _).trans (le_of_eq (queries_length A empty q))
        · rw [Option.card_toFinset]
          cases A.out (answers A empty q) <;> simp

/-- Success probability over a uniformly random marked point. -/
def successProb (A : SearchAlg) (N q : Nat) : ℚ := ((successes A N q).card : ℚ) / N

theorem success_prob_le (A : SearchAlg) (N q : Nat) :
    successProb A N q ≤ ((q : ℚ) + 1) / N := by
  unfold successProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast success_count_le A N q

/-- Randomized algorithms: a finite, uniformly sampled family of deterministic
algorithms (one per coin outcome). Its success probability, over the coins
and the uniform marked point, is still at most `(q + 1) / N`. -/
theorem randomized_success_prob_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : Ω → SearchAlg) (N q : Nat) :
    (∑ ω, successProb (A ω) N q) / Fintype.card Ω ≤ ((q : ℚ) + 1) / N := by
  have hΩ : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hΩ]
  calc ∑ ω, successProb (A ω) N q ≤ ∑ _ω : Ω, ((q : ℚ) + 1) / N :=
        Finset.sum_le_sum (fun ω _ => success_prob_le (A ω) N q)
    _ = ((q : ℚ) + 1) / N * Fintype.card Ω := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- With the physical-budget premise `q ≤ 2^400` and a key space of `2^512`,
the success probability of any (randomized) black-box searcher is at most
`(2^400 + 1) / 2^512`, about `2^-112`. The budget is a premise: see
`PSIC.PhysicalBounds`. -/
theorem physical_success_prob_le (A : SearchAlg) (q : Nat)
    (hq : q ≤ PSIC.PhysicalBounds.universeOps) :
    successProb A PSIC.PhysicalBounds.keySpace q
      ≤ ((PSIC.PhysicalBounds.universeOps : ℚ) + 1) / PSIC.PhysicalBounds.keySpace := by
  refine (success_prob_le A _ q).trans ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have : (q : ℚ) ≤ PSIC.PhysicalBounds.universeOps := by exact_mod_cast hq
  linarith

end PSIC.SearchProbability
