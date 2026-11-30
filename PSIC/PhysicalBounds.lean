import PSIC.QueryLowerBound

/-!
# Physical bounds: a premise about the attacker's total budget

Lloyd ("Computational capacity of the universe", 2002) estimates that the
observable universe has performed at most about `10^120` elementary
operations on about `10^90` bits **over its history so far**. `10^120 < 2^399`.

PSIC turns this into an explicit **premise**, not a theorem: no attacker
will ever perform more than `2^400` elementary steps (oracle queries
included). Using a past-history estimate as a bound on a future attack
budget is a separate physical assumption, and it is stated here as one.

Under that premise:

* `no_physical_adversary_solves_search`: every **deterministic** algorithm
  with at most `2^400` queries fails on at least one instance of exact
  search over `2^512` points (worst case, from
  `QueryLowerBound.search_lower_bound`).
* `SearchProbability.physical_success_prob_le`: against a **uniform**
  marked point, any algorithm, deterministic or randomized, succeeds with
  probability at most `(2^400 + 1) / 2^512` in the classical single-mark
  query model.

`quantum_margin` only checks the integer inequality `(2^400)^2 < 2^1024`.
It motivates sizing for Grover search. No quantum query lower bound
(BBBV) is proved here yet.
-/

-- The constants below are far beyond Lean's default exponent threshold (256).
set_option exponentiation.threshold 2048

namespace PSIC.PhysicalBounds
open PSIC.QueryLowerBound

/-- The budget premise: total elementary steps any attacker can perform. -/
def universeOps : Nat := 2 ^ 400

theorem lloyd_estimate_below_cap : 10 ^ 120 < universeOps := by decide

/-- PSIC classical search parameter. -/
def keySpace : Nat := 2 ^ 512

theorem cap_below_keySpace : universeOps < keySpace := by decide

/-- Every deterministic algorithm with at most `universeOps` queries fails on
at least one instance of exact black-box search over `keySpace` points. -/
theorem no_physical_adversary_solves_search (A : SearchAlg) (q : Nat)
    (hq : q ≤ universeOps) : ¬ solvesSearch A keySpace q :=
  search_lower_bound A keySpace q (Nat.lt_of_le_of_lt hq cap_below_keySpace)

/-- Integer check motivating quantum sizing: the square root of `2^1024`
exceeds the budget. This is arithmetic, not a quantum lower bound. -/
def quantumKeySpace : Nat := 2 ^ 1024

theorem quantum_margin : universeOps * universeOps < quantumKeySpace := by decide

end PSIC.PhysicalBounds
