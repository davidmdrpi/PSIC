import PSIC.QueryLowerBound

/-!
# Physical bounds: a finite universe caps every adversary

Lloyd ("Ultimate physical limits to computation", 2000; "Computational
capacity of the universe", 2002) estimates that the observable universe
has performed at most about `10^120` elementary operations on about
`10^90` bits since the Big Bang. `10^120 < 2^399`.

PSIC takes `2^400` as a generous cap on the total number of elementary
steps (oracle queries included) any adversary, superintelligent or not,
can ever perform. Combined with the query lower bound this gives an
**unconditional** statement: black-box search over a space of size
`2^512` cannot be completed by any adversary within the cap.

For quantum adversaries Grover search needs about `√N` queries, so
the classical margin halves in the exponent. A key space of `2^1024`
keeps `√N = 2^512 > 2^400`. The quantum query lower bound itself is not
yet formalized here (see the roadmap).
-/

-- The constants below are far beyond Lean's default exponent threshold (256).
set_option exponentiation.threshold 2048

namespace PSIC.PhysicalBounds
open PSIC.QueryLowerBound

/-- Generous cap on all operations the observable universe can perform. -/
def universeOps : Nat := 2 ^ 400

theorem lloyd_estimate_below_cap : 10 ^ 120 < universeOps := by decide

/-- PSIC classical search parameter. -/
def keySpace : Nat := 2 ^ 512

theorem cap_below_keySpace : universeOps < keySpace := by decide

/-- No adversary that makes at most `universeOps` queries solves black-box
search over `keySpace` points. -/
theorem no_physical_adversary_solves_search (A : SearchAlg) (q : Nat)
    (hq : q ≤ universeOps) : ¬ solvesSearch A keySpace q :=
  search_lower_bound A keySpace q (Nat.lt_of_le_of_lt hq cap_below_keySpace)

/-- Quantum-safe parameter: the square root of the key space still exceeds
the cap. -/
def quantumKeySpace : Nat := 2 ^ 1024

theorem quantum_margin : universeOps * universeOps < quantumKeySpace := by decide

end PSIC.PhysicalBounds
