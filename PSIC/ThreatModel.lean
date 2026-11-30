/-!
# PSIC threat model

Post-quantum cryptography (PQC) assumes an adversary with a large quantum
computer. Post-superintelligence cryptography (PSIC) assumes something
stronger: an adversary that may find *any algorithm that exists*.

That kills every assumption of the form "nobody has found a fast
algorithm for X". What remains are guarantees that hold against **every**
algorithm, not just the ones we know about:

* **Tier 0, information-theoretic.** Security holds against unbounded
  computation (one-time pad, secret sharing, universal hashing MACs).
  See `PSIC.OneTimePad` and `PSIC.SecretSharing`.
* **Tier 1, provable query or oracle lower bounds.** Security holds against
  every algorithm in a stated model of access (for example black-box queries).
  See `PSIC.QueryLowerBound`.
* **Tier 2, physical-resource bounds.** The adversary is clever but lives in
  a finite universe: bounded energy, time, storage. Combined with Tier 1 this
  gives unconditional statements. See `PSIC.PhysicalBounds`.
* **Tier 3, conjectural.** Ordinary computational assumptions (lattices,
  codes, isogenies, multivariate, ...). A superintelligence could in
  principle break any of them, because no super-polynomial circuit lower
  bound is known. PSIC treats these as a *diversified portfolio*, never as a
  guarantee. See `PSIC.Problems` and `docs/CANDIDATES.md`.

This file only fixes vocabulary.
-/

namespace PSIC

/-- How strong a security claim is, from strongest to weakest. -/
inductive Tier where
  | informationTheoretic
  | queryLowerBound
  | physicalBound
  | conjectural
  deriving DecidableEq, Repr

/-- A claim is *unconditional* if it rests on no unproven conjecture. -/
def Tier.unconditional : Tier → Bool
  | .informationTheoretic => true
  | .queryLowerBound      => true
  | .physicalBound        => true
  | .conjectural          => false

/-- A resource budget for an adversary, counted in elementary operations
(oracle queries, bit operations, ...). Intelligence changes *which*
operations get chosen, never how many the universe allows. -/
structure Budget where
  ops : Nat
  deriving Repr

end PSIC
