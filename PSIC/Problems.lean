import PSIC.ThreatModel

/-!
# Candidate hard problems as verifiable relations

Each problem is stated as an NP-style relation: a cheap checker that
accepts an instance together with a witness. Writing the checker down in
Lean pins the problem exactly and shows it is in NP.

None of these is *proved* hard. Hardness is the open part, which is why
they all sit in Tier 3. See `docs/CANDIDATES.md` for the status of each.
-/

namespace PSIC.Problems

/-! ## Subset sum (NP-complete in the worst case) -/

/-- Sum of the weights picked by the selector bits. -/
def subsetSum : List Nat → List Bool → Nat
  | w :: ws, b :: bs => (if b then w else 0) + subsetSum ws bs
  | _, _ => 0

/-- Witness check for subset sum. -/
def SubsetSumWitness (weights : List Nat) (target : Nat) (sel : List Bool) : Prop :=
  sel.length = weights.length ∧ subsetSum weights sel = target

example : subsetSum [3, 5, 7] [false, true, true] = 12 := rfl

/-! ## Learning parity with noise (LPN) -/

/-- Inner product over GF(2). -/
def dot : List Bool → List Bool → Bool
  | a :: as, b :: bs => Bool.xor (a && b) (dot as bs)
  | _, _ => false

/-- Number of samples `(aᵢ, bᵢ)` that disagree with `⟨aᵢ, s⟩`. -/
def lpnErrors (samples : List (List Bool × Bool)) (s : List Bool) : Nat :=
  (samples.filter (fun p => dot p.1 s != p.2)).length

/-- An LPN witness in dimension `n`: a secret of length `n`, all sample
vectors of length `n`, and at most `t` samples unexplained. The dimension
checks matter because `dot` silently truncates to the shorter list. -/
def LPNWitness (n : Nat) (samples : List (List Bool × Bool)) (t : Nat) (s : List Bool) : Prop :=
  s.length = n ∧ (∀ p ∈ samples, p.1.length = n) ∧ lpnErrors samples s ≤ t

/-- Regression test (review, issue 1): an empty secret no longer passes as a
witness for two-dimensional samples. -/
example : ¬ LPNWitness 2 [([true, true], false)] 0 [] := by
  simp [LPNWitness]

example : LPNWitness 2
    [([true, false], true), ([false, true], false), ([true, true], false)] 1 [true, false] := by
  refine ⟨rfl, ?_, by decide⟩
  intro p hp
  simp at hp
  rcases hp with h | h | h <;> subst h <;> rfl

/-- With zero noise LPN is linear algebra (Gaussian elimination solves it);
the noise is the entire source of hardness. -/
example :
    lpnErrors [([true, false], true), ([false, true], false), ([true, true], false)]
      [true, false] = 1 := rfl

/-! ## Graph isomorphism (not believed NP-complete; quasipolynomial, Babai) -/

/-- A graph on `n` labelled vertices, as an adjacency predicate. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- `π` (with inverse `σ`) is an isomorphism from `G` to `H`. -/
def IsIso {n : Nat} (G H : Graph n) (π σ : Fin n → Fin n) : Prop :=
  (∀ i, σ (π i) = i) ∧ (∀ i, π (σ i) = i) ∧ (∀ i j, G i j = H (π i) (π j))

/-! ## Catalog -/

/-- What is known about a candidate. -/
structure Candidate where
  name : String
  /-- Is the worst-case problem known to be NP-hard? -/
  npHardWorstCase : Bool
  /-- Is there a known efficient quantum attack? -/
  quantumBroken : Bool
  tier : Tier

def catalog : List Candidate :=
  [ ⟨"Integer factorization (RSA)",          false, true,  .conjectural⟩
  , ⟨"Discrete log, incl. elliptic curves",  false, true,  .conjectural⟩
  , ⟨"Graph isomorphism",                    false, false, .conjectural⟩
  , ⟨"Module/Ring LWE, SIS (lattices)",      false, false, .conjectural⟩
  , ⟨"Learning parity with noise",           false, false, .conjectural⟩
  , ⟨"Supersingular isogeny path-finding",   false, false, .conjectural⟩
  , ⟨"Multivariate quadratic (MQ)",          true,  false, .conjectural⟩
  , ⟨"Decoding random linear codes",         true,  false, .conjectural⟩
  , ⟨"Subset sum / knapsack",                true,  false, .conjectural⟩ ]

/-- No computational candidate gives an unconditional guarantee, NP-hard
or not. Worst-case NP-hardness is not average-case hardness. -/
theorem catalog_all_conditional :
    catalog.all (fun c => !c.tier.unconditional) = true := rfl

end PSIC.Problems
