# Threat model: an adversary that has proved RH and solved DHSP

**Assumption.** The adversary has mastered deep spectral and harmonic
analysis, non-abelian representation theory and automated algebraic
geometry. In particular it has an efficient quantum algorithm for the
dihedral hidden subgroup problem (DHSP).

**Guiding principle.** Trapdoors are structured secrets, and structure
leaves spectral signatures. Prefer problems with no planted algebraic
structure, and move as much of the system as possible into the
unconditional tiers (one-time pad, bounded storage, hashes in idealized
models).

## Audit

| Candidate | Planted trapdoor? | Spectral / algebraic surface | Outlook |
|---|---|---|---|
| LPN (plain, not Ring-LPN) | No | Minimal: Walsh–Hadamard over GF(2), noise flattens the spectrum | **High** |
| Syndrome decoding, random codes (SDitH) | No | Low | **High** |
| HQC (quasi-cyclic codes) | No | Moderate: cyclic ring `GF(2)[x]/(xⁿ−1)` is abelian structure | Guarded |
| Classic McEliece (Goppa) | Yes (Goppa code) | Moderate: Goppa distinguishers exist at high rate | Guarded |
| Hash-based signatures (SLH-DSA), FAEST (AES-based) | No | Only the hash or block cipher | **High** (symmetric primitives) |
| LWE / module lattices (ML-KEM, ML-DSA) | ML-KEM: no; trapdoor signatures (Falcon): yes | **High under this threat model**: Regev (2004) reduces unique-SVP to a dihedral coset problem | **Downgraded** |
| Random subset sum (density ≈ 1) | No | Moderate: Fourier analysis over `Z_N`, exponential sums | Moderate |
| Graph isomorphism, code equivalence | No | High: `S_n` and monomial-group HSP | Low |
| MQ schemes (UOV, MAYO, SNOVA), MinRank | Yes (oil-and-vinegar subspace) | High: Gröbner bases, invariants | Very low |
| Commutative isogenies (CSIDH) | No | Abelian hidden shift. **A DHSP solver breaks it directly** | Dead |
| SQIsign and other isogeny schemes | Quaternion structure | High: endomorphism rings, quaternion algebras | Abandon |

## Corrections and additions to the original analysis

1. **Lattices are in the blast radius too.** The DHSP–lattice link is the
   best-known reason to fear a DHSP solver. Regev's reduction turns a DHSP
   (dihedral coset) algorithm that tolerates failure into a quantum
   algorithm for unique-SVP. Under this threat model ML-KEM and ML-DSA lose
   their primary-assumption status.
2. **Ramanujan graphs and RH.** Supersingular isogeny graphs *are*
   Ramanujan, but that follows from results proved long ago (Eichler–Shimura
   and the Weil conjectures, proved by Deligne in 1974). Proving the
   classical RH would not add a new attack. The property is already known
   and is used to prove that random walks on these graphs mix fast.
   Abandoning isogenies is still the right call, for other reasons: the 2022
   SIDH break, the computational link between path-finding and endomorphism
   rings (Wesolowski 2022, which itself assumes GRH), and the direct DHSP
   attack on CSIDH.
3. **A proof of RH is not an algorithm.** Its direct algorithmic payoff is
   that GRH-conditional analyses become unconditional (Miller's primality
   test, some class-group computations). The threat is the *techniques*
   such an adversary would command, not the theorem itself.
4. **LPN regimes differ.** Public-key encryption from LPN (Alekhnovich)
   needs *low* noise, rate about `1/√n`. That is a weaker regime than the
   constant-noise LPN used for symmetric primitives, and more attacks apply
   to it. "LPN survives" should be read per regime.
5. **Syndrome decoding vs LPN.** They are closely related (LPN is decoding a
   random linear code under Bernoulli noise, with as many samples as
   wanted) but not literally the same problem. Parameters and reductions
   differ.
6. **Still Tier 3.** Everything in the table above is conjectural. "Resists
   spectral methods" means no known spectral attack, not a proof.

## Recommended trapdoor-free stack

* **Signatures:** SLH-DSA (hash-based), optionally combined with FAEST or
  SDitH (MPC-in-the-head on AES or random syndrome decoding).
* **Key exchange:** a hybrid of plain-LPN or HQC encryption **and** an
  unconditional channel. Use bounded-storage-model key expansion
  (`PSIC/BoundedStorage.lean`) or physically distributed pads, so the
  session keys survive even if every Tier 3 assumption falls.
* **Symmetric layer:** AES-256 or SHAKE256 with doubled security margins
  (Grover), plus Wegman–Carter MACs where a one-time key is available.
