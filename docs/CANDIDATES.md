# Tier 3 candidates: honest status

Every entry here is conditional. "Not NP-hard" means not known to be
NP-hard, and in most cases believed not to be.

| Problem | NP-hard (worst case)? | Classical best | Quantum | PSIC verdict |
|---|---|---|---|---|
| Integer factorization | No (in NP ∩ coNP) | Number field sieve, subexponential | **Shor, polynomial** | Excluded |
| Discrete log / ECDLP | No (in NP ∩ coNP) | Index calculus / Pollard rho | **Shor, polynomial** | Excluded |
| Graph isomorphism | No (in coAM; NP-complete ⇒ PH collapses) | **Babai, quasipolynomial**; random graphs in linear time | No known speedup; non-abelian HSP | Excluded as a basis (no hard distribution known) |
| LWE / SIS (lattices) | Exact SVP is (randomized reductions); the factors LWE reduces to are in NP ∩ coNP | 2^{Θ(n)} sieving | Module/ring variants of small rank over power-of-two cyclotomics: **galactic quasi-polynomial quantum algorithms** (Anthropic, 2026-11-30, Lean-formalized; not practical at ML-KEM/ML-DSA sizes). Plain LWE/SIS: no subexponential algorithm from this work | Plain LWE: keep. Module/ring variants: **quasi-polynomial quantum attacks for specified growing-degree families** (not shown at deployed sizes). Not trusted as standalone anchors, see `THREAT_RH_DHSP.md` |
| LPN | Worst-case decoding is NP-hard (BMvT 1978) | BKW, 2^{O(n / log n)} | No known speedup beyond Grover-type | Keep |
| Supersingular isogeny paths | No | Exponential (claw-finding) | Subexponential for commutative (CSIDH, Kuperberg) | SIDH broken in 2022 by torsion-point attacks; pure path-finding still standing |
| Multivariate quadratic (MQ) | Yes (random MQ over GF(2)) | Gröbner bases, exponential | Grover only | Keep; schemes break often (Rainbow, 2022) |
| Random linear codes (McEliece) | Yes | Information-set decoding, exponential | Grover only | Keep; 45+ years unbroken |
| Subset sum / knapsack | Yes | Low-density lattice attacks | — | Cautionary example (Merkle–Hellman broken) |
| Code / tensor isomorphism (LESS, MEDS) | Tensor iso is hard for a large class (TI-complete) | Exponential | Non-abelian HSP | Watch |

## How a superintelligence changes the picture

PQC eliminated problems with a known quantum algorithm. PSIC adds a
stronger filter: a problem is only trusted to the extent that a **proved**
lower bound covers the attacker's access model. For Tier 3 no such bound
exists. The practical response is:

1. **Diversify.** Combine independent assumptions (lattices + codes +
   hash-based), so all of them must fall at once.
2. **Move secrets into Tiers 0–2** wherever bandwidth or physical setup
   allows: one-time pads from physically distributed keys, bounded-storage
   encryption, and information-theoretic MACs.
3. **Size parameters against physics**, not against today's algorithms
   (`PSIC/PhysicalBounds.lean`).
