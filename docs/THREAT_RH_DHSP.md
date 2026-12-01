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
| LPN (plain, not Ring-LPN) | No | Low: no group or ring structure to exploit. The secret parity still carries correlation `1 − 2η`. Hardness rests on sample-only access | **High** |
| Syndrome decoding, random codes (SDitH) | No | Low | **High** |
| HQC (quasi-cyclic codes) | No | Moderate: cyclic ring `GF(2)[x]/(xⁿ−1)` is abelian structure | Guarded |
| Classic McEliece (Goppa) | Yes (Goppa code) | Moderate: Goppa distinguishers exist at high rate | Guarded |
| Hash-based signatures (SLH-DSA), FAEST (AES-based) | No | Only the hash or block cipher | **High** (symmetric primitives) |
| LWE / module lattices (ML-KEM, ML-DSA) | ML-KEM: no; trapdoor signatures (Falcon): yes | High: Regev (2004) links unique-SVP to the dihedral coset problem, and the 2026-11-30 Anthropic papers give galactic quasi-polynomial quantum algorithms for search MLWE over small-rank modules (see below) | **ML-KEM excluded (conservative policy); ML-DSA, Falcon downgraded / on watch** |
| Random subset sum (density ≈ 1) | No | Moderate: Fourier analysis over `Z_N`, exponential sums | Moderate |
| Graph isomorphism, code equivalence | No | High: `S_n` and monomial-group HSP | Low |
| MQ schemes (UOV, MAYO, SNOVA), MinRank | Yes (oil-and-vinegar subspace) | High: Gröbner bases, invariants | Very low |
| Commutative isogenies (CSIDH) | No | Abelian hidden shift. **A DHSP solver breaks it directly** | Dead |
| SQIsign and other isogeny schemes | Quaternion structure | High: endomorphism rings, quaternion algebras | Abandon |

## Corrections and additions to the original analysis

1. **Lattices are in the blast radius too.** The DHSP–lattice link is the
   best-known reason to fear a DHSP solver. Regev derives a unique-SVP
   algorithm from a dihedral coset-sampling algorithm that tolerates
   failure. The downgrade of ML-KEM and ML-DSA is a **scenario judgment**.
   A concrete consequence for them would need a further argument covering
   their module problems, parameters, approximation factors, and the
   solver's resource costs. None is supplied here.
2. **Ramanujan graphs and RH.** Supersingular isogeny graphs *are*
   Ramanujan, but that follows from results proved long ago (Eichler–Shimura
   and the Weil conjectures, proved by Deligne in 1974). Proving the
   classical RH would not add a new attack. The property is already known
   and is used to prove that random walks on these graphs mix fast.
   Abandoning isogenies is still the right call, for other reasons: the 2022
   SIDH break, the computational link between path-finding and endomorphism
   rings (Wesolowski 2022, which itself assumes GRH), and the direct DHSP
   attack on CSIDH.
3. **A proof of RH is not an algorithm.** A Lean proof of RH and of GRH
   for Dirichlet L-functions has been reported (2026-11-20; not yet
   verified by PSIC, see [`FOURIER.md`](FOURIER.md)). Its direct payoff is
   that analyses conditional on those hypotheses become unconditional.
   `FOURIER.md` names the hypothesis each algorithm uses. The threat is the
   *techniques* such an adversary would command, not the theorem itself.
4. **Why LPN ranks high.** Not because its spectrum is flat: with noise
   rate `η`, the labels still correlate `1 − 2η` with the secret parity.
   The reasons are the sample-only access model (with membership queries
   LPN is easy), the absence of group or ring structure for HSP-style
   attacks, and decades of cryptanalysis (BKW and its descendants). The
   bent-function example in `PSIC/Walsh.lean` is not evidence either way.
5. **LPN regimes differ.** Public-key encryption from LPN (Alekhnovich)
   needs *low* noise, rate about `1/√n`. That is a weaker regime than the
   constant-noise LPN used for symmetric primitives, and more attacks apply
   to it. "LPN survives" should be read per regime.
6. **Syndrome decoding vs LPN.** They are closely related (LPN is decoding a
   random linear code under Bernoulli noise, with as many samples as
   wanted) but not literally the same problem. Parameters and reductions
   differ.
7. **Still Tier 3.** Everything in the table above is conjectural. "Resists
   spectral methods" means no known spectral attack, not a proof.

## Recent claims (record format)

Each entry gives a dated source, its verification status, the problem it
affects, and evidence about concrete cost. Asymptotic results change
upper bounds. Deployed parameters need a separate cost estimate.

| Date | Claim | Source | Status | Affected problem | Concrete-cost evidence |
|---|---|---|---|---|---|
| 2026-11-20 | Lean proof of RH and GRH for Dirichlet L-functions, AI-assisted | [Lean community post](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/), [verification page](https://math.mit.edu/~drew/grh/) | Reported in review issue #1. **Not verified by PSIC** (hosts unreachable from the build environment) | GRH-conditional algorithms become unconditional (`FOURIER.md`) | None by itself; a theorem, not an attack |
| 2026-11-25 | Unconditional Las Vegas factoring in expected time `L_N[1/3, 105]`, by Cogentic (Google Research) | [Manuscript README](https://github.com/google-research/google-research/blob/master/cogentic_research_papers/integer_factorization/README.md) | README read by PSIC: it states the claim and that a Lean 4 formalization "will be released in a companion submission". Not peer reviewed, formalization not yet public | Factoring (RSA): new *rigorous* asymptotic upper bound | The constant 105 is defined by a **limsup** as `N → ∞`, so the claim gives no finite-size runtime and no operation count at RSA-2048. *Illustrative leading terms only:* substituting `(ln N)^{1/3}(ln ln N)^{2/3} ≈ 42` gives `e^{4400}` for `c = 105` and `e^{81}` for the heuristic NFS constant `(64/9)^{1/3} ≈ 1.92`. These are not cost estimates. RSA was already excluded (Shor) |
| 2026-10 | Deterministic #k-SAT in `2^{O_k(n log log n/√log n)}`, refuting ETH (OpenAI preprint, as described) | [OpenAI post](https://openai.com/index/building-scientific-understanding-with-academic-communities/); analysis [arXiv:2611.00517](https://arxiv.org/abs/2611.00517) | Primary source not verified by PSIC (host unreachable). The arXiv analysis, read by PSIC, says the preprint states no constants | Asymptotic fixed-width SAT; any scheme whose security is argued via ETH | arXiv:2611.00517: the bound beats `2^n` only beyond `n ≈ 10^32` for hidden constant `C = 2` (`10^126` for `C = 3`). Applying it to a scheme needs the encoded instance size at the deployed parameters |
| 2026-11-30 (published) | Anthropic, *Galactic quasi-polynomial quantum algorithms for integral and module lattices*, with three companion papers | [anthropics/formal-math `lattices/`](https://github.com/anthropics/formal-math/tree/main/lattices) (papers and Lean 4 formalization) | Papers read by PSIC. The authors report 132 main statements formalized in Lean (only `propext`, `Classical.choice`, `Quot.sound`) and checked by Comparator with an independent kernel. **PSIC has not rebuilt the formalization** (it needs about an hour on 12 cores plus the Mathlib cache) | Search Module-LWE (random instances, short secret and error), approx-SVP/SIVP/CVP within a linear factor for polylog-rank modules over power-of-two cyclotomics, and NTRU dense-submodule recovery | Galactic. Time `2^{c · rank⁸ · log² n}` with unspecified constants. The paper: not practical for ML-KEM or ML-DSA parameter sets. For ML-KEM-512, some sampling instances have rank over ℤ above `2^10400`. See the per-scheme assessment below |

### The lattice result: per-scheme assessment (published 2026-11-30)

Paper 1 of the Anthropic lattice papers answers the four questions this
section posed while the result was only announced:

1. **Problem.** Random instances of **search Module-LWE** with short secret
   and error, for suitable moduli of polynomial size. Also approx-SVP, SIVP
   and CVP within a factor **linear in the dimension**, for module lattices
   over `Z[x]/(x^n+1)`. For NTRU lattices whose key has norm below `√q`, the
   densest rank-one submodule.
2. **Rank.** Polylogarithmic rank. In the formalized statement, any fixed
   rank, with time `2^{c · rank⁸ · log² n}`.
3. **Modulus and structure.** The q-ary lattices of MLWE instances are
   covered. The paper defines parameter families extending ML-KEM and ML-DSA
   to growing `n` (`q ≥ 13 n` for ML-KEM, `q ≥ 32736 n` for ML-DSA, `q ≤
   n^{O(1)}` prime) and shows that they satisfy its Theorem C for all
   sufficiently large `n`.
4. **Concrete cost.** Galactic. The authors state that the algorithms are
   not practical for the parameter sets of ML-KEM and ML-DSA. For
   ML-KEM-512, some sampling instances have rank over ℤ greater than
   `n^{52·5²} = 2^{10400}`.

Per scheme, using the four items required above:

| Scheme | Parameter set | Security goal | Applicable theorem | Resource estimate at the parameter set | PSIC rating |
|---|---|---|---|---|---|
| ML-KEM-512/768/1024 | `n = 256`, ranks 2/3/4 | IND-CCA (rests on decision MLWE) | Search-MLWE key recovery, asymptotic in `n`, covers the growing-`n` families | None practical. The paper's own bound for ML-KEM-512 involves ranks over `2^{10400}` | **Quasi-polynomial quantum key recovery for the specified growing-degree families; deployed degree 256 remains outside the scheme-family theorem.** This rules out exponential quantum hardness for those families. Polynomial-time quantum hardness stays open. Excluded from PSIC's long-term trust list as a separate, **conservative project policy**, not a demonstrated break |
| ML-DSA-44/65/87 | `n = 256`, `(k,ℓ)` = (4,4)/(6,5)/(8,7) | EUF-CMA (MLWE for keys, Module-SIS for forgery) | MLWE families covered asymptotically. For the standard sets the probability bound exceeds 1 (vacuous). **The ML-DSA Module-SIS parameters are not treated** (paper 1 has a Module-SIS theorem for other parameters) | None | **On watch, downgraded.** Asymptotic key-recovery evidence only. Forgery assumption untouched |
| Falcon-512/1024 | `n = 512 / 1024`, rank-2 NTRU | EUF-CMA | Dense rank-one submodule when the key norm is below `√q`. **Falcon keys not treated** | None | **On watch.** Not covered as stated |

What this changes for PSIC: under the RH/DHSP scenario, structured lattices
were already downgraded as a scenario judgment. They now carry **published,
machine-checked asymptotic evidence**: structured module lattices of small
rank are quantumly easy in the limit. The recommended stack below never
relied on lattices. Plain (unstructured) LWE is unaffected: the paper notes
its bounds give no subexponential algorithm for LWE or SIS without module
structure. Papers 2–4 are reductions and a classical PKE from worst-case
GapSVP, which are *positive* results for unstructured lattice crypto.

## Recommended stack

See [`PORTFOLIO.md`](PORTFOLIO.md) for the full Tier 3 portfolio, including
open-internet key establishment where neither a broadcast channel nor a
pre-shared key exists. In short:

* **Where a broadcast or pre-shared key exists:** use the unconditional
  layer. That means one-time pads, or bounded-storage encryption with the
  proved parameters (`PSIC/Hypercontractivity.lean`, `PSIC/StratifiedKey.lean`:
  a 200-bit key gives a 256-bit pad, advantage `≤ 2^{-128}` against 50,000
  stored bits of a million-bit broadcast per use; reusing the key over `T`
  fresh broadcasts costs `T · 2^{-128}`, see `PSIC/KeyReuse.lean`).
* **Otherwise:** a hybrid KEM over distinct families, without cyclotomic
  structure, combined through a KDF, plus hash-based signatures. See the
  portfolio document.