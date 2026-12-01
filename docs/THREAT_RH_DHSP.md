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
| LWE / module lattices (ML-KEM, ML-DSA) | ML-KEM: no; trapdoor signatures (Falcon): yes | High under this threat model: Regev (2004) gives a unique-SVP algorithm from a suitable dihedral coset-sampling algorithm. A forthcoming paper reportedly targets small-rank module lattices over power-of-two cyclotomics directly (see below) | **Downgraded (scenario judgment; on watch)** |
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
| Forthcoming (announced 2026-11-30) | *Quasi-polynomial quantum algorithms for integral lattices and module lattices of small rank over power-of-two cyclotomic rings* | Title reported to PSIC by the repository owner. No preprint found on arXiv (searched 2026-11-30) | **Announced, unread, unverified** | Module lattices over `Z[x]/(x^n + 1)`, `n` a power of two: the rings behind ML-KEM, ML-DSA (`n = 256`) and Falcon (`n = 512, 1024`). Parameters in the table below | Unknown until the paper appears. See "Pending lattice result" below for what would decide the impact |

### Pending lattice result: what decides its impact

If the forthcoming paper delivers what its title says, it is the most
directly relevant result in this table. The affected schemes use these
rings with the following published parameters:

| Family | Ring degree `n` | Published dimensions |
|---|---:|---|
| ML-KEM-512 / 768 / 1024 (FIPS 203, Table 2) | 256 | Module rank 2 / 3 / 4 |
| ML-DSA-44 / 65 / 87 (FIPS 204, Table 1) | 256 | Public matrix `(k, ℓ)` = (4,4) / (6,5) / (8,7) |
| Falcon-512 / 1024 (spec, Table 3.3) | 512 / 1024 | Rank-two NTRU lattice over the ring |

The rank of the lattice an attack actually works in (for example, the
embedding lattice of an MLWE or MSIS instance) is **not** the same as these
specification dimensions. It must be recorded separately, for each
scheme and attack, once the paper's theorem is known. Its impact depends
on details the title does not settle:

1. **Which problem.** Exact SVP, approximate SVP, BDD or unique-SVP, and
   with what approximation factor. Attacks on Module-LWE embed an instance
   into a module lattice of rank about `k + 1` and need BDD / unique-SVP
   with **polynomial** factors. Quasi-polynomial time for subexponential
   factors would extend the known ideal-lattice line of work (Cramer–
   Ducas–Wesolowski, quantum `2^{Õ(√n)}` approximations for ideal-SVP in
   cyclotomics). It would not by itself break ML-KEM.
2. **Which rank.** Is "small rank" constant, and does it cover the rank of
   the embedded MLWE / MSIS lattices at deployed parameters?
3. **Modulus and structure.** Does it apply to the q-ary module lattices
   used by the schemes, or only to "integral" lattices in a narrower sense?
4. **Concrete cost.** Quasi-polynomial `2^{(log n)^c}` with its constants,
   and qubit and gate counts at `n = 256` (ML-KEM, ML-DSA) and
   `n = 512, 1024` (Falcon).

**Interim policy.** No PSIC rating changes on a title alone. Module and
ring lattices stay **on watch**. Lattices are already downgraded under the
RH/DHSP scenario, and the recommended stack below does not depend on
lattices.

**Rating changes are made per scheme, not per family.** A change for
ML-KEM, ML-DSA or Falcon requires, for that scheme:
1. the parameter set;
2. the security goal (IND-CCA for ML-KEM, EUF-CMA for ML-DSA and Falcon);
3. the applicable theorem, with its promises (problem, approximation
   factor, rank, modulus) matched to the lattice that attacks on that goal
   use;
4. a resource estimate at that parameter set.

A result can lower confidence in an asymptotic assumption while leaving
security at a deployed parameter set unresolved. If PSIC ever excludes a
scheme before all four items are in hand, that will be labelled as a
**conservative project policy**, not as a demonstrated break.

## Recommended trapdoor-free stack

* **Signatures:** SLH-DSA (hash-based), optionally combined with FAEST or
  SDitH (MPC-in-the-head on AES or random syndrome decoding).
* **Key exchange:** a hybrid of plain-LPN or HQC encryption **and** an
  unconditional channel, so the session keys survive even if every Tier 3
  assumption falls. Today that channel means physically distributed pads,
  or bounded-storage encryption. For **one message bit**, PSIC now proves
  the short-key regime unconditionally (`PSIC/Hypercontractivity.lean`,
  transported to the scheme's `enc` in `PSIC/BoundedStorageBridge.lean`).
  Advantage `≤ 2^{-t}` holds whenever
  `(2m-1)^{mk} 2^{s+2mt} ≤ C(N,k)^m` for some `m ≥ 1`. At 5% storage and
  `t = 128`, that is about 70 key positions for broadcasts of `10^4` to
  `10^6` bits. Check each parameter set with `scripts/bsm_params.py`, because
  small `N` fails: one stored bit always gets `1/C(N,k)`. Multi-bit messages
  are proved with independent keys per bit (`PSIC/BoundedStorageMulti.lean`,
  advantage `≤ ℓ · 2^{-t}`). That key is longer than the message. **Key
  expansion** is proved for one construction (`PSIC/StratifiedKey.lean`):
  a 200-bit key and a late public seed give a 256-bit pad, with advantage
  `≤ 2^{-128}` against 50,000 stored bits of a million-bit broadcast. It
  covers one use only.
* **Symmetric layer:** AES-256 or SHAKE256 with doubled security margins
  (Grover), plus Wegman–Carter MACs where a one-time key is available.
