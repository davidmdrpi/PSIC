# PSIC Tier 3 portfolio after the 2026 lattice results

**Scope.** This applies where public-key cryptography cannot be replaced by
the unconditional layer: open-internet key establishment with no shared
high-rate broadcast channel and no pre-shared key. Everything here is
**Tier 3**: conjectural, chosen to make a single breakthrough insufficient.
It is never a guarantee.

**Where the unconditional layer is available, use it first.** One-time
pads, or bounded-storage encryption with the proved parameters
(`PSIC/StratifiedKey.lean`). The portfolio below then only authenticates,
or hedges.

## 1. No structured rings as standalone trust anchors

Anthropic's paper 1 (2026-11-30) gives galactic quasi-polynomial quantum
algorithms for search Module-LWE over small-rank modules on power-of-two
cyclotomic rings. Rank 1 is included, so this covers Ring-LWE. It also gives
dense-submodule recovery for NTRU lattices. Exponential quantum hardness
therefore fails for the specified growing-degree families. The deployed
parameter sets are not shown broken (see `THREAT_RH_DHSP.md`).

**Policy:** ML-KEM, ML-DSA, NTRU/Falcon and supersingular isogenies are
**not standalone trust anchors** in PSIC. They may appear inside a hybrid
(section 4) as one leg among independent families. Isogenies were already
excluded for other reasons (SIDH break; CSIDH under a DHSP solver). Paper 1
does not concern them.

## 2. Lattice exposure: unstructured plain LWE

Paper 1 states that its bounds give no subexponential algorithm for LWE or
SIS without module structure. Papers 2–4 are reductions toward plain LWE,
SIS and GapSVP, plus a classical PKE from worst-case GapSVP. They
strengthen the theory of unstructured lattices rather than attack it.

**Policy:** if a lattice leg is used, use **plain LWE (FrodoKEM-style)**:
larger keys, no ring or module structure. Caveats:

* FrodoKEM is standardized by ISO and recommended by several European
  agencies, but not by NIST.
* Under PSIC's RH/DHSP scenario, plain lattices are still exposed in
  principle, because Regev's reduction connects unique-SVP to a dihedral
  coset problem. The lattice leg is one leg, not the anchor.

## 3. Signatures: trapdoor-free first

* **SLH-DSA (SPHINCS+), primary.** Its security proof reduces
  unforgeability to properties of the hash function (in the standard and
  quantum random-oracle analyses). That is not a lattice, number-theoretic
  or isogeny assumption, so it is immune to those breakthroughs. **It is not
  Tier 1.** PSIC's Tier 1 consists of proved query lower bounds in a black-box
  model. A concrete hash function (SHA-2, SHAKE) meeting those properties is a
  symmetric-key conjecture, Tier 3, though the best-studied one there is.
* **FAEST.** MPC-in-the-head (VOLE-in-the-head) signatures whose one-way
  function is AES-128/192/256, or Rijndael-256 in the even-Mansour variants.
  There is no AES-512. The security of AES as a one-way function is again a
  Tier 3 symmetric conjecture. Its appeal is that it has no algebraic
  trapdoor.
* **SDitH and MQOM.** MPC-in-the-head on random syndrome decoding and on
  **random** multivariate quadratic systems. These are the trapdoor-free uses
  of codes and MQ.

Prefer SLH-DSA alone, or SLH-DSA together with one of the others for
diversity.

## 4. Key establishment: a hybrid over distinct families

The goal is that an attacker must break several mathematically unrelated
families at once to recover a session key. Candidate legs:

| Leg | Family | Structure | Note |
|---|---|---|---|
| Classic McEliece | Binary Goppa codes | **Planted algebraic trapdoor** (hidden Goppa code) | 45+ years of cryptanalysis. Goppa distinguishers exist only at high rate. Not trapdoor-free; already rated *Guarded* |
| FrodoKEM | Plain LWE | Unstructured lattice | See section 2 |
| HQC | Quasi-cyclic codes, `F₂[x]/(x^n − 1)`, `n` prime | Cyclic ring structure (abelian) | Not cyclotomic modules of paper 1's kind, but structured. NIST's backup KEM (2025) |
| LPN-based PKE (Alekhnovich-style) | Low-noise LPN over `F₂` | Unstructured | No standardized instance yet. Low-noise LPN is a weaker regime than constant-noise LPN |

**Random MQ is not a KEM leg.** Every known MQ public-key *encryption*
scheme plants a trapdoor, and random MQ yields only one-way functions,
used in signatures via MPC-in-the-head (MQOM). An "unstructured MQ KEM"
does not exist.

**Combine with a KDF, not XOR.** XORing shared secrets is not secure
against chosen ciphertexts in general. Derive the session key as
`KDF(ss₁ ‖ ss₂ ‖ … ‖ ct₁ ‖ ct₂ ‖ … ‖ pk₁ ‖ pk₂ ‖ …)`. This is the
concatenate-then-KDF combiner of the X-Wing / hybrid-KEM literature, so
the hybrid is IND-CCA if any one leg is. A reasonable default is
**Classic McEliece + FrodoKEM**, with HQC or an LPN leg as a third if
bandwidth allows. Adding a traditional ECDH leg only helps against
classical attackers.

## 5. Symmetric layer

AES-256 or SHAKE256 with doubled security margins (Grover). Use
Wegman–Carter or polynomial MACs keyed from one-time material where it is
available, which makes authentication information-theoretic.

## 6. The spectral-flatness heuristic, stated carefully

`Walsh.bent_flat` and `Walsh.parity_spike` illustrate that a large Fourier
coefficient is what Fourier methods find. As a **design heuristic**, prefer
primitives without hidden abelian or algebraic structure. That is
consistent with paper 1, which exploits the arithmetic of power-of-two
cyclotomic fields.

It is not a security proof, and PSIC's Lean files do not show that any of
the schemes above are spectrally flat. `PSIC/Walsh.lean` and
`docs/FOURIER.md` state explicitly that the bent-function example is not
evidence for LPN or any specific scheme.

## Sources

* Anthropic lattice papers and Lean formalization:
  [anthropics/formal-math `lattices/`](https://github.com/anthropics/formal-math/tree/main/lattices)
  (papers read by PSIC; formalization not rebuilt here).
* News coverage suggested by the repository owner (secondary sources, not
  relied on for technical claims):
  [mlq.ai](https://mlq.ai/news/anthropics-quantum-lattice-attack-is-out-and-it-falls-far-short-of-ml-kem/),
  [biggo](https://finance.biggo.com/news/07b1cad7-1edc-4f1b-ad0c-25eae3d41988).
