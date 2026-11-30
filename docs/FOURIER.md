# Fourier methods: the attack and the design criterion

## Fourier as the attack

* **Abelian hidden subgroup problem (HSP).** Quantum Fourier sampling
  solves HSP over any finite abelian group in polynomial time. Factoring
  and discrete log, including elliptic curves, are abelian HSPs, so Shor
  breaks them.
* **Dihedral HSP.** Kuperberg's sieve runs in subexponential time. This
  attacks commutative isogeny schemes (CSIDH). Regev (2004) related
  unique-SVP on lattices to a dihedral coset problem, so lattices sit next
  to this boundary but no polynomial algorithm is known.
* **Symmetric-group HSP.** Graph isomorphism reduces to HSP over `S_n`.
  Moore–Russell–Schulman (2005) and Hallgren et al. (2006) showed that
  Fourier sampling on single coset states, and on few of them, cannot
  solve it. Non-abelian symmetry resists Fourier methods.
* **Classical Fourier.** Goldreich–Levin and Kushilevitz–Mansour find any
  large Walsh coefficient *given query access*. In LPN with noise rate `η`
  the labels still correlate `1 - 2η` with the secret parity, so the signal
  is attenuated but stays concentrated on one coefficient. LPN's hardness
  comes from the access model, random noisy samples only, not from a flat
  spectrum. With membership queries LPN is easy.

## Fourier as a design criterion

PSIC uses spectral structure as a filter for Tier 3 candidates:

1. **Non-abelian hidden symmetry.** Prefer problems whose natural HSP lies
   over groups like `S_n` or `GL_n` (code, tensor and lattice isomorphism
   variants), where Fourier sampling is known to fail.
2. **Spectral flatness.** Prefer primitives whose component functions are
   close to bent (no large Walsh coefficient). `PSIC/Walsh.lean` checks the
   two extreme cases on 2 bits.

Resistance to *known* Fourier methods is still only a Tier 3 property. It
removes the easiest attacks, but it is not a proof against all of them.

## On the Riemann Hypothesis

**Status (updated 2026-11-30).** A repository review (issue #1) reports
that an AI-assisted Lean/Mathlib proof of RH and of GRH for Dirichlet
L-functions was announced on 2026-11-20, and that independent kernels and
statement-comparison checks accepted it. Its sources are the
[Lean community post](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
and an [independent verification page](https://math.mit.edu/~drew/grh/).
**PSIC has not verified this.** Those hosts are unreachable from the build
environment. Until checked, this document treats RH and GRH for Dirichlet
L-functions as *reported proved*.

A proof of RH is a theorem, not an attack. Its direct algorithmic
consequence is that analyses conditional on a specific hypothesis become
unconditional. Each needs the hypothesis named precisely:

| Algorithm or result | Hypothesis it uses | Covered by GRH for Dirichlet L-functions? |
|---|---|---|
| Miller's deterministic primality test | GRH for Dirichlet L-functions (quadratic characters suffice) | Yes. AKS was already unconditional. |
| Ankeny: least quadratic non-residue `O(log² p)` | GRH for Dirichlet L-functions | Yes |
| Class groups of imaginary quadratic fields (Hafner–McCurley, Buchmann) | The generator bounds (small prime ideals generate the class group) can use Hecke L-functions of nontrivial class-group characters, not only the Dedekind zeta `ζ_K = ζ(s) · L(s, χ_d)` | **Unverified at the algorithm level.** Dirichlet GRH gives RH for `ζ_K`, but the generator and runtime theorems of each variant must be matched to their exact hypotheses. Relevant to CSIDH. |
| Isogeny path-finding ⇔ endomorphism ring (Wesolowski 2022) | GRH as stated in the paper | Check the paper's exact form before relying on it |
| Rigorous Sieves for factoring / discrete log | Varies by paper | Check case by case |

None of these consequences breaks a scheme by itself. The scenario in
[`THREAT_RH_DHSP.md`](THREAT_RH_DHSP.md) assumes, separately, an efficient
dihedral HSP solver.
