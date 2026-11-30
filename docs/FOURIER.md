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
  large Walsh coefficient. Parity without noise is one spike. LPN noise
  spreads the weight across the spectrum, and that is where its hardness
  comes from.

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

The Riemann Hypothesis is not known to be proved: no proof has been
accepted by the mathematical community. Fourier and spectral methods
(explicit formulas, Hilbert–Pólya ideas, zero-density estimates) are
central to RH research. Even a proof of RH would not directly affect these
problems. Its main cryptographic consequence would be that some
algorithms that are conditional on GRH become unconditional, such as
Miller's deterministic primality test.
