# PSIC: Post-Superintelligence Cryptography

Post-quantum cryptography (PQC) asks which problems stay hard for an
adversary with a large quantum computer. **PSIC** asks a harder question:
what security survives an adversary that can find *any algorithm that
exists*?

Against that adversary, "no one has found a fast algorithm" is worth
nothing. Prime factorization, discrete log, graph isomorphism, lattices,
learning parity with noise and isogeny path-finding are all problems whose
hardness is a belief, not a theorem. A superintelligence might find the
algorithm we missed, or a proof that one exists.

PSIC is a Lean 4 project that separates claims that hold against **every**
algorithm, and are machine-checked here, from claims that are only
conjectures.

## Why "find an NP-hard problem" is not enough

The natural plan is to build on NP-hard problems, since a fast algorithm
for one would give P = NP. Three known facts block that plan:

1. **Worst case is not average case.** Cryptography needs instances that
   are hard *on average*, for keys sampled at random. NP-hardness only
   says *some* instances are hard. Merkle–Hellman knapsack was built on
   NP-complete subset sum and was broken in 1982, because its instances
   were easy.
2. **Known barriers.** Brassard (1979), Bogdanov–Trevisan (2003) and
   Akavia–Goldreich–Goldwasser–Moshkovitz (2006) show that, under standard
   complexity assumptions, one-way functions cannot be based on NP-hardness
   through the usual (non-adaptive) kinds of reduction.
3. **No lower bounds.** No super-polynomial lower bound is known for any
   NP problem against general circuits. Even a proof of P ≠ NP would not
   by itself give cryptography (Impagliazzo's "five worlds").

Also, most of the problems listed above are believed **not** to be
NP-hard. Factoring and discrete log lie in NP ∩ coNP. Graph isomorphism is
in coAM and has a quasipolynomial algorithm (Babai). The lattice
approximation factors that LWE security reduces to lie in NP ∩ coNP
(Aharonov–Regev). That is part of why they are useful for cryptography:
they have structure. It is also why they are attackable.

## The tiers

| Tier | Guarantee | Holds against superintelligence? | In this repo |
|---|---|---|---|
| 0 | Information-theoretic (one-time pad, secret sharing) | **Yes, proved** | `PSIC/OneTimePad.lean`, `PSIC/SecretSharing.lean` |
| 1 | Query and oracle lower bounds | **Yes, within the model** | `PSIC/QueryLowerBound.lean` |
| 2 | Physical bounds (energy, time, storage of the universe) | **Yes, given physics** | `PSIC/PhysicalBounds.lean`, `PSIC/BoundedStorage.lean` |
| 3 | Computational conjectures (lattices, codes, isogenies, MQ, ...) | Unknown | `PSIC/Problems.lean`, [`docs/CANDIDATES.md`](docs/CANDIDATES.md) |

PSIC aims to push as much of a real protocol as possible into Tiers 0–2
and to treat Tier 3 as a diversified portfolio, never as a single point of
trust.

## What is proved so far

* `OneTimePad.perfect_secrecy`: for every message and ciphertext there is
  exactly one key, so the ciphertext carries no information about the
  message.
* `SecretSharing.share₂_hiding`: a single XOR share reveals nothing about
  the secret.
* `QueryLowerBound.search_lower_bound`: **every** deterministic adaptive
  algorithm that makes fewer than `N` queries fails at unstructured search
  on some instance. The statement ranges over all algorithms, so a better
  one cannot exist.
* `SearchProbability.success_prob_le`: against a **uniform** marked point,
  any deterministic or randomized algorithm with `q` queries succeeds with
  probability at most `(q + 1)/N` (classical single-mark query model).
* `PhysicalBounds`: under an explicit **premise** that no attacker ever
  performs more than 2⁴⁰⁰ steps, every deterministic searcher fails on
  some instance over 2⁵¹² points (`no_physical_adversary_solves_search`),
  and any searcher's success probability is at most `(2⁴⁰⁰ + 1)/2⁵¹²`
  (`SearchProbability.physical_success_prob_le`). Lloyd's estimate
  (≈10¹²⁰ < 2⁴⁰⁰) covers the universe's past history. Using it as a future
  attack budget is the premise, not a theorem.
* `BoundedStorage.view_swap`: in bounded-storage encryption, any change to
  the broadcast random string that the adversary's stored state cannot see
  and that flips the pad makes encryptions of `m` and `¬m` give identical
  views. This holds for an arbitrary storage function, so it covers
  unbounded computation, and it still holds after the key leaks. Also
  `dec_enc`, the linearity lemma `pad_xor` and `single_flip_hides`.
* `BoundedStorageStat.advantage_sq_le` (**statistical BSM theorem**): with
  a uniform broadcast, storage committed before an independent uniform
  `k`-subset key is drawn and disclosed, and arbitrary storage function and
  distinguisher, the advantage satisfies `adv² ≤ |states| / C(N,k)`. So
  `s` stored bits give `adv ≤ √(2^s / C(N,k))`. **Valid range:** the key
  entropy `log₂ C(N,k)` must exceed `s` by the margin. The short-key regime
  of Aumann–Ding–Rabin and Vadhan is not claimed. Regression test
  `full_key_breaks`: for `k = N`, one stored bit gives advantage exactly 1.
* `Bonami.bonami` (**Bonami's lemma**, 4-norm hypercontractivity on the
  cube): `E[f⁴] ≤ 9^k E[f²]²` for every `f` of degree `≤ k`.
* `BoundedStorageLevelK.level4` (level-`k` inequality, `q = 4` form):
  `W^k[1_A]² ≤ 9^k α³` for a set of density `α`. The consequence
  `advantage_pow_four_le` is `adv⁴ ≤ 9^k |states| / C(N,k)²`, i.e.
  `adv ≤ 3^{k/2} 2^{s/4}/√C(N,k)`. This halves the storage exponent of the
  Parseval bound.
* `BoundedStorageHC.advantage_pow_le` (**short-key reduction**): assuming
  the even-moment hypercontractive inequality `HC(m)` (a known theorem,
  taken as an explicit hypothesis, not an axiom),
  `adv^{2m} ≤ (2m-1)^{mk} |states| / C(N,k)^m`. `HC(2)` is proved
  (`hypercontractive_two`), so the `m = 2` case is unconditional.
* `Walsh.bent_flat` and `Walsh.parity_spike`: small Fourier spectra,
  checked by the kernel, showing the difference between a linear function
  (one spike that Fourier methods find) and a bent function (flat).
* `Problems`: exact NP verifiers for subset sum, LPN and graph isomorphism,
  plus a catalog with `catalog_all_conditional`.

No `sorry` and no added axioms. The headline theorems depend on at most
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
checked with `#print axioms`.

## Fourier methods

Fourier analysis is the main tool for *breaking* structured problems.
Quantum Fourier sampling solves every abelian hidden-subgroup problem,
which is exactly why Shor breaks factoring and discrete log. PSIC uses it
the other way round, as a design criterion: look for problems whose hidden
symmetry is non-abelian or whose spectrum is flat. See
[`docs/FOURIER.md`](docs/FOURIER.md), and
[`docs/THREAT_RH_DHSP.md`](docs/THREAT_RH_DHSP.md) for an audit against an
adversary that has proved RH and solved the dihedral HSP.

## Roadmap

1. Quantum query lower bound for search (BBBV, Ω(√N)) in the
   query-operator model.
2. Bounded-storage-model encryption (Maurer; Aumann–Ding–Rabin).
   **Done:** the scheme and hiding lemma; the Parseval bound
   `adv² ≤ |states|/C(N,k)`; Bonami's lemma and the `q = 4` level-`k`
   inequality, giving `adv⁴ ≤ 9^k |states|/C(N,k)²`; and the reduction of
   the short-key regime to hypercontractivity (`BoundedStorageHC`).
   **Next: prove `HC(m)` for all `m`**, i.e. `‖f‖_{2m} ≤ (2m-1)^{k/2}‖f‖₂`
   for `deg f ≤ k`. The standard route is the two-point inequality plus
   induction on coordinates (Minkowski), which needs real powers. With
   `HC(m)`, choosing `2m ≈ 2 s ln 2 / k` gives
   `adv ≲ (2e ln 2 · γ)^{k/2} ≈ (3.77 γ)^{k/2}` for storage `s = γN`. For
   example, `γ = 0.05` gives about `2^{-1.2k}`, so roughly 110 key
   positions reach `2^{-128}` regardless of `N`. That is the short-key
   regime. Until `HC(m)` is proved, only the `m = 2` bounds hold, and those
   still need a key that grows linearly with the storage. Then multi-bit
   messages. Key expansion will not be claimed before that.
3. Merkle puzzles and the Barak–Mahmoody quadratic-gap optimality result
   in the random-oracle model.
4. Information-theoretic MACs (Wegman–Carter) with universal hashing.
5. Probability-level statements (uniform distributions via Mathlib) to
   replace the current counting-style statements.
6. Spectral-flatness results: Parseval for `{0,1}^N` is now proved in
   `BoundedStorageStat.parseval`. Next is the bound `max |W_f| ≥ 2^{n/2}`
   with equality exactly for bent functions.

## Build

```bash
lake build
```

The Lean version is pinned in `lean-toolchain` and Mathlib to its
`v4.15.0` tag in `lakefile.lean`. `lake exe cache get` downloads prebuilt
Mathlib files. CI builds on every push (`.github/workflows/lean.yml`).

## License

MIT. See `LICENSE`.
