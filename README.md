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
* `Hypercontractivity.hypercontractive` (**hypercontractivity `HC(m)` for every
  `m ≥ 1`**): `E[f^{2m}] ≤ (2m-1)^{mk} E[f²]^m` for every `f` of degree
  `≤ k`. The proof is elementary and stays in `ℚ`: induction on coordinates,
  a binomial expansion, integer-weight AM–GM, and
  `C(2m,2j) ≤ C(m,j)(2m-1)^j`. (`HC(0)` is false in this normalization, so
  `m ≥ 1` is needed.)
* `Hypercontractivity.advantage_pow_le_uncond` (**short-key BSM bound,
  unconditional**): for every `m ≥ 1`,
  `adv^{2m} ≤ (2m-1)^{mk} |states| / C(N,k)^m`. The exact parameter form
  is `advantage_le_of_params`: if `(2m-1)^{mk} 2^{s+2mt} ≤ C(N,k)^m` for
  some `m ≥ 1`, then `|adv| ≤ 2^{-t}`.
* `BoundedStorageBridge.pad_eq_of_distinct` and `listAdvantage_eq`: the
  scheme's own list-key `enc` (XOR folded over a repetition-free list)
  computes the finite-set pad, so all of the above applies to it
  (`list_advantage_le_of_params`).
* `BoundedStorageMulti.multiAdvantage_le_of_params` (**multi-bit BSM**): an
  `ℓ`-bit message uses `ℓ` independent `k`-subset keys on the same
  broadcast, with all keys disclosed after storage. If
  `(2m-1)^{mk} 2^{s + ℓ + 2mt} ≤ C(N,k)^m` for some `m ≥ 1`, then every
  distinguisher has advantage `≤ ℓ · 2^{-t}` on every pair of messages. The
  proof is a hybrid argument: each step is a one-bit game whose adversary
  also stores the other `ℓ` pads (`step_eq`).
* `KeyExpansion.bsm_of_extractor` (**key expansion, reduction step**):
  the leakage lemma (`card_small_fibres`: storing `s` bits leaves
  min-entropy `≥ N − s − log₂(1/δ)` except with probability `δ`), and BSM
  security `≤ 2(ε + δ)` from **any** strong extractor for flat sources. The
  key is secret during the broadcast; the seed is public and chosen after
  it. The stratified construction instantiates this reduction in
  `StratifiedKey.stratified_bsm`, and `KeyReuse.stratified_reuse` extends it
  to fresh broadcasts. [`docs/KEY_EXPANSION.md`](docs/KEY_EXPANSION.md)
  explains why the Fourier method alone cannot certify a key shorter than
  the output.
* `LeftoverHash` (**leftover hash lemma**): for any two-universal family
  and any nonnegative weights `q` (sub-probability masses allowed),
  `Σ_z Σ_v (q_z(v) − a/L)² ≤ |Z| Σ q²` (`lhl_sq`), its L1 form
  `(Σ_z Σ_v |q_z(v) − a/L|)² ≤ |Z|² L Σ q²` (`lhl_l1`), the flat-source
  extractor bound `(real − ideal)² ≤ L/|A|` (`lhl_flat`), and the
  `KeyExpansion.Extracts` form (`lhl_extracts`). Two-universal families
  proved: all linear maps (`linear_universal`) and **Toeplitz matrices**
  (`toeplitz_universal`, exact collision count `|Z|/2^ℓ`).
* `StratifiedKey.stratified_bsm` (**key expansion, mechanized**): the
  construction of draft PR #2. A 200-bit secret picks one 768-bit block in
  each of 40 rows of a million-bit broadcast, and a 30,975-bit public seed,
  drawn after storage, Toeplitz-hashes the 30,720 sampled bits to a
  256-bit pad. Against any adversary storing at most 50,000 bits, every
  pair of 256-bit messages has advantage `≤ 2^{-128}`. The general
  sampler argument (`BlockSampler`) covers heavy-block counting via a
  prefix tree, the selection bound via AM–GM, the light-atom bound for
  dependent blocks, and the composition with the leftover hash lemma
  (`ext_extracts`). One use, classical storage game. Worked proof:
  [`docs/STRATIFIED_EXTRACTOR.md`](docs/STRATIFIED_EXTRACTOR.md); runnable
  reference: `scripts/stratified_extractor.py`.
* `StratifiedKey512.stratified_bsm` proves the second profile: a 192-bit key
  selects 49,152 broadcast bits and a late 49,663-bit public seed produces a
  512-bit pad. This gives 320 bits of net expansion for one use at the same
  50,000-bit storage bound. `StratifiedKey512.stratified_reuse` proves
  advantage `≤ T / 2^128` for fixed equal-length message sequences.
* `KeyReuse.stratified_reuse` (**bounded key reuse**): the same 200-bit key
  encrypts a sequence of `T` messages across `T` fresh broadcasts, each
  with its own late public seed. The adversary's memory (at most 50,000
  bits) carries over between rounds. Each round's storage may adapt to
  every earlier seed and ciphertext, and the key is disclosed after the
  last storage. Any two message sequences are distinguished with
  advantage `≤ T · 2^{-128}`, so `2^{-108}` at `T = 2^20`. The general form
  (`reuse_advantage_le`) gives `2T(ε + |σ|τ/2^N)` for any extractor satisfying
  `ExtractsQ`. The proof uses hybrids that replace pads by uniform ones
  front to back. Known plaintext is covered. This theorem fixes the message
  sequences;
  `ActiveRecord.active_confidentiality` below covers adaptive messages in an
  active record game with a separate error budget.
* `DeploymentProfile.profile_bsm` and `profile_reuse` (**deployment scale**):
  the stratified sampler for any broadcast length, storage bound and layout,
  under plain integer hypotheses. In the heavy-block count, the bits outside
  the blocks cancel, so the honest work depends only on the storage fraction
  *s/N*. Thirteen profiles are proved, from the 50,000-bit lab size to an
  adversary storing 1 EB, at 5–75% storage. At 5% each round reads 5 KB and
  needs a broadcast of 20× the adversary's storage. At 75% it reads 274 KB and
  needs 1.33×. The study, rates and measured costs are in
  [`docs/DEPLOYMENT.md`](docs/DEPLOYMENT.md).
* `QuantumStorage.quantum_pair_sq_le` (**one-use quantum storage**): the
  adversary encodes the broadcast into any `d`-dimensional quantum state and
  measures it after the key, the seed and the ciphertext are revealed. For a
  two-universal hash with `2^ℓ` outputs and a sampler whose values have at
  most `F` preimages, `(P(m₀) − P(m₁))² ≤ 2^ℓ · d · F / |Ω|`. Instances:
  advantage `≤ 2^{-128}` for the 256-bit profile at 30,208 qubits and the
  512-bit profile at 48,384 qubits, and `≤ 2^{-280}` at 50,000 qubits when
  the 512-bit profile uses 133-byte blocks (`blocks133_quantum`). The proof
  is an operator leftover hash lemma (`qlhl`) with Frobenius-norm
  Cauchy–Schwarz; it needs no trace norms. One use only, and it does not use
  key secrecy: the sample must hold more uniform bits than the memory has
  qubits. The original layouts at 50,000 qubits and key reuse against
  quantum memory remain open. Written proof, smoothing analysis and integer
  checks: [Quantum storage](docs/QUANTUM_STORAGE.md),
  `scripts/quantum_storage_bounds.py`.
* `ActiveRecord.lifetime_integrity` and `active_confidentiality` (**active
  record composition**): the 192-bit sampling key is reused across fresh
  broadcasts, and storage, messages and one candidate per round may adapt to
  earlier ciphertexts, candidates and verification feedback. With
  `δ = 2^-129 + 441/(2^127−1)`, lifetime forged-acceptance probability is at most
  `T·δ`, and adaptive message-pair advantage is at most `2T·δ`. A common ideal
  receiver accepts only exact genuine digit/tag pairs. The final distinguisher
  also receives the sampling key. This is a sequential game at the authenticated
  digit-vector layer, assuming authentic broadcast/seed delivery and one check
  per fresh pad; it does not verify the Python parser or persistent filesystem.
  See [active record security](docs/ACTIVE_RECORD.md).
* `Walsh.bent_flat` and `Walsh.parity_spike`: small Fourier spectra,
  checked by the kernel, showing the difference between a linear function
  (one spike that Fourier methods find) and a bent function (flat).
* `Problems`: exact NP verifiers for subset sum, LPN and graph isomorphism,
  plus a catalog with `catalog_all_conditional`.

No `sorry` and no added axioms. Every declaration in a `PSIC` module (not
only the headline theorems) depends on at most Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). CI enforces this with
[`scripts/AxiomCheck.lean`](scripts/AxiomCheck.lean), because `lake build`
alone accepts `sorry` (a warning) and `native_decide` (an extra axiom). The
check includes canaries showing that it rejects both.

## Fourier methods

Fourier analysis is the main tool for *breaking* structured problems.
Quantum Fourier sampling solves every abelian hidden-subgroup problem,
which is exactly why Shor breaks factoring and discrete log. PSIC uses it
the other way round, as a design criterion: look for problems whose hidden
symmetry is non-abelian or whose spectrum is flat. See
[`docs/FOURIER.md`](docs/FOURIER.md), and
[`docs/THREAT_RH_DHSP.md`](docs/THREAT_RH_DHSP.md) for an audit against an
adversary that has proved RH and solved the dihedral HSP, and
[`docs/PORTFOLIO.md`](docs/PORTFOLIO.md) for the Tier 3 portfolio after the
2026 lattice results: no structured rings as standalone anchors, plain LWE
for any lattice leg, hash-based signatures first, and a KDF-combined hybrid
KEM over distinct families.

## Roadmap

1. Quantum query lower bound for search (BBBV, Ω(√N)) in the
   query-operator model.
2. Bounded-storage-model encryption (Maurer; Aumann–Ding–Rabin).
   **Done (one message bit):** the scheme and hiding lemma; the Parseval
   bound; Bonami and the `q = 4` level-`k` inequality; `HC(m)` for all
   `m ≥ 1`; and the unconditional short-key bound, transported to the
   scheme's list-key `enc`.

   **Parameters.** The condition is exact and finite:
   `(2m-1)^{mk} · 2^{s + 2mt} ≤ C(N,k)^m` for some integer `m ≥ 1` gives
   advantage `≤ 2^{-t}`. It is **not** independent of `N`: storing the
   parity of one fixed key always gives advantage `1/C(N,k)`, so at least
   `log₂ C(N,k) ≥ t` is necessary. Examples for `t = 128` at 5% storage
   (`s = N/20`), from `scripts/bsm_params.py`:

   | Broadcast `N` | Storage `s` | Key `k` | Result |
   |---:|---:|---:|---|
   | 120 | 6 | 110 | Impossible: one stored bit gives advantage `1/C(120,110) ≈ 2^{-46.7}` |
   | 20,000 | 1,000 | 110 | Certified with `m = 2` (Bonami) |
   | 100,000 | 5,000 | 110 | Certified with `m = 10`. The `m = 2` bound is vacuous |
   | 10,000 | 500 | 66 | Smallest certified `k` (with `m = 4`) |
   | 100,000 | 5,000 | 68 | Smallest certified `k` (with `m = 41`) |
   | 1,000,000 | 50,000 | 68 | Smallest certified `k` (with `m = 428`) |
   | 10,000,000 | 500,000 | 68 | Smallest certified `k` (with `m = 4304`) |

   So over this range a key of about 70 positions suffices at 5% storage.
   The script's search over `m` stops at a proved bound beyond which the
   condition only gets worse, so the reported `k` are minima.
   That is the short-key regime, but it must be checked per parameter set.
   Asymptotically, relaxing `2m - 1` to `2m` puts the optimum at
   `m ≈ s ln 2 / k`, which gives `adv ≈ (2e ln 2 · s/N)^{k/2}` for large `N`.

   **Multi-bit (done):** independent keys per bit, with a factor `ℓ` in the
   advantage and `ℓ` extra bits in the storage term
   (`BoundedStorageMulti`). Example from `scripts/bsm_params.py`: a 256-bit
   message at 5% storage with total advantage `≤ 2^{-128}` (per-bit
   `t = 136`) needs about 72 positions per bit for `N` between `10^5` and
   `10^7`.

   **Caveat: no key-length advantage yet.** With independent keys, the key is
   `ℓ · k · log₂ N` bits, which is *longer* than the message. A one-time pad
   would use less key. What the BSM proof buys so far is security of a
   key that is drawn once and kept, against an adversary who cannot store
   the broadcast. The practical point of BSM, a short key expanded into a
   long pad, needs a **local extractor**: one sampled key set and a
   seeded extractor producing many bits (Vadhan 2004). **Started:** the
   leakage lemma and the reduction from BSM to any strong extractor are
   proved (`KeyExpansion`), and so is the leftover hash lemma with
   Toeplitz universality (`LeftoverHash`). **Key expansion is now proved**
   for two stratified profiles: 200 secret bits protect a 256-bit message,
   and 192 protect a 512-bit message. At 5% storage both give advantage
   `≤ 2^{-128}` per use, and **reuse across `T` fresh broadcasts costs
   `T · 2^{-128}`** (`KeyReuse`). One use against bounded **quantum**
   storage is proved with qubit budgets (`QuantumStorage`). Deployment-scale
   profiles are proved for 1 TB – 1 EB adversaries (`DeploymentProfile`); the
   gate is now physical: fresh uniform broadcast at *S/f* bits per round
   ([`docs/DEPLOYMENT.md`](docs/DEPLOYMENT.md)). Adaptive messages with record
   verification feedback are proved in [`ActiveRecord`](docs/ACTIVE_RECORD.md).
   Open: longer pads per key, and the general averaging-sampler route in
   [`docs/KEY_EXPANSION.md`](docs/KEY_EXPANSION.md).
3. Merkle puzzles and the Barak–Mahmoody quadratic-gap optimality result
   in the random-oracle model.
4. One-time polynomial authentication and sequential active composition with
   verification feedback are proved for the lab record profile (`ActiveRecord`).
   Remaining work includes authenticating the broadcast and seed without HMAC,
   byte-parser refinement and persistent-ledger refinement. Multiple checks
   under the same extracted MAC key are outside the proved game.
5. Probability-level statements (uniform distributions via Mathlib) to
   replace the current counting-style statements.
6. Spectral-flatness results: Parseval for `{0,1}^N` is now proved in
   `BoundedStorageStat.parseval`. Next is the bound `max |W_f| ≥ 2^{n/2}`
   with equality exactly for bent functions.

## Testbed

The [two-receiver testbed](docs/TESTBED.md) uses a 192-bit sampling key and extracts 768 bits for each 64-byte authenticated record. Each role runs in its own process.

```bash
python3 scripts/psic_testbed.py run                  # live rounds with a full report
python3 scripts/psic_testbed.py soak --rounds 10000  # adversarial network and restarts
sudo scripts/netns_lab.sh 3                          # every role on its own network stack
```

* **Broadcast.** The broadcast goes out as UDP multicast, one way, in
  HMAC-authenticated datagrams.
* **Authentication.** A one-time masked polynomial tag binds the ciphertext, full public seed and key schedule. One changed-record attempt has acceptance probability at most $441/(2^{127}-1)+2^{-129}$ under the one-round bounded-storage model. The broadcast and seed beacon retain HMAC credentials. See the [wire format and proof scope](docs/TESTBED.md#record-authentication).
* **Storage accounting.** Each run reports exactly what each participant
  carried across the storage deadline. The bounded recorder is capped at
  6,250 bytes. A full-recording control must reconstruct the pad after a
  test-only key disclosure, which follows the theorem being exercised (one
  use or key reuse). No protocol message carries the broadcast
  digest. The harness's own telemetry, which includes the digest and Bob's
  plaintext, is assumed private to the lab.
* **Soak.** The `soak` command puts the protocol behind an adversarial network
  that drops, duplicates, tampers with, reorders and replays messages, and it
  kills and restarts the receivers. It checks for zero corrupted or duplicate
  accepted records.

The [physical LAN trial](docs/TESTBED.md#physical-lan-trial) includes the six-role runbook and offline journal verifier.

The lab harness measures protocol behavior. Lean proves the one-record confidentiality bound of $2^{-128}$ under the classical storage assumption. The 125,000-byte lab broadcast is small enough to archive on ordinary hardware.

## Build

```bash
lake build
```

The Lean version is pinned in `lean-toolchain` and Mathlib to its
`v4.15.0` tag in `lakefile.lean`. `lake exe cache get` downloads prebuilt
Mathlib files. CI builds on every push (`.github/workflows/lean.yml`).

## License

MIT. See `LICENSE`.
