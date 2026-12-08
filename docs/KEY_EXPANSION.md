# Key expansion in the bounded-storage model

**Goal.** Encrypt an `ℓ`-bit message with a secret key **shorter** than `ℓ`,
secure against an adversary who stores `s < N` bits of an `N`-bit broadcast
`R`. The honest parties read only a few positions of `R`.

**Status.**

| Piece | State | Where |
|---|---|---|
| One-bit security, uniform `k`-subset key | Proved | `BoundedStorageStat`, `Hypercontractivity`, `BoundedStorageBridge` |
| Multi-bit, independent key per bit | Proved. The key is longer than the message | `BoundedStorageMulti` |
| Leakage lemma (min-entropy after storage) | Proved | `KeyExpansion.card_small_fibres` |
| BSM security from **any** strong extractor for flat sources | Proved | `KeyExpansion.bsm_of_extractor`, `bsm_of_extractor_params` |
| Leftover hash lemma (collision, L1, flat-source and `Extracts` forms) | Proved | `LeftoverHash.lhl_sq`, `lhl_l1`, `lhl_flat`, `lhl_extracts` |
| Two-universality of linear maps and of Toeplitz matrices | Proved | `LeftoverHash.linear_universal`, `toeplitz_universal` |
| Block sampler: prefix-tree count, heavy blocks (step 1), selection bound with AM–GM (step 2), light-atom bound (step 3) | Proved, general parameters | `BlockSampler.card_many_heavy`, `frac_bad_keys`, `card_two_light` |
| Sample-then-hash is a strong extractor (composition with the LHL) | Proved, general parameters | `BlockSampler.ext_extracts` |
| **Key expansion: 200 secret bits → 256-bit pad** (draft PR #2's construction) | **Proved** (one use, classical storage game). Worked proof: [`STRATIFIED_EXTRACTOR.md`](STRATIFIED_EXTRACTOR.md); reference code: `scripts/stratified_extractor.py` | `StratifiedKey.stratified_extracts`, `stratified_bsm` |
| **Key expansion: 192 secret bits → 512-bit pad** | **Proved**: 320 bits of net expansion in one use, advantage `≤ 2^-128` at 5% classical storage | `StratifiedKey512.stratified_bsm` |
| **Bounded key reuse:** the same key over `T` fresh broadcasts with late public seeds, adaptive storage, key disclosed at the end | **Proved**: advantage `≤ T · 2^{-128}` for both profiles; general `2T(ε + |σ|τ/2^N)` from `ExtractsQ` | `KeyReuse.stratified_reuse`, `StratifiedKey512.stratified_reuse`, `KeyReuse.reuse_advantage_le` |
| **Active authenticated records:** adaptive messages, storage and candidate choices, with verification feedback | **Proved:** real/ideal distance and lifetime integrity `≤ Tδ`; message-pair advantage `≤ 2Tδ`, where `δ = 2^-129 + 441/(2^127−1)`. Sequential digit-level game; one verification per fresh pad and authentic control inputs | `ActiveRecord.active_distance`, `lifetime_integrity`, `active_confidentiality`; [scope](ACTIVE_RECORD.md) |
| **One use against quantum storage:** any encoding into a `d`-dimensional quantum memory; measurement after key, seed and ciphertext | **Proved**: `(P(m₀) − P(m₁))² ≤ 2^ℓ · d · F / \|Ω\|`; `≤ 2^-128` at 30,208 qubits (256-bit profile) and 48,384 qubits (512-bit profile); `≤ 2^-280` at 50,000 qubits with 133-byte blocks. Does not use key secrecy; reuse and the original layouts at 50,000 qubits are open | `QuantumStorage.quantum_pair_sq_le`, `stratified_quantum`, `stratified512_quantum`, `blocks133_quantum` |

For quantum storage, see the [one-use finite bounds and smoothing analysis](QUANTUM_STORAGE.md). The Lean reuse theorems above concern classical storage.

## Why the Fourier method alone does not reach it

*(Corrected after review: an earlier version counted a factor `2^ℓ` twice.)*

Normalize parity biases as `b_S = E[(-1)^{⟨S,Y⟩}]` and put `L = 2^ℓ`.
Parseval gives `Σ_y (p_y − 1/L)² = L^{-1} Σ_{S≠0} b_S²`, and Cauchy–Schwarz
cancels that `L^{-1}` when converting to total variation. After averaging
over the disclosed view, the L2 / XOR-lemma bound is
`½ (Σ_{S≠0} E b_S²)^{1/2}`.

Suppose the whole pad for a fixed key `κ₀` can be computed during storage
(true when no fresh seed arrives later). The adversary can then store
those `ℓ` bits, which makes every parity fully biased when `κ = κ₀`. So
`E b_S² ≥ 2^{-|κ|}` for every `S ≠ 0`, and the bound is at least
`½ ((2^ℓ − 1) 2^{-|κ|})^{1/2}`. Certifying error `2^{-t}` this way requires
`|κ| ≥ log₂(2^ℓ − 1) + 2t − 2 ≈ ℓ + 2t − 2`: the key must be longer than the
output.

This is a limit of the proof technique, not of the schemes. The real
advantage of that adversary is only about `2^{-|κ|}`. It also does not
apply when an independent public seed arrives **after** storage, as in
draft PR #2. That is why the sample-then-hash construction can expand the
key: its proof uses min-entropy counting for the sample and the leftover
hash lemma only for the late-seeded hash.

## The target construction (Vadhan 2004, "sample then extract")

1. **Sample.** The secret key `κ` selects `t` positions `T(κ) ⊆ [N]` using
   an **averaging sampler** with a short seed. Expander random walks need
   `|κ| = O(log N + log 1/ε)`. A uniform `t`-subset is simpler but costs
   `t log N` bits, which is too much for expansion.
2. **Extract.** Output `Ext(R|_T, z)`, where `z` is a **public** seed chosen
   after the broadcast. It is independent of what the adversary stored, so
   it need not be secret and does not count toward the key.

The reduction `KeyExpansion.bsm_of_extractor` already covers step 2's role.
If `(κ, z) ↦ Ext(R|_{T(κ)}, z)` satisfies `Extracts τ ε` for
`τ ≈ ε 2^{N-s}`, the scheme has advantage `≤ 2(ε + δ)`.

## Milestones

* **M1. Sources and distance.** Min-entropy, convex combinations of flat
  sources, and statistical distance with the data-processing inequality.
  Partly in place: flat sources and the leakage lemma.
* **M2. Averaging samplers.** A tail bound for the sampler. Options:
  Hoeffding/hypergeometric for uniform `t`-subsets (simplest, no
  expansion), or the expander Chernoff bound (Gillman; Healy) for short
  seeds. That needs spectral graph theory in Lean.
* **M3. Sampling lemma** (Nisan–Zuckerman; Vadhan, Lemma 4). If `X` has
  min-entropy rate `δ`, then for most samples `X|_T` is close to having
  min-entropy rate about `δ − θ`.
* **M4. Extractor on the sample. Done** (`PSIC/LeftoverHash.lean`). This
  is the leftover hash lemma for sub-probability weights, which is the form
  needed when hashing only the "good" mass, together with two-universality
  of Toeplitz matrices. What remains is to compose M3 and M4 into `Extracts`
  for a local scheme.

**Update:** draft PR #2 avoids M2 and M3 with a stratified sampler (one block per row) and a direct counting argument. It is now mechanized in `PSIC/BlockSampler.lean` and `PSIC/StratifiedKey.lean`. The remaining notes describe the general route.

Only M2 with a short-seed sampler gives real expansion in general. With uniform
`t`-subsets, M1–M4 give a correct multi-bit scheme with a public seed
whose secret key is `t log N` bits. That is still not shorter than the
output.

## Alternative target

Dziembowski–Maurer (2004): the key is `k` positions `s₁, …, s_k`, and the
`n`-bit pad is `Y_i = ⊕_j R[s_j + i]`. Their proof is combinatorial (block
min-entropy), not Fourier. With no late seed, the XOR-lemma route cannot
prove it with `n` larger than about `|key| − 2t`.
