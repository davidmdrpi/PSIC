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
| A short-key locally computable extractor | **Open**: M1–M3 below. A candidate with a written proof is in draft PR #2 | — |

## Why the existing Fourier method cannot reach it

Every bound so far controls the pad through its Fourier coefficients. For
an `ℓ`-bit pad, the L2 form of the XOR lemma bounds the statistical distance
by `½ · (2^ℓ Σ_{S≠∅} E bias_S²)^{1/2}`, which involves all `2^ℓ − 1` output
parities. The adversary can always store the `ℓ` pad bits produced by
**one fixed key** `κ₀`, which costs only `ℓ` bits of storage. Every parity
`S` is then fully biased when `κ = κ₀`, so `E_κ bias_S² ≥ 2^{-|κ|}` for
**every** `S ≠ ∅`. The L2 bound is then at least
`½ (2^ℓ (2^ℓ − 1) 2^{-|κ|})^{1/2}`. So the method can certify statistical
distance `≤ 2^{-t}` only when `|κ| ≳ 2ℓ + 2t`, i.e. when the key is longer
than the output.

This is a limit of the proof technique, not of the schemes. The real
advantage of that fixed-key adversary is only about `2^{-|κ|}`. The same
barrier applies to any construction whose security argument averages
squared biases over a secret seed. That includes leftover-hash-lemma
extractors with the seed counted as key. The way around it is the
min-entropy (L1) framework.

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

Only M2 with a short-seed sampler gives real expansion. With uniform
`t`-subsets, M1–M4 give a correct multi-bit scheme with a public seed
whose secret key is `t log N` bits. That is still not shorter than the
output.

## Alternative target

Dziembowski–Maurer (2004): the key is `k` positions `s₁, …, s_k`, and the
`n`-bit pad is `Y_i = ⊕_j R[s_j + i]`. Their proof is combinatorial (block
min-entropy), not Fourier. For the reason above, the XOR-lemma route cannot
prove it with `n` larger than about `|key|/2`.
