# Deployment gate: what a bounded-storage deployment has to deliver

**Question.** The proved profiles use a 125,000-byte broadcast, which anyone can archive. What must a deployment deliver for the theorem to bind a real adversary, and what does that cost the honest parties?

**Answer in one line.** For an adversary that can carry *S* bits across the storage deadline, each round must broadcast at least *S / f* fresh uniform bits, where *f* is the fraction of the broadcast the adversary is allowed to keep. The honest parties' work depends only on *f*, not on *S*:

| *f* | Honest reads per round | Toeplitz seed | Pad compute |
|---|---|---|---|
| 5% | 5 KB | 5.2 KB | about 1 ms |
| 75% | 274 KB | 274 KB | about 42 ms |

So the whole cost of scaling up lands on the broadcast. The broadcaster must emit, and the receivers must be able to observe, *S / f* bits per round. As a transport-rate estimate, terabyte-class storage needs Gbit/s-class links, petabyte-class Tbit/s-class links, and exabyte-class is out of reach. Each estimate assumes a physical, uniform source at that rate, and none was measured (see the verdict).

## What is proved

[`PSIC/DeploymentProfile.lean`](../PSIC/DeploymentProfile.lean) states the stratified sampler once for every broadcast length *N*, storage bound *s*, *r* rows of *c* blocks of *b* bits and *ℓ*-bit pad. The hypotheses are plain integer inequalities, with *e₁ = e₂ = e₃ = 132*:

| | Hypothesis | Role |
|---|---|---|
| hN | *r c b ≤ N* | the layout fits |
| H₁ | *r c + e₁ + s + 130 + m h ≤ m b* | at most *m − 1* heavy blocks (step 1) |
| H₂ | *r (m−1)^(r−1) 2^e₂ ≤ ((r−1) c)^(r−1)* | a uniform key avoids them (step 2) |
| H₃ | *2^ℓ r² 2^(2e₃) ≤ 2^(2h)* | Toeplitz hashing (step 3) |
| H₄ | *2^−e₁ + 2^−e₂ + 2^−e₃ ≤ 2^−130* | total extractor error |

* `profile_extractsQ`: extractor error 2^−130 on flat sources of size 2^(N − s − 130).
* `profile_bsm`: **one use, message-pair advantage ≤ 2^−128** against any adversary storing at most *s* bits.
* `profile_reuse`: **one key over *T* fresh broadcasts, advantage ≤ *T*·2^−128**, with adaptive storage carried between rounds and the key disclosed after the last round.

**Why *N* can grow freely.** In the heavy-block count, the *N − r c b* bits outside the blocks cancel. Only the storage *s* has to be absorbed, by *m* heavy blocks of *b − h* bits each. So for a fixed ratio *s / N*, the rows *r*, block size *b* and honest reads *r b* stay the same as *N* grows. Only the number of columns *c* grows, and with it the key, by *r·log₂ c*.

**Instances.** Thirteen concrete profiles are proved: the 50,000-bit lab size and 1 TB, 1 PB and 1 EB of adversary storage at *f* = 5%, 25%, 50% and 75%. Each broadcast is a whole number of bytes, rounded up, so the adversary's share is at most *f*. At 75% that means *N* = ⌈4S/3⌉ rounded up to a multiple of 8, and the share is slightly below 75%. Each has a one-use theorem (`tb_5_bsm` … `eb_75_bsm`) and a key-reuse theorem (`tb_5_reuse` … `eb_75_reuse`). All depend only on Lean's three standard axioms. For example:

```text
eb_75_bsm : Fintype.card σ ≤ 2 ^ 8000000000000000000 → ∀ (f : Str 10666666666666666672 → σ) …,
  |prob (Ext eb_75_layout 512) f D m₁ - prob (Ext eb_75_layout 512) f D m₀| ≤ 1 / 2 ^ 128
```

Lean never evaluates anything like 2^N. It checks only the integer side conditions, and the whole file compiles in about 6 seconds. [`scripts/deployment_params.py`](../scripts/deployment_params.py) solves the same inequalities with exact integers. For each block size it picks the fewest rows, then the profile with the fewest honest reads. It also generated the Lean instances, and `--check-lean` (run in CI) confirms the Lean file matches the solver exactly. Its tests also confirm that the checker is sensitive: doubling the storage, removing heavy blocks, lowering the hashing threshold or adding a column each fails the matching hypothesis.

## The parameter table

Broadcast volume per round, honest cost, and the sustained broadcast rate the round length implies. All values are for a 512-bit pad and 2^−128 per use.

| Adversary storage | *s/N* | Broadcast per round | Honest reads | Seed | Key | Rows × block | Rate, 1 h rounds | Rate, 1 day rounds |
|---|---|---|---|---|---|---|---|---|
| 50,000 bits (lab) | 5% | 125 KB | 5,120 B | 5.18 KB | 183 bits | 40 × 1,024 bits | 278 bit/s | 12 bit/s |
| 1 TB | 5% | 20 TB | 5,120 B | 5.18 KB | 1,275 bits | 40 × 1,024 bits | 44.4 Gbit/s | 1.85 Gbit/s |
| 1 TB | 25% | 4 TB | 14,080 B | 14.1 KB | 3,089 bits | 110 × 1,024 bits | 8.89 Gbit/s | 370 Mbit/s |
| 1 TB | 50% | 2 TB | 52,736 B | 52.8 KB | 5,186 bits | 206 × 2,048 bits | 4.44 Gbit/s | 185 Mbit/s |
| 1 TB | 75% | 1.33 TB | 273,920 B | 274 KB | 11,885 bits | 535 × 4,096 bits | 2.96 Gbit/s | 123 Mbit/s |
| 1 PB | 5% | 20 PB | 5,120 B | 5.18 KB | 1,673 bits | 40 × 1,024 bits | 44.4 Tbit/s | 1.85 Tbit/s |
| 1 PB | 25% | 4 PB | 14,080 B | 14.1 KB | 4,185 bits | 110 × 1,024 bits | 8.89 Tbit/s | 370 Gbit/s |
| 1 PB | 50% | 2 PB | 52,736 B | 52.8 KB | 7,239 bits | 206 × 2,048 bits | 4.44 Tbit/s | 185 Gbit/s |
| 1 PB | 75% | 1.33 PB | 273,920 B | 274 KB | 17,217 bits | 535 × 4,096 bits | 2.96 Tbit/s | 123 Gbit/s |
| 1 EB | 5% | 20 EB | 5,120 B | 5.18 KB | 2,072 bits | 40 × 1,024 bits | 44.4 Pbit/s | 1.85 Pbit/s |
| 1 EB | 25% | 4 EB | 14,080 B | 14.1 KB | 5,281 bits | 110 × 1,024 bits | 8.89 Pbit/s | 370 Tbit/s |
| 1 EB | 50% | 2 EB | 52,736 B | 52.8 KB | 9,292 bits | 206 × 2,048 bits | 4.44 Pbit/s | 185 Tbit/s |
| 1 EB | 75% | 1.33 EB | 273,920 B | 274 KB | 22,548 bits | 535 × 4,096 bits | 2.96 Pbit/s | 123 Tbit/s |

`python3 scripts/deployment_params.py` prints the full table, including 1-second and 1-minute rounds, and every profile's parameters. The key column is entropy, *r·log₂ c*. With key reuse, one key serves *T* rounds at a cost of *T*·2^−128, so even the largest key (2.8 KB) is a one-time provisioning cost.

**The storage-fraction lever.** Letting the adversary keep a larger fraction shrinks the broadcast, which can be at most 1/*f* times the adversary's storage. The price is more rows, and so more honest reads. Above about 61% (1 − *h/b* with 1,024-bit blocks), larger blocks are needed. *f* = 75% uses 4,096-bit blocks and 535 rows, and *f* close to 100% is unreachable at any practical size. Going from 5% to 75% cuts the broadcast 15-fold for 53 times the honest reads, which are still only 274 KB.

## Two ways to read *s*

The theorem's *s* counts every bit the adversary carries across the storage deadline: disk, memory, anything.

1. **Capacity-bound adversary.** *s* is the archive the adversary can devote to a round. Each round then needs *N ≥ s / f*, however long the round lasts. Longer rounds lower the rate but not the volume. This is the table above.
2. **Capture-rate-bound adversary.** If the adversary can record at most *B* bits per second during a round of length *W*, then *s ≤ B·W*, and the requirement becomes a rate ratio: the broadcast rate *R = N / W* must satisfy *R ≥ B / f*. Short, very fast rounds turn a capacity question into a recording-bandwidth question. That only helps if *B* really bounds everything the adversary can retain, buffers included.

Either way, the defensible quantity is a **physical limit on the adversary**, which the deployment has to justify. Nothing here imposes it, as the testbed's [deployment gate](TESTBED.md#deployment-gate-who-actually-has-bounded-storage) already notes.

## What the honest side costs (measured)

`python3 scripts/deployment_bench.py` measured one core of the development host (Intel Xeon @ 2.10 GHz, Python 3.13):

| Measurement | Rate per core |
|---|---|
| entropy: `os.urandom` (kernel ChaCha20 DRBG) | 4.9 Gbit/s |
| entropy: SHAKE-256 output | 3.1 Gbit/s |
| receiver: UDP ingest on loopback, 1,267-byte datagrams | 3.0 Gbit/s |
| receiver: UDP ingest on loopback, 9,000-byte frames | 13.4 Gbit/s |
| receiver: testbed stream selector with whole-broadcast SHA-256 | 12.3 Gbit/s |
| receiver: per-datagram HMAC-SHA256 verification | 4.2 Gbit/s |

| Honest reads | Toeplitz pad, one round |
|---|---|
| 5,120 B | 0.9 ms |
| 14,080 B | 2.2 ms |
| 52,736 B | 8.1 ms |
| 273,920 B | 42 ms |

Cores needed at those rates, as whole cores rounded up, with the fractional equivalent in parentheses:

| Profile | Rounds | Broadcast rate | Receiver cores (UDP jumbo ingest) | Source cores (`os.urandom`) |
|---|---|---|---|---|
| 1 TB, 5% | 1 h | 44.4 Gbit/s | 4 (3.32) | 9 (8.99) |
| 1 TB, 50% | 1 day | 185 Mbit/s | 1 (0.01) | 1 (0.04) |
| 1 PB, 5% | 1 day | 1.85 Tbit/s | 139 (138.44) | 375 (374.73) |
| 1 PB, 50% | 1 day | 185 Gbit/s | 14 (13.84) | 38 (37.47) |
| 1 EB, 50% | 1 day | 185 Tbit/s | 13,844 (13,843.67) | 37,473 (37,472.56) |

The rates vary by tens of percent from run to run on a shared host. The table comes from one recorded run, and the script prints its own.

What these numbers mean:

* **Selecting the blocks and computing the pad is cheap at every scale.** The cost is in *seeing* the stream. A receiver on a shared medium must ingest the whole broadcast unless the broadcast is **channelized**, for example into time slots or wavelengths, so that a receiver can tune to just its *r* blocks. At those rates that is a hardware and NIC design problem, not something Python should do. The software figures are a floor.
* **The testbed's per-broadcast SHA-256 digest and per-datagram HMAC do not scale** to Tbit/s on general-purpose cores.

**Receiver optimizations are outside the proved transcript unless they leak nothing about the key.** `profile_reuse` gives the adversary the public seeds and ciphertexts, and nothing else that depends on the reused key. Channelized tuning, or authenticating only the datagrams a receiver keeps, can add such a dependence. Suppose a receiver sends its ciphertext only when its kept datagrams authenticate. An attacker who corrupts one datagram then learns, from whether a ciphertext follows, whether that block was selected. That is a **selective-failure leak** of the sampling key, and under key reuse it accumulates across rounds. Any such optimization needs two conditions before the reuse theorem carries over to it:

1. **Private tuning.** Which channels or slots a receiver captures must not be observable: no requests upstream, no timing or power side channel tied to the selection.
2. **Key-independent observable progress.** Everything the receiver does that others can see (commit, abort, send, retry) must depend only on data that does not depend on the key. For example, abort on a per-round commitment over *all* datagrams that every receiver checks the same way, never on the authenticity of just the kept blocks.

The testbed meets the second condition by construction: every receiver reads and authenticates every datagram, and its `COMMIT` status and counts are key-independent. A receiver that relaxes either condition needs its own transcript model and bound before the reuse claim applies to it.
* **The entropy rows are an upper bound on a CPU emitting candidate bytes, not a source of uniform randomness.** The theorem needs a uniform broadcast. A DRBG output is only pseudorandom, and anyone holding its seed can replay the whole round. A deployment needs physical entropy at the broadcast rate, kept nowhere. Physical sources were not measured here.

## Verdict for the deployment gate

| Adversary class | Status |
|---|---|
These are **transport-rate estimates**, not deployment results. Each assumes a qualifying source: physical, uniform, at the broadcast rate, retained nowhere. Each also assumes the adversary's storage (or capture) limit actually holds. Neither assumption was measured. The measured numbers are loopback ingest and the output rate of software generators. A physical pilot that measures a qualifying source together with real receivers is what would upgrade a row to a deployment result.

| Adversary class | Transport-rate estimate |
|---|---|
| **Terabyte-class** (a compromised endpoint, a small actor) | **Within reach of commodity networking.** 1.33–20 TB per round: 123 Mbit/s – 1.85 Gbit/s for daily rounds, or 3–44 Gbit/s for hourly ones. A handful of cores would ingest this. The entropy source is the open requirement. |
| **Petabyte-class** | **Dedicated infrastructure only.** Daily rounds need 123 Gbit/s – 1.85 Tbit/s of fresh physical randomness, and channelized receivers meeting the two conditions above. |
| **Exabyte-class** (a large archive operator) | **Not reachable.** 123 Tbit/s – 1.85 Pbit/s for daily rounds. |

So a pilot should do the following:

* Name its adversary class.
* Justify the storage limit, as capacity or as capture rate.
* Use the matching proved profile.
* Show a qualifying source.
* Close the replay sources: broadcaster logs, captures and mirror ports, backups, and retained generator seeds.

## Not covered

* **Physical entropy and channelization.** Neither was measured or built. They are the two engineering prerequisites the table exposes.
* **Adversary storage estimates.** The budgets are inputs, not claims about any real adversary.
* **Quantum memory at deployment scale.** `QuantumStorage` gives the dimension bound for any sampler: *(P₀ − P₁)² ≤ 2^ℓ · d · F / |Ω|*, where *F/|Ω| = 2^−(sample bits)*. Against *q* qubits it therefore needs about *q + ℓ + 256* sampled bits, which is far more than these profiles' 40,960–2.2 million. These profiles are classical-storage results.
* **Integrity.** The deployment profiles above certify 512 output bits. The [authenticated lab profile](TESTBED.md#record-authentication) certifies 768 output bits. Extending that record MAC to the larger profiles requires certifying their extra 256 bits per round.
