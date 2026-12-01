# Two-receiver testbed (192-bit key → 512-bit pad)

**What this is.** This is an executable, falsifiable run of the protocol that `StratifiedKey512.stratified_bsm` (one use) and `StratifiedKey512.stratified_reuse` (one key over fresh broadcasts) are about. A broadcaster sends a fresh 125,000-byte broadcast. Alice and Bob each keep only the 48 blocks their shared 24-byte key selects. A bounded recorder keeps at most 6,250 bytes. Only after every participant's storage phase has closed does the harness draw the independent public seed. Alice then encrypts a fixed 64-byte record and Bob recovers it. The run reports exactly what each participant carried across the deadline.

**What this is not.** It proves nothing. The $2^{-128}$ bound is the Lean theorem. The testbed checks the byte algorithm across real read boundaries, the round discipline, failure behaviour, and the harness's own storage accounting. It also has **no message authentication** yet, which is the [next step](#next-separate-hosts-and-authenticated-messages).

```bash
python3 scripts/psic_testbed.py run                         # one live round
python3 scripts/psic_testbed.py run --rounds 32             # 32 independent one-use trials
python3 scripts/psic_testbed.py run --rounds 32 --key-mode reuse
python3 scripts/psic_testbed.py run --vectors --rounds 3    # published test vectors
python3 scripts/psic_testbed.py run --scenario double-seed
python3 scripts/test_psic_testbed.py                        # unit + end-to-end tests
```

The testbed uses the Python standard library only. It calls the reference implementation ([`scripts/stratified_extractor.py`](../scripts/stratified_extractor.py)) for block addresses and the Toeplitz pad, so there is one source of truth for the byte algorithm.

## Roles and the round

Every role is a separate OS process, and they talk over TCP.

| Role | Holds before the round | Does |
|---|---|---|
| broadcaster | nothing | Draws 125,000 bytes from `os` randomness and sends the same frame to every subscriber. It never reads from a subscriber connection and drops the payload after sending. |
| alice, bob | the sampling key(s), a pad ledger | Read the whole frame forward-only in their own chunk sizes (default 1,000 and 4,096 bytes), keep the 48 selected blocks, and verify the frame checksum. |
| recorder (bounded) | nothing | The adversary. It carries ≤ 6,250 bytes across each deadline, and at most one carry survives into the next round. The default strategy guesses a key and keeps that key's 48 blocks (6,217 bytes). |
| recorder (control) | nothing | Keeps every frame. After the test-only key disclosure it must recover every record. |
| coordinator | — | The harness: it opens the round, waits for every storage phase to close, has the recorders probe for a replay, *then* draws and releases the seed, relays the ciphertext, discloses keys to the recorders on the schedule below (test only), and checks the outcome. |

One round:

1. The coordinator sends `PREPARE` to the broadcaster, which opens a fresh listening port for this round only, and then `OPEN {round, key index}` to every receiver.
2. Each receiver's **gate** starts a storage-phase child process. The child connects, shuts down its write side (subscribers never send), reads the frame, and writes its carry to stdout. Then it exits.
3. The gate counts the carry and enforces the cap. It replies `COMMIT {status, reason, carried_bytes, composition, storage_closed}`. If any control message arrives while the child is still running, the gate aborts the round.
4. All commits are in and the broadcaster has reported `SENT` and closed the round's port, so storage is closed. The coordinator sends `PROBE`, and each recorder tries to fetch the round's broadcast again. That must fail.
5. The coordinator draws the seed with `secrets.token_bytes(6208)` and sends `SEED {round, seed}`.
6. Alice checks her ledger and appends the round, broadcast digest and seed digest (fsync) **before** computing and sending `CIPHERTEXT {round, seed digest, ciphertext}`.
7. Bob checks that the ciphertext is bound to his round and his seed. He records it in his ledger, then releases the plaintext.
8. Test only: keys are disclosed to the recorders on the schedule below, and each recorder tries to recover the record.

### Key schedules

The key-disclosure schedule must match the theorem being exercised. If one key served every round and was disclosed after each round, the bounded recorder would know, from round two onward, exactly which 6,144 bytes to keep. That is well within its cap, and every later round would be outside both theorems. The run therefore uses one of two schedules:

| `--key-mode` | Keys | Disclosure to the recorders | Matches |
|---|---|---|---|
| `one-use` (default) | an independent 24-byte key per round (`OPEN` carries the key index) | right after that round's commitments | independent trials of `stratified_bsm` |
| `reuse` (forced for `--vectors` and the replay scenarios) | one key for every round | only after the final round's commitments | `stratified_reuse`, where the key is disclosed after the last storage |

**Provisioned keys are validated.** A key file must hold whole 24-byte entries. For one-use runs, the standalone coordinator refuses, before any round opens, a file whose one-use slots repeat a value. Alice and Bob refuse at commit a one-use round whose slot value appears in another slot, or whose slot their ledger has already used. They do this even when the coordinator has no key file. Errors name slot indices, never key material.

The coordinator logs every commit and disclosure with a sequence number. The check *no key reached the bounded recorder before its last storage commitment under that key* fails if any disclosure precedes a bounded commitment that uses the same key. A unit test confirms that it rejects the original one-key-per-run schedule.

### What the recorders receive after commitment

Recorders receive only the round id (public header data), the seed, the ciphertext and, in tests, the key. This matches the distinguisher's inputs in the theorems: the bounded state, the key, and the seed–ciphertext transcript. **No protocol message carries the broadcast digest.** Alice and Bob keep it in their local ledgers, and Bob binds the ciphertext to the round id and seed digest alone. Anything a recorder wants from the broadcast, digest included, has to come out of its own 6,250 bytes.

### Harness telemetry is assumed private

The harness also runs lab-plane control connections between the coordinator and every role, and the theorem comparison assumes **no recorder can observe them**. After storage closes they carry:

| Message | Carries | Why it must stay away from recorders |
|---|---|---|
| broadcaster `SENT` | the broadcast digest | 32 bytes of side information about the broadcast, free of the storage cap |
| Alice's and Bob's `RESULT` (`pad_inputs`) | the broadcast digest | as above |
| Bob's `RESULT` | the recovered plaintext | it is the test oracle, and would hand over the record outright |
| every `COMMIT` | status, carry size, reception counts, timing | key-independent, but there is no reason to expose it |

Authentication alone would not help, because it leaves the contents readable. In the single-host runs these connections are loopback TCP sockets between processes the harness owns, and a recorder process never holds them. For a shared-link test, carry this telemetry on an isolated or confidential channel (a separate management network or a VPN), or turn it off. Otherwise the digest's disclosure has to be accounted for in the bound, and the plaintext oracle invalidates the run.

### Wire formats

* **Frame (125,061 bytes):** `"PSICBC01"` ‖ profile `0x02` ‖ round id (16) ‖ length (u32, big-endian) ‖ broadcast (125,000) ‖ SHA-256 of everything before it. The checksum detects truncation and corruption. It is **not** authentication.
* **Carry:** tag (1) ‖ round id (16) ‖ SHA-256 of the broadcast (32) ‖ body. Every byte of it is counted, including metadata. The digest is computed during storage, so it is part of the carry like anything else.
* **Control:** length-prefixed JSON.

## Storage accounting

The carry is the child process's stdout, and the child has exited before the seed exists. So **the carry is the only broadcast-dependent state that crosses the deadline** from a receiver's storage phase. The gate measures it; nothing is self-reported. A typical round:

| Participant | Carried across the deadline | Composition |
|---|---:|---|
| broadcaster | 0 B | payload dropped after sending (live mode) |
| coordinator | 32 B | broadcast digest (harness telemetry, never sent to a participant) |
| alice, bob | 6,193 B | selected blocks 6,144 + broadcast digest 32 + round id 16 + tag 1 |
| recorder (bounded) | 6,217 B ≤ 6,250 | blocks for a guessed key 6,144 + guessed key 24 + metadata 49 |
| recorder (control) | 125,049 B | entire broadcast 125,000 + metadata 49 |

Three mechanisms show that the accounting has teeth:

* **Control.** After the test-only key disclosure, the full recorder reconstructs the pad and the record in every round, under both key schedules. The protocol therefore depends on the storage assumption, not on secrecy of the format.
* **Replay probe.** After each deadline, every recorder tries to fetch the broadcast again, whether or not keys are disclosed. A pass requires an explicit "nothing fetchable" from the bounded recorder in every round. A missing probe result fails.
* **Leak detection.** `--scenario leak-replay` makes the broadcaster keep serving the frame after the deadline. The probe reports it, the run exits non-zero, and with disclosure the bounded recorder also recovers the record. A harness bug of this kind cannot pass silently.

Without key disclosure (`--no-disclose`), recovery is **untested**. Both recovery checks are then reported as `SKIP`, not as passes. A clean run also requires both recorders to have committed in every round, so a recorder that failed cannot count as a negative result.

Note that Alice's and Bob's own carries (6,193 bytes) also fit under the 6,250-byte cap. Retaining one key's sample is cheap. The bound protects against an adversary who does not know which sample to keep.

**Limits of the enforcement.** The single-channel argument assumes the storage-phase child is the code under test, which it is in the lab. Nothing is sandboxed: a malicious child could write to disk, and Python cannot zeroize freed memory. OS-level confinement (namespaces, seccomp, a read-only filesystem) would be needed to enforce the cap against arbitrary code.

## Acceptance tests

| Acceptance test | How it is exercised | Result |
|---|---|---|
| Byte agreement | Three published vectors (`scripts/testbed_vectors.json`). The streaming reader is checked against the reference at chunk sizes 1, 7, 127, 128, 129, 1,000, 1,460, 4,096 and 65,536 bytes, the whole frame, and randomly jittered reads. End to end: live rounds and vector rounds with different Alice, Bob and broadcaster chunk sizes. | Pass. 32/32 live rounds recover the record under each key schedule. |
| Seed timing | `early-seed`: the seed arrives while storage is open. `wrong-round-seed`. `double-seed`. | Fail closed. Early and wrong-round seeds: no ciphertext, no plaintext. Double seed: Bob discards the round, and Alice emits at most one ciphertext and raises an alarm. |
| Replay and restart | `replay`: same round id, broadcast and seed. `replay-frame`: a recycled broadcast under a fresh round id and seed. `restart-alice`: Alice's process is killed right after emitting a ciphertext, restarted with the same ledger, and the round is replayed. | Refused by the ledger ("round already consumed" or "broadcast already used"). No second ciphertext, no second acceptance. |
| Loss and truncation | `truncate`: the frame is cut mid-payload for everyone. `bob-loss`: Bob loses the last byte. Unit tests cut and corrupt the frame at many positions, including inside and outside selected blocks. | No accepted plaintext. Every receiver's feedback is identical (`aborted`, `incomplete frame`, 0 bytes) for every key and strategy. |
| Storage accounting | Every round: bounded carry ≤ 6,250 B, the replay probe, recovery after disclosure, and the key-schedule check. `overflow`: a recorder that writes one byte over the cap is discarded by the gate. `leak-replay`: see above. | Pass. The deliberate leak is caught, with or without disclosure. |

**Feedback reveals no positions.** A receiver's status depends only on the whole frame (length, header, checksum). Every receiver reads every byte, and an honest receiver's carry size is constant. `COMMIT` therefore carries nothing key-dependent, and no digest of the sample is ever sent or stored. Read timing and TCP flow control are not analysed; that belongs with the measurements in the next step.

**Ledger.**
* It is append-only and fsync'd, and it stores only public digests (round id, broadcast SHA-256, seed SHA-256).
* There is a **single writer**. The owner holds an exclusive `flock` on `<ledger>.lock` for its whole lifetime, so a second process opening the same ledger is refused, and two processes can never both pass the duplicate check on stale state. The kernel releases the lock when the owner exits, so a restart works; a test covers both directions.
* Alice writes before she emits, so a crash between the two loses the round rather than reusing the pad. This ordering is by construction; the end-to-end restart test kills her *after* emission.
* A recycled seed is refused even under a fresh broadcast, because the proof assumes independent seeds.

## Not covered yet

* **Integrity and authentication.** The pad is a one-time pad, so it is malleable: anyone on the path can flip ciphertext bits and Bob will accept the altered record. The harness check "every accepted plaintext is the exact record" holds only because nothing in the lab tampers. Bindings to round and seed are checked, but they are unauthenticated. Broadcaster equivocation (different frames under one round id) is also not detected before decryption.
* **Separate hosts.** The `coordinator`, `broadcaster` and `participant` subcommands take addresses and run on separate hosts, but they have been exercised only on loopback so far (`test_separately_started_roles`). There is no multicast yet.
* **Adaptive reuse adversary.** In `reuse` mode, the bounded recorder carries at most one round's carry forward, but its strategy does not adapt to earlier seeds and ciphertexts as `stratified_reuse` allows. The theorem covers that adversary; the testbed's recorder is one fixed strategy.
* **The key is used only for sampling.** In particular, it is not used for authentication. That is deliberate: credentials for the authenticated channel should be separate.

## Next: separate hosts and authenticated messages

1. Move the broadcast to a one-way multicast link, and run the roles on separate hosts.
2. Carry `SEED` and `CIPHERTEXT` over an established authenticated channel with its own credentials. Bind the profile, round id, seed and ciphertext into the authenticated message. If the broadcast digest is added to the binding, account for it as side information in the bound, or keep it local as now.
3. Acceptance gate: **10,000 rounds** with zero silently corrupted or duplicate accepted records, under deliberate loss, reordering, tampering and receiver restarts. Report the abort rate, seed-release timing, receiver memory and valid-message latency.

## Deployment gate: who actually has bounded storage?

The whole broadcast is 125,000 bytes, and any ordinary participant can archive it. A lab recorder capped at 6,250 bytes tests the protocol, but running this software on an open network imposes that cap on no one else. Before any security pilot:

* Choose a setting with a defensible storage limit on the adversary, and justify the limit.
* Identify every later source of a replay: broadcaster logs, packet captures on any hop (the frame crosses the network in the clear), backups, and any retained generator seed that can regenerate a frame. Test-vector mode (`--vectors`) is a replay source by construction.
* If the setting needs a much larger broadcast, instantiate that parameter set in Lean and benchmark the receiver and entropy-source rates. A faster transmitter does not change the size of the proved instance.

## Baseline

On one host, all roles over loopback TCP, 32 one-use rounds with an independent key each:

* Bob recovered the record in 32/32 rounds, with a median of 3.9 ms (maximum 6.2 ms) from seed to accepted record.
* The bounded recorder held on average 3.3 of the 48 selected blocks (maximum 8), against an expectation of 48/16 = 3 for a guessed key.
* The replay probe found nothing in 32/32 rounds.
* The full-recording control recovered the record in 32/32 rounds after disclosure. The 32-round `reuse` run gives the same results.

Seed timing, with what each number measures:

* **0.10 ms (median; max 0.15 ms):** from the moment the coordinator held every `COMMIT` and `SENT` until it drew the seed. This includes sending `PROBE`. It is a coordinator-side interval.
* **0.36 ms (median; max 0.92 ms):** from the last gate reaping its storage child until the seed was drawn. These are wall-clock timestamps compared across processes, so they are meaningful only when all gates share the coordinator's clock, as on this single host.

Message ordering, not these intervals, is what establishes that the seed is drawn only after storage closes.
