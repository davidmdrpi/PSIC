# Two-receiver testbed (192-bit key, 64-byte authenticated records)

Wire profile 3 extracts 768 bits per broadcast. The first 512 encrypt the record and the remaining 256 authenticate it. See [Record authentication](#record-authentication) for the one-attempt theorem and wire encoding.

1. A broadcaster sends a fresh 125,000-byte broadcast over a one-way UDP multicast link.
2. Alice and Bob each keep only the 48 blocks their shared 24-byte key selects. A bounded recorder keeps at most 6,250 bytes.
3. Only after every participant's storage phase has closed does the harness draw the independent public seed and send it as an authenticated beacon.
4. Alice encrypts a fixed 64-byte record, and Bob recovers it from an end-to-end authenticated ciphertext.

The run reports exactly what each participant carried across the deadline. A soak mode puts the protocol behind an adversarial network that drops, duplicates, tampers with, reorders and replays messages, and kills and restarts the receivers.

Lean proves one-record confidentiality for the public seed, ciphertext and tag in `RecordMAC.record_bsm`. The testbed checks the protocol behavior below.

* the byte algorithm across real read boundaries;
* the round discipline;
* integrity, replay and crash behaviour, which are protocol responsibilities outside the theorem;
* the harness's own storage accounting.

```bash
python3 scripts/psic_testbed.py run                          # one live round (multicast)
python3 scripts/psic_testbed.py run --rounds 32 --transport tcp
python3 scripts/psic_testbed.py run --rounds 32 --key-mode reuse
python3 scripts/psic_testbed.py run --vectors --rounds 3     # published test vectors
python3 scripts/psic_testbed.py run --scenario double-seed   # see "Scenarios"
python3 scripts/psic_testbed.py soak --rounds 10000          # the acceptance gate
sudo scripts/netns_lab.sh 3                                  # every role on its own network stack
python3 scripts/test_psic_testbed.py                         # unit + end-to-end tests
```

The testbed uses the Python standard library only. It calls the reference implementation ([`scripts/stratified_extractor.py`](../scripts/stratified_extractor.py)) for block addresses and the Toeplitz pad, so there is one source of truth for the byte algorithm. The network and authentication code is in [`scripts/psic_net.py`](../scripts/psic_net.py).

## Roles and the round

Every role is a separate OS process.

| Role | Holds before the round | Does |
|---|---|---|
| broadcaster | the `broadcast` credential | Draws 125,000 bytes from `os` randomness and multicasts them as 105 authenticated datagrams. It never receives from a receiver and drops the payload after sending. |
| alice, bob | sampling key(s), credentials, a pad ledger | Verify and reorder the datagrams, keep the 48 selected blocks, and fail closed on any gap, bad tag or equivocation. |
| recorder (bounded) | nothing | The adversary. It carries ≤ 6,250 bytes across each deadline, and at most one carry survives into the next round. The default strategy guesses a key and keeps that key's 48 blocks. |
| recorder (control) | nothing | Keeps every broadcast. After the test-only key disclosure it must recover every record. |
| coordinator | the beacon credentials | The harness, the seed beacon and the relay. In `soak` it is also the network adversary. |

One round:

1. The coordinator sends `PREPARE` to the broadcaster and `OPEN {round, key index}` to every receiver.
2. Each receiver's **gate** starts a storage-phase child process. The child joins the multicast group, signals *joined* with one byte, receives and verifies the round's datagrams, and writes its carry to stdout. Then it exits. Once every child has joined, the coordinator tells the broadcaster `GO`.
3. The gate counts the child's output and enforces the cap. It replies `COMMIT {status, reason, carried_bytes, composition, storage_closed, reception stats}`. If any control message arrives while the child is still running, the gate aborts the round.
4. All commits are in and the broadcaster has reported `SENT`, so storage is closed. The coordinator sends `PROBE`, and each recorder listens for the round's broadcast again. Nothing may arrive.
5. The coordinator draws the seed with `secrets.token_bytes(6240)` and sends `SEED {profile, round, seed, key_slot, key_epoch, key_mode}`, authenticated separately to Alice and to Bob. The recorders get the same seed unauthenticated.
6. Alice verifies the seed's tag and checks her ledger. She appends the round, broadcast digest and seed digest (fsync) **before** computing and sending `CIPHERTEXT {profile, round, seed digest, ciphertext, key_slot, key_epoch, key_mode}`, with a one-time polynomial tag.
7. The coordinator relays the ciphertext to Bob and the recorders. Bob checks the public schedule, consumes the round in his durable ledger, then verifies the tag before releasing plaintext. A ciphertext that arrives before Bob's seed is held until the seed arrives.
8. Test only: keys are disclosed to the recorders on the schedule below, and each recorder tries to recover the record.

The coordinator also uses lab-plane messages (`OPEN`, `SYNC`, `CLOSE`, `RESULT`) to orchestrate and observe. These exist only in the harness and are never subjected to faults. `SYNC` returns once a participant has processed everything sent before it, so the coordinator never has to guess what a dropped or rejected message caused.

### Credentials and authentication

`psic_testbed.py keygen` writes one credentials file per role (mode 0600). Each file holds only that role's keys, and every key is independent of the sampling keys. Credential and sampling-key files are created with `O_EXCL` and `O_NOFOLLOW`, so they are private from the first byte. `keygen` refuses to overwrite an existing file or a symlink, and checks this before it writes anything. Pass `--rotate` to replace them. Each new file is then written to a fresh 0600 temporary file, fsynced and renamed into place. The rename replaces a symlink itself, never its target. If a rotation is interrupted, each file is either the old one or the new one. A credential set left partly rotated fails closed, because the tags no longer verify.

| Credential | Held by | Authenticates |
|---|---|---|
| `broadcast` | broadcaster, alice, bob | every broadcast datagram (or TCP frame) |
| `beacon-alice` / `beacon-bob` | coordinator and that receiver | the public seed, binding the profile, round id, seed, key slot, epoch and key-use mode |

A seed tag must be exactly 64 lowercase hex digits before it is compared in constant time. Any other value is an ordinary rejection, never an exception. That includes non-ASCII text, which `hmac.compare_digest` refuses with `TypeError`.

Every role validates its credentials file before it starts (`require_creds`). The file must be for that role, contain exactly the links assigned to that role, and use a distinct 32-byte key for each link. An honest receiver with a gap refuses to run, and an honest storage child refuses to parse an unauthenticated broadcast. That path is for recorders only.

Profile 3 uses HMAC-SHA256 for the broadcast and late seed. Updated receivers can read an older credentials file containing the retired Alice–Bob link. All participants need the same wire profile.

### Record authentication

The 96-byte Toeplitz output provides 64 encryption bytes, a 16-byte evaluation-point word and a 16-byte mask word. Let $p=2^{127}-1$. Decode each word as a big-endian integer. Values below $2p$ map to their residue modulo $p$, giving exactly two representatives for each field element. Either of the remaining two values aborts the round. With ideal independent words the probability of an honest abort from this check is at most $2^{-126}$. Each field key is fresh even in sampling-key reuse mode.

The tag authenticates these fields in order. Fixed-width integers are big-endian.

| Field | Bytes |
|---|---:|
| ASCII `PSIC/record/alice-to-bob/v3` and profile number 3 | 27 + 1 |
| Round ID and unsigned key slot | 16 + 8 |
| Mode (0 one-use, 1 reuse), UTF-8 epoch length, epoch | 1 + 1 + 0–255 |
| Complete public seed, ciphertext and final byte 0x01 | 6,240 + 64 + 1 |

Split the result into consecutive 15-byte little-endian digits $a_i$. The final nonzero byte preserves length, every digit is smaller than $p$, and the length field makes the epoch unambiguous. The tag is the canonical 16-byte big-endian encoding of $m+\sum_i a_i x^{i+1} \pmod p$. Each record has at most 441 digits. The seed digest in the JSON envelope must match the local seed digest. The tag calculation uses every byte of the locally authenticated seed, including the spare high bit that the Toeplitz hash ignores.

For one changed record after one observed tag, `RecordMAC.accepted_substitution` gives an acceptance probability of at most $441/(2^{127}-1)+2^{-129}<2^{-118}$ against at most 50,000 bits of classical storage. The attacker may choose the replacement and claimed tag after seeing the genuine tag. In the ideal experiment each observed tag fixes one mask per point, and at most 441 points solve the resulting nonzero polynomial. Rejected field words contribute zero. The strong-extractor theorem adds the one-round real-to-ideal cost. Lean models the digit vectors and the concrete bijection from the pad bits to the encryption and field words. Python implements framing, parsing, field arithmetic and the durable one-attempt rule. Public profile-3 vector digests cover the broadcast, ciphertext and tag. An independent direct polynomial sum checks the reference tag.

For passive confidentiality, `RecordMAC.recordProb` zero-extends each 512-bit message before XOR with the full pad. That leaves the two field words available to compute the public tag, or to suppress emission when a word is invalid. The observer sees the seed and the optional ciphertext/tag pair, and the storage strategy can use all earlier such observations. `record_reuse` gives message-pair advantage at most $T\,2^{-128}$ for fixed equal-length message sequences and fresh broadcasts and seeds, including final sampling-key disclosure. Public framing parameters (including the spare seed bit) can be fixed independently for each round. Active verification feedback is outside this passive confidentiality game. The separate `ActiveRecord.active_confidentiality` theorem includes it with the larger bound `2T·(2^-129 + 441/(2^127−1))`.

The theorem assumes a uniform broadcast, a fresh independent late seed and the authenticated inputs described above. `ActiveRecord.lifetime_integrity` now bounds any forged acceptance across `T` sequential reuse rounds by `T·(2^-129 + 441/(2^127−1))`, with adaptive storage and verification feedback. This theorem is about one submitted digit/tag candidate per fresh pad under authentic broadcast/seed delivery. Python serialization and the durable ledger remain implementation obligations. See [the active game and proof boundaries](ACTIVE_RECORD.md).

Bob records the round in his ledger before checking the first candidate with matching public context. A failed verification spends the attempt. Two different candidates held before seed arrival abort the round before Bob verifies either one. The `restart-bob-reject` scenario sends a bad tag followed by the valid copy, restarts Bob, and checks his refusal to reopen the round.

The 768-bit certificate uses 48 rows, 16 columns, 1,024-bit blocks, heavy threshold 523 and cutoff 102. The public seed is 49,919 bits on a 6,240-byte wire. The receiver samples 6,144 bytes and carries 6,193 bytes across the storage deadline, leaving 57 bytes relative to the 6,250-byte cap. The seed arrives after that deadline.

**Bob cannot silently decrypt with the wrong pad.** His broadcast is authenticated, so it equals Alice's. His seed is authenticated and bound into Alice's ciphertext tag, so it equals hers. His key is the slot the beacon authenticated and Alice's tag names (plus the provisioning epoch, `--key-epoch`). Each receiver checks that slot against the one it actually committed under, and fails closed on any difference. So Alice and Bob have the same key, the same broadcast and the same seed, and therefore the same pad. The `OPEN` message that tells a receiver which slot to use is lab-plane and unauthenticated, but a wrong slot there can only cause an abort. The `slot-mismatch` scenario and the soak's slot faults cover both detection paths.

### Key schedules

The key-disclosure schedule must match the theorem being exercised:

| `--key-mode` | Keys | Disclosure to the recorders | Matches |
|---|---|---|---|
| `one-use` (default; always in `soak`) | an independent 24-byte key per round | right after that round's commitments | independent trials of `RecordMAC.record_bsm` |
| `reuse` (forced for `--vectors` and the replay scenarios) | one key for every round | only after the final round's commitments | `RecordMAC.record_reuse`, where the key is disclosed after the last storage |

**Provisioned keys are validated.** A key file must hold whole 24-byte entries. For one-use runs, the standalone coordinator refuses, before any round opens, a file whose one-use slots repeat a value. Alice and Bob refuse at commit a one-use round whose slot value appears in another slot, or whose slot their ledger has already used. They do this even when the coordinator has no key file. Errors name slot indices, never key material.

The coordinator logs every commit and disclosure. The check *no key reached the bounded recorder before its last storage commitment under that key* fails if any disclosure precedes a bounded commitment under the same key. A unit test shows it rejects a one-key-per-run schedule with per-round disclosure.

### What the recorders receive after commitment

Recorders receive the round ID, seed, ciphertext and tag and, in tests, the sampling key. The one-round integrity theorem includes the tag in the attacker's observation. Alice and Bob keep the broadcast digest in their local ledgers. Any digest a recorder retains from the broadcast counts toward its 6,250-byte limit.

### Harness telemetry and the observer boundary

The harness runs lab-plane control connections between the coordinator and every role. The boundary for the theorem comparison is:

* **Trusted observers of test data:** the coordinator (it provisions the keys and chose the test record), the lab processes, and these control connections.
* **Untrusted:** the recorders and everything on the broadcast link and the relay path.

The comparison assumes no recorder can observe the control connections. After storage closes they carry:

| Message | Carries | Note |
|---|---|---|
| broadcaster `SENT` | the broadcast digest | 32 bytes of side information about the broadcast, free of the storage cap if exposed |
| Alice's and Bob's `RESULT` (`pad_inputs`) | the broadcast digest | as above |
| Bob's `RESULT` / `SYNCED` | `accepted` and `record_ok`: a local check against the expected test record | **no plaintext by default**; `--telemetry-plaintext` (lab diagnostics) adds it |
| recorders' `RESULT` / `FINAL_PART` | `accepted` and `record_ok` for their recovery attempt | the same verdict, no plaintext by default |
| every `COMMIT` | status, carry size, reception counts, timing | key-independent |

Bob validates the record locally because it is a fixed, public test record. With a private record, the check would have to stay local in the same way: a plaintext must never be sent to the harness over a connection an observer could read. Authentication alone would not help, because it leaves the contents readable.

In the single-host runs, the control connections are loopback TCP sockets between processes the harness owns, and a recorder process never holds them. In `netns_lab.sh` they are unicast TCP across the shared bridge. A learning bridge forwards them only to their endpoints, but a recorder that captures on a flooding or mirrored port would see the digests. That is acceptable for an emulation, but not for a test that relies on it. On a shared link, carry the control plane on an isolated or confidential channel (a separate management network or a VPN). Otherwise the digests' disclosure has to be accounted for in the bound.

### Wire formats

* **Datagram (≤ 1,267 bytes):** `"PSICDG02"` ‖ profile ‖ round id (16) ‖ index (u16) ‖ count (u16) ‖ offset (u32) ‖ length (u16) ‖ payload (≤ 1,200) ‖ HMAC-SHA256 tag (32). There are 105 datagrams per broadcast.
* **TCP frame (125,093 bytes; `--transport tcp`):** `"PSICBC01"` ‖ profile ‖ round id ‖ length ‖ broadcast ‖ SHA-256 ‖ HMAC tag.
* **Carry:** tag (1) ‖ round id (16) ‖ SHA-256 of the broadcast (32) ‖ body. Every byte is counted. For recorders, the join byte is counted too.
* **Seed and ciphertext:** JSON messages with a beacon HMAC on the seed and a one-time polynomial tag on the record. Both bind the key slot, epoch and mode.

## Storage accounting

The carry is the child process's stdout. The only other output is the one-byte join signal (plus reception statistics, for honest receivers only). The child has exited before the seed exists. So **the carry is the only broadcast-dependent state that crosses the deadline** from a receiver's storage phase. The gate measures it; nothing is self-reported.

| Participant | Carried across the deadline | Composition |
|---|---:|---|
| broadcaster | 0 B | payload dropped after sending (live mode) |
| coordinator | 32 B | broadcast digest (harness telemetry, never sent to a participant) |
| alice, bob | 6,193 B | selected blocks 6,144 + broadcast digest 32 + round id 16 + tag 1 |
| recorder (bounded) | 6,218 B ≤ 6,250 | blocks for a guessed key 6,144 + guessed key 24 + metadata 49 + join signal 1 |
| recorder (control) | 125,050 B | entire broadcast 125,000 + metadata 49 + join signal 1 |

Three mechanisms show that the accounting has teeth:

* **Control.** After disclosure, the full recorder reconstructs the record in every round. The protocol therefore depends on the storage assumption.
* **Replay probe.** After every deadline, every recorder listens for the broadcast again. The probe joins at an arbitrary point and may land mid-repetition, so it gets an unbounded reorder window. The 16-datagram limit exists to protect honest receivers' memory, not the adversary's. A pass needs an explicit "nothing fetchable" every round.
* **Leak detection.** `--scenario leak-replay` makes the broadcaster keep re-multicasting the broadcast after the deadline. The probe reports `HARNESS LEAK`, and the run exits non-zero, with or without key disclosure.

Without disclosure (`--no-disclose`), recovery is reported as `SKIP (untested)`. Nothing is sandboxed: a malicious storage child could write to disk, and Python cannot zeroize memory. The single-channel argument assumes the child is the code under test, as it is in the lab.

## Scenarios (`run --scenario`)

| Scenario | Fault | Result (multicast and TCP) |
|---|---|---|
| `clean` | none | every round delivers the record; the control recovers it after disclosure |
| `early-seed` | the seed arrives while storage is open | every gate aborts; no ciphertext, no plaintext |
| `wrong-round-seed` | an authentic seed for another round | ignored; no ciphertext, no plaintext |
| `double-seed` | the authentic seed delivered twice | Bob discards the round; Alice emits at most one ciphertext and raises an alarm |
| `malformed-seed-tag` | ten malformed seed tags (non-ASCII, wrong case or length, non-strings) ahead of the valid seed, then a clean round | each is an ordinary rejection; the same receiver processes deliver both rounds |
| `truncate` | the broadcast stops halfway | no ciphertext, no plaintext; identical feedback from every receiver |
| `bob-loss` | Bob's path loses the last datagram | Alice encrypts; Bob accepts nothing |
| `replay`, `replay-frame` | a replayed round or broadcast | refused by the ledger |
| `restart-alice` | Alice is killed after emitting, restarted, and the round is replayed | refused by the ledger |
| `overflow` | a recorder writes one byte over the cap | the gate discards the carry |
| `leak-replay` | the broadcaster keeps serving the broadcast | **caught**: the run fails, as it must |
| `slot-mismatch` | a receiver's `OPEN` names another key slot; the beacon seals the true slot, or follows the wrong one; Bob or Alice is the victim | Bob accepts nothing. The seed check catches the first case and the ciphertext check the others |

**Feedback reveals no positions.** A receiver's status depends only on which datagrams arrived intact. Every receiver reads every datagram, and an honest receiver's carry size is constant. No digest of the sample is ever sent or stored.

**Ledger.** It is append-only and fsync'd, and it stores only public digests and one-use key slots. It has a single owner: an exclusive `flock` is held for the process lifetime. Alice writes before she emits and Bob writes before he releases a plaintext, so a crash loses at most the round in flight and never reuses a pad or accepts a record twice.

**Event journals.** Alice and Bob also append every emission and acceptance to a separate fsync'd journal (`<ledger>.events`), which survives kills and restarts. The gate counts events from these journals, not from reports. It fails if any round has two emissions or two acceptances, by any incarnation of a receiver, or if the journals disagree with the harness's counts. The coordinator also counts every ciphertext Alice sends per round, not just the first. A remote coordinator cannot read the journals, so there the check reports `SKIP`.

## The soak gate (`soak`)

Each round independently gets either no fault or one or two network faults, at `--fault-rate` (default 0.5). A kill happens at `--kill-rate` (default 0.05). The faults are:

| Path | Faults |
|---|---|
| broadcast datagrams, per receiver | loss (1%), tampering (1%), duplication (5%), reordering (5%) |
| seed to Alice or Bob | drop, tamper, duplicate, replay of the previous round's authentic seed, delay past the ciphertext (Bob) |
| ciphertext to Bob | drop, tamper, duplicate, replay of the previous round's authentic ciphertext, invalid tag followed by the valid copy |
| key slot (`OPEN`) | one receiver is told a spare slot; the beacon seals either the round's slot or the wrong one |
| receivers | kill Alice after commitment or after emitting; kill Bob after commitment or after processing the ciphertext; restart with the same ledger |

The gate checks:

* zero silently corrupted records;
* zero duplicate accepted records (no round or pad accepted twice), across restarts;
* no round, broadcast or seed used for two ciphertexts;
* from the receivers' own journals, no round with two emissions or two acceptances, with the journals agreeing with the reports;
* the full-recording control reconstructs the record in every round where Alice emitted under the disclosed key. A missing commitment or recovery result counts as a failure. Disabling the control or key disclosure marks this check as skipped;
* **liveness**: every round with only benign faults (datagram duplication or reordering, seed replay or delay, ciphertext duplication or replay) delivers the record;
* all the recorder and key-schedule checks above.

It reports the abort rate with causes, seed-release timing, receiver memory and valid-message latency.

### Result: 10,000 rounds

`soak --rounds 10000 --fault-seed 2026` ran over multicast with all four participants, at commit 040b167, and took 42 minutes on one host. It includes the key-slot faults, journal-based event counting and the full-recording control check used at that commit. The current check also counts a missing control commitment as a failed recovery whenever Alice emitted under the disclosed slot. Every check passes:

| Check | Result |
|---|---|
| Silently corrupted records | **0** (6,967 accepted, all exact) |
| Duplicate accepted records | **0** (6,967 acceptances, 6,967 distinct rounds, across 470 kills and restarts) |
| Emissions and acceptances per round, from the receivers' journals | at most one each. 8,866 emissions and 6,967 acceptances journaled, equal to the 8,866 ciphertexts relayed and 6,967 acceptances reported |
| Pad inputs used for two ciphertexts | none |
| Benign-fault rounds delivered (liveness) | 6,162 / 6,162 |
| Full-recording control | reconstructed the record in 8,865 / 8,865 eligible rounds (Alice emitted under the round's key, and the control committed) |
| Bounded recorder | largest carry 6,218 B ≤ 6,250 B. The replay probe found nothing in 10,000/10,000 rounds, and no record was recovered after per-round disclosure |
| Key schedule | 10,000 independent keys, each disclosed after its own round's commitments |

| Measurement | Value |
|---|---|
| Abort rate | 30.3% (3,033 rounds), at a 50% fault rate and a 5% kill rate |
| Abort causes | ciphertext tampered or dropped 620; seed dropped or tampered 611; incomplete broadcast 516; Alice's ledger refusing an already-used one-use slot 375; Bob rejecting a seed or ciphertext for another key slot 300; duplicate seed 157; kill after commitment 235; the rest are combinations of these |
| Valid-message latency, Bob, seed arrival → accepted record | p50 6.0 ms, p95 8.8 ms, max 54 ms. This includes two fsync'd ledger writes and two journal writes. |
| Seed release after the coordinator held every storage report | p50 0.12 ms, p95 0.21 ms, max 113 ms (a single scheduling outlier) |
| Seed release after the last storage child was reaped (wall clock, same host) | p50 0.49 ms, p95 0.83 ms |
| Honest receiver protocol state | carry 6,193 B; reorder buffer peak 20,400 B |
| Receiver memory | Recorder gates stay at about 28 MB, and honest storage children peak at about 27 MB. Alice's and Bob's gates grow from about 29 to 36 MB over 10,000 rounds, which is the ledger's in-memory digest index. |

**Slot faults in the soak.** All key-slot faults use one spare slot. The first time Alice is told the spare and the beacon follows her, she encrypts under it, and Bob rejects the ciphertext's slot. Her ledger then records the spare as used. Every later Alice-side slot fault is refused by her ledger at commit ("one-use key already used"): a third layer, correct but earlier than the slot checks. Bob-side faults never consume a slot, so they exercise his seed check (146 rounds) and his ciphertext check (154) throughout. The `slot-mismatch` scenario exercises all three paths deterministically.

Earlier runs of the same soak, before the slot binding and the journals, gave the same integrity results with 7,442 deliveries. Their first memory figures were wrong: `ru_maxrss` survives `exec`, so restarted receivers inherited the coordinator's size. Memory is now read per address space from `/proc` (`VmHWM`, `VmRSS`).

## Separate hosts

`scripts/netns_lab.sh` (root and iproute2 required) puts each role on its own "host": a Linux network namespace with its own network stack and address (10.77.0.1–6), all joined by a bridge. The broadcast is multicast across the bridge (239.255.80.73:47300). Each host gets only its own credentials file; the keys are disclosed to the recorders only by the coordinator, for the test. The script runs the separately started `coordinator`, `broadcaster` and `participant` commands, the same ones used on real machines. `NamespaceLab` in the tests runs it whenever it has root.

This is one kernel, not separate machines. It exercises addressing, multicast routing across a switch, and the cross-host entry points, but not real link loss, clock skew or a routed network. The hardware trial below uses the same role commands on independently provisioned machines.

### Physical LAN trial

**Hardware result: pending.** For a rehearsal on one machine use loopback addresses and verify with `--setting rehearsal`. For a physical trial put Alice and Bob on separate machines, enable UDP multicast on their data interfaces, and use a separate private management network or encrypted tunnel for the coordinator connections. Each role needs Python 3, Git and a clean checkout of the same commit. Use a fresh working directory for each role and trial so that journals contain only this run.

On the provisioning host generate the test credentials:

```bash
python3 scripts/psic_testbed.py keygen --out creds --keys 100
```

Copy each named credential file to the role that uses it. Alice and Bob share `sampling.keys`; for this **disclosure test** copy it to the trusted coordinator too. Recorders receive neither the key file nor a credential file. Keep the journals, reports and key files on the private management side.

Start the coordinator first. In these commands set `COORD` to the coordinator's management IP and port (for example `10.10.0.1:7400`). On each other host set `DATA_IP` to its local multicast interface IPv4 address. Use one shared multicast group and port, reachable with TTL 1.

```bash
python3 scripts/psic_testbed.py coordinator --listen "$COORD" --rounds 100 \
  --group 239.255.80.73:47300 --creds creds-coordinator.json \
  --disclose-key-file sampling.keys --trial-metadata --json run.json
```

Start each of the following roles on its assigned host. Run the participant command twice, with `ROLE=alice` and `ROLE=bob` respectively.

```bash
python3 scripts/psic_testbed.py broadcaster --coordinator "$COORD" --iface "$DATA_IP" \
  --creds creds-broadcaster.json --trial-metadata

python3 scripts/psic_testbed.py participant --role "$ROLE" --coordinator "$COORD" --iface "$DATA_IP" \
  --creds "creds-$ROLE.json" --key-file sampling.keys --ledger "$ROLE.ledger" --trial-metadata

python3 scripts/psic_testbed.py participant --role recorder --name recorder-bounded \
  --coordinator "$COORD" --iface "$DATA_IP" --trial-metadata

python3 scripts/psic_testbed.py participant --role recorder --name recorder-control --strategy full \
  --coordinator "$COORD" --iface "$DATA_IP" --trial-metadata
```

After the roles exit, collect `alice.ledger.events` and `bob.ledger.events` alongside the coordinator's `run.json`. Retain a zero-length journal when its role recorded no events. If no events file was created, confirm the process completed and supply an empty file for that role. Keep failed rounds in the evidence. The coordinator's clean-scenario check can exit nonzero after a lost round and still write its report. Verify the three inputs offline:

```bash
python3 scripts/psic_lan_report.py --run run.json --alice-journal alice.ledger.events \
  --bob-journal bob.ledger.events --setting physical-lan --output trial.json
```

For a longer physical trial, pass the planned count to both the coordinator (`--rounds`) and verifier (`--expected-rounds`). Physical runs require matching commits and clean scripts directories, including non-ignored, untracked files.

The verifier checks journal events by round and seed, correct and unique acceptances, and full-control recovery for every emitted ciphertext. It reports delivery across all attempted rounds, abort reasons, and p50/p95/max seed-to-accept latency on Bob's monotonic clock. Each input has a SHA-256 fingerprint in the summary. Exit status 0 means the checks passed, 1 means a completed check failed, and 2 means the input could not be verified. Keep the original evidence for independent verification.

A clean scripts tree records Git-tracked and nonignored files. Ignored Python caches and the runtime environment remain outside this provenance check. The operator declares the physical setting. Reported hostnames, Git revisions and interface addresses support inspection; they cannot attest to physical separation or management-network privacy. The physical storage bound remains a separate deployment requirement below.

## Not covered

* **Real machines and links.** Real-hardware runs have not been done. The datagram faults are injected on each receiver's path in software.
* **A lying broadcaster.** The broadcaster is trusted as the randomness source. Within one receiver, two different authentic datagrams for the same slot are detected, and the round aborts. But Alice and Bob verify the same broadcast credential. A broadcaster that multicast *different* authentic broadcasts to them under one round id would give them different pads, and the one-round authenticity proof would no longer apply. Detecting that would require binding the broadcast digest into Alice's tag, which is side information the confidentiality bound would then have to account for.
* **Adaptive reuse adversary.** In `reuse` mode, the bounded recorder carries at most one carry forward, but it uses one fixed strategy.
* **Management traffic.** The harness sends broadcast digests and local verdicts to the coordinator. Private management connectivity is required for the observer boundary above.

## Deployment gate: who actually has bounded storage?

[`DEPLOYMENT.md`](DEPLOYMENT.md) works this out quantitatively. It has Lean-proved profiles for adversaries storing 1 TB – 1 EB, the broadcast volume and rate each one needs, and measured receiver and entropy-source costs.

The whole broadcast is 125,000 bytes, and any ordinary participant can archive it. A lab recorder capped at 6,250 bytes tests the protocol, but running this software on an open network imposes that cap on no one else. Before any security pilot:

* Choose a setting with a defensible storage limit on the adversary, and justify the limit.
* Identify every later source of a replay. Candidates include broadcaster logs, packet captures on any hop (the multicast crosses the network in the clear, and switch mirroring ports copy it), backups, and any retained generator seed that can regenerate a broadcast. Test-vector mode (`--vectors`) is a replay source by construction.
* If the setting needs a much larger broadcast, instantiate that parameter set in Lean and benchmark the receiver and entropy-source rates. A faster transmitter does not change the size of the proved instance.
