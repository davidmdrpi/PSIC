# Active record-channel composition with verification feedback

The passive record theorem in `RecordMAC` fixes message sequences and does not
include receiver feedback. `ActiveRecord` supplies a separate sequential active
game and proves bounds for adaptive messages and verification decisions.

Let

\[
p=2^{127}-1,\qquad
\delta_{\rm ext}=2^{-129},\qquad
\delta_{\rm mac}=441/p,\qquad
\delta=\delta_{\rm ext}+\delta_{\rm mac}<2^{-118}.
\]

With the lab's uniform million-bit broadcast, 192-bit sampling key, fresh late
public seed, 768-bit extracted pad and at most 50,000 bits of classical stored
state, the following statements are machine-checked:

| Theorem | Result |
|---|---|
| `ActiveRecord.one_step` | One real record and the ideal receiver differ by at most δ for any [0,1]-valued continuation. |
| `ActiveRecord.active_distance` | Any final Boolean test distinguishes T real rounds from T ideal rounds with advantage at most Tδ. |
| `ActiveRecord.ideal_independent` | The ideal experiment is exactly independent of the adaptive message policy. |
| `ActiveRecord.active_confidentiality` | Two adaptive 512-bit message policies have distinguishing advantage at most 2Tδ. |
| `ActiveRecord.ideal_no_forgery` | The ideal receiver never accepts an altered authenticated digit/tag pair. |
| `ActiveRecord.lifetime_integrity` | The probability of any forged acceptance in T real rounds is at most Tδ. |

The lifetime integrity bound is below T·2^-118. At T = 2^20 it is below 2^-98;
the active confidentiality bound is below 2^-97. These are conservative bounds,
not attacks achieving those probabilities. The existing passive T·2^-128
confidentiality theorem remains available for its narrower game.

## Game and observer

One uniform sampling key is chosen initially and reused. The initial memory
and initial history are independent of that key. In each round:

1. Draw a fresh independent uniform broadcast R. The adversary commits
   `s = f(previous_state, history, R)` in a type with at most 2^50000 states.
2. Draw the independent public seed z after commitment. A message policy
   `messages(s, history, z)` chooses a 512-bit message. This includes a pair of
   adaptive challenge policies, one selected by the hidden challenge bit.
3. Extract the fresh 768-bit pad. Its first 512 bits encrypt the message and its
   last two words supply the polynomial point and mask, with the same rejection
   rule as `RecordMAC.wirePack`.
4. Publish the seed and optional genuine ciphertext, authenticated digit vector
   and tag. The digit vector is deterministic public framing of history, seed
   and ciphertext; exposing it adds no secret beyond those inputs.
5. The attacker, given its committed state, history, seed, current ciphertext
   and genuine tag, chooses one digit/tag candidate or drops the record. Bob
   verifies that one candidate. The public event includes the candidate and
   accept/reject feedback. Invalid field words suppress emission and acceptance.
6. Append that event to history. The next storage strategy and message/candidate
   policies can depend on the entire history, including feedback.

The final distinguisher receives the final stored state, full history and the
sampling key. Candidate policies do not receive that key during the rounds.
There is no mid-session key-compromise guarantee. In particular, final key
exposure in this statement is to the final observer, not an additional active
oracle after disclosure.

The policy types are deterministic functions. They can be chosen arbitrarily;
independent adversarial coins may be fixed before applying the bound. The Lean
module does not introduce a separate probability monad for randomized policies.

A candidate chosen before the genuine tag can be represented by ignoring that
argument; giving the attacker the genuine tag first is conservative for that
case. Drop and replay are representable candidate policies. An old record is
accepted only if it verifies in the current round, and the theorem counts an
accepted changed digit/tag pair as a forgery.

## Ideal channel and proof

The ideal channel draws an independent uniform 768-bit pad, regards its prefix
as the public ciphertext, and generates the same polynomial tag and rare field
rejections. It accepts only an exact copy of the genuine digit/tag pair and
reports rejection for alterations. It has no message-policy argument.

`event_eq_of_no_win` shows that the actual and ideal events are identical unless
a polynomial substitution succeeds. With one candidate, no other observation
in that round differs. `post_distance` bounds the discrepancy of any bounded
continuation by 441/p, using the existing polynomial root count and the concrete
pad-to-field bijection. It includes changes to future decisions caused by the
current verdict, rather than assuming those decisions stay fixed.

`StratifiedKey768.one_round_distance` replaces the extracted pad by a uniform one
at cost 2^-129. Uniform XOR invariance then removes the adaptive message, which
was fixed after conditioning on stored state, history and seed. This gives
`one_step`: a real record is δ-close to the common ideal receiver.

`ActiveComposition` generalizes the chronological hybrid argument from
`KeyReuse` to arbitrary history updates, including verification feedback. In a
hybrid, the first j rounds use the ideal receiver. Their history is independent
of the sampling key, so the next storage function is eligible for the one-round
extractor theorem. The remaining real rounds are a bounded continuation whose
simulation may know the key. Each replacement costs δ; telescoping gives Tδ.

The proof never conditions on a real acceptance or rejection and then asserts
that the reused sampling key is still uniform. That would be unjustified.
It instead replaces rounds in chronological order and includes feedback in the
hybrid histories.

Exact ideal independence gives adaptive confidentiality by the triangle
inequality. The ideal invariant of no forged acceptance gives lifetime
integrity by choosing the final test to detect any such event.

## Scope and implementation boundary

- **Authenticated inputs are assumed.** Alice and Bob use the same genuine
  uniform broadcast and independent late seed. The HMACs for broadcast and
  beacon remain in the implementation. This proof does not remove their
  computational assumption or cover malicious source/seed generation.
- **One candidate per fresh pad.** A verification failure also consumes the
  attempt. The bound uses T as the worst-case number of attempted records;
  it does not claim a separate tighter Q<T budget. Reopening a rejected pad
  for multiple guesses is outside this game.
- **Sequential rounds.** Concurrent sessions, interleaved in-flight pads,
  unbounded receiver queries and arbitrary packet scheduling are not modeled.
- **Durable enforcement is an implementation obligation.** The testbed writes
  Bob's ledger before verification and tests `restart-bob-reject`. The formal
  game has exactly one verification per round; this PR does not prove filesystem
  crash consistency, anti-rollback or a refinement of the process state machine.
- **Digit-level authentication.** `Framing` maps to 441 field coefficients. The
  theorem quantifies over any such framing; integrity means that a changed
  coefficient vector/tag is accepted. Applying it to changed serialized records
  or changed plaintext requires the framing's injectivity. Python's bounded
  serializer implements that connection, but its parser and serializer are not
  formally verified here. Confidentiality does not need framing injectivity.
- **Only protocol observations.** History contains seeds, ciphertexts, public
  digits, tags, candidates and verdicts. It does not reveal plaintext deliveries
  to the adversary or unmodeled secret-dependent timing, memory or diagnostics.
- **Fresh physical entropy remains an assumption.** OS-generated test bytes and
  passing fault tests do not establish the uniform-source or storage-budget
  premises for a real adversary. Quantum memory is outside this theorem.

The abstraction allows the attacker to use its committed state in choosing the
candidate, and allows all later storage to react to the result. It does not
assume independent attacks across rounds or a fresh sampling key per round.
The polynomial point and mask, however, are freshly extracted for every round.

## Validation

`lake build` imports both new modules through `PSIC.lean`.
`scripts/AxiomCheck.lean` checks every PSIC declaration and fails on any axiom
beyond propext, Classical.choice and Quot.sound, including sorryAx. Its required
coverage list now includes the active-channel composition and security results.
Both checks run in CI; the gate also tests its own rejection of disallowed axioms.

`scripts/test_active_record_model.py` exhaustively enumerates a small field:

- Three fresh rounds, with messages and forgeries adapting to tags and feedback,
  have real/ideal distance and lifetime forgery probability exactly
  1−(1−1/5)^3 = 61/125, below the union bound 3/5.
- Genuine delivery, drop and wrong-tag rejection have the expected semantics.
- Reopening one pad for all five candidate tags succeeds with probability one,
  versus 1/5 for one attempt. This is a negative control for the one-attempt gate.
- Reusing one polynomial point/mask for two distinct genuine records exposes
  both values and enables certain forgery. This is a negative control for fresh
  MAC material; it is not an attack on sampling-key reuse over fresh broadcasts.

These finite checks exercise the game assumptions. They do not estimate the
production security parameter, which comes from the Lean proof.
