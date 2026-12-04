import PSIC.RecordMAC
import PSIC.ActiveComposition

/-! Active records with one verification per fresh pad. The attacker observes
its candidate's verdict and may adapt every later storage and candidate choice.
The ideal receiver accepts only the genuine digit vector and tag. -/
set_option maxRecDepth 4096

namespace PSIC.ActiveRecord
open Finset PSIC.RecordMAC
open PSIC.BoundedStorageStat (Str ind)
open PSIC.KeyExpansion (xorVec)

abbrev Digits := Fin 441 → K
abbrev Candidate := Option (Digits × K)
abbrev Sent := Option (OTP × Digits × K)

structure Event where
  seed : Seed
  sent : Sent
  candidate : Candidate
  accepted : Bool

abbrev History := List Event
abbrev Framing := History → Seed → OTP → Digits

noncomputable def authentic (sent : Sent) (candidate : Candidate) : Bool := by
  classical
  exact match sent, candidate with
    | some (_, a, t), some (b, u) => decide (a = b ∧ t = u)
    | _, _ => false

noncomputable def forged (e : Event) : Bool := e.accepted && !authentic e.sent e.candidate

/-- After the emitted ciphertext and genuine tag, choose one candidate or drop.
The stored state is available; neither the sampling key nor MAC keys are. -/
abbrev Adversary (σ : Type*) := σ → History → Seed → OTP → K → Candidate
abbrev Messages (σ : Type*) := σ → History → Seed → OTP

noncomputable def event (safe : Bool) (z : Seed) (ct : OTP) (a : Digits)
    (choose : K → Candidate) (x m : Raw) : Event := by
  classical
  exact match x, m with
  | .inl (_, point), .inl (_, mask) =>
    let t := (frame a).eval point + mask
    let candidate := choose t
    let sent : Sent := some (ct, a, t)
    { seed := z, sent := sent, candidate := candidate,
      accepted := if safe then authentic sent candidate else
        match candidate with
        | none => false
        | some (b, u) => decide ((frame b).eval point + mask = u) }
  | _, _ => { seed := z, sent := none, candidate := none, accepted := false }

noncomputable def attempt (a : Digits) (choose : K → Candidate) : Attempt K 441 where
  original := a
  replacement := fun t => (choose t).getD (a, t) |>.1
  claim := fun t => (choose t).getD (a, t) |>.2

/-- The actual and rejecting receiver coincide unless a substitution succeeds. -/
theorem event_eq_of_no_win (z : Seed) (ct : OTP) (a : Digits)
    (choose : K → Candidate) (x m : Raw)
    (h : rawWin (attempt a choose) x m = 0) :
    event false z ct a choose x m = event true z ct a choose x m := by
  classical
  cases x with
  | inr x => rfl
  | inl x =>
    rcases x with ⟨i, x⟩
    cases m with
    | inr m => rfl
    | inl m =>
      rcases m with ⟨j, m⟩
      cases hc : choose ((frame a).eval x + m) with
      | none => simp [event, authentic, hc]
      | some c =>
        rcases c with ⟨b,u⟩
        simp only [rawWin, wins, attempt, hc, Option.getD_some, add_sub_cancel_left] at h
        by_cases hab : a = b
        · subst b
          simp [event, authentic, hc]
        · have he : (frame b).eval x + m ≠ u := by
            intro he
            simp [hab, he] at h
          simp [event, authentic, hc, hab, he]

/-- Every possible ideal event rejects any altered authenticated record. -/
theorem safe_event_not_forged (z : Seed) (ct : OTP) (a : Digits)
    (choose : K → Candidate) (x m : Raw) :
    forged (event true z ct a choose x m) = false := by
  cases x <;> cases m <;> simp [forged, event, Bool.and_not_self]

noncomputable def post {σ : Type*} (digits : Framing) (attack : Adversary σ)
    (safe : Bool) (s : σ) (h : History) (z : Seed) (v : Pad) : History :=
  let w := wirePack v
  h ++ [event safe z w.1 (digits h z w.1) (attack s h z w.1) w.2.1 w.2.2]

/-- Ciphertext is formed by XOR on the OTP prefix; MAC words stay untouched. -/
noncomputable def realStep {σ : Type*} (digits : Framing) (attack : Adversary σ)
    (messages : Messages σ) (s : σ) (h : History) (z : Seed) (v : Pad) : History :=
  post digits attack false s h z (xorVec (extendMessage (messages s h z)) v)

/-- The ideal output is an independent ciphertext, and accepts exact delivery
only. It exposes the candidate and verdict. It has no message-policy argument. -/
noncomputable def idealStep {σ : Type*} (digits : Framing) (attack : Adversary σ) :=
  post digits attack true



abbrev macError : ℚ := 441 / (2^127-1)
abbrev roundError : ℚ := 1/2^129 + macError

private theorem raw_indicator (A : Attempt K 441) (x m : Raw) :
    rawWin A x m = 0 ∨ rawWin A x m = 1 := by
  cases x <;> cases m <;> simp only [rawWin, wins] <;> (try split_ifs) <;> simp

/-- The expected discrepancy of arbitrary bounded continuations is at most
441/p. Candidates, feedback and all later reactions are visible to the test. -/
theorem post_distance {σ : Type*} (digits : Framing) (attack : Adversary σ)
    (s : σ) (h : History) (z : Seed) (V : History → ℚ)
    (hV : ∀ h, 0 ≤ V h ∧ V h ≤ 1) :
    (∑ v : Pad, |V (post digits attack false s h z v) -
      V (post digits attack true s h z v)|) ≤ 2^768 * macError := by
  let A : OTP → Attempt K 441 := fun ct => attempt (digits h z ct) (attack s h z ct)
  apply le_trans _ (pad_sum wirePack A)
  apply sum_le_sum
  intro v _
  rcases raw_indicator (A (wirePack v).1) (wirePack v).2.1 (wirePack v).2.2 with h0 | h1
  · have he := event_eq_of_no_win z (wirePack v).1 _ _ _ _ h0
    simp only [post, he, sub_self, abs_zero, h0, le_refl]
  · rw [h1]
    have hb1 := hV (post digits attack false s h z v)
    have hb2 := hV (post digits attack true s h z v)
    rw [abs_le]
    constructor <;> linarith

private theorem ideal_distance {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : Str 1000000 → σ) (g₁ g₂ : σ → SamplingKey → Seed → Pad → ℚ)
    (B : ℚ) (h : ∀ s k z, ∑ v, |g₁ s k z v - g₂ s k z v| ≤ 2^768 * B) :
    |PSIC.KeyReuse.idealQ f g₁ - PSIC.KeyReuse.idealQ f g₂| ≤ B := by
  have hb := avg_bound f (fun s k z v => |g₁ s k z v - g₂ s k z v|) B h
  apply le_trans _ hb
  unfold PSIC.KeyReuse.idealQ
  have hden : (0 : ℚ) < 2 ^ 1000000 * Fintype.card SamplingKey * Fintype.card Seed * 2 ^ 768 := by
    have hk : (0 : ℚ) < Fintype.card SamplingKey := by exact_mod_cast Fintype.card_pos
    have hz : (0 : ℚ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos
    positivity
  rw [← sub_div, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro R _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z _
  exact abs_sum_le_sum_abs _ _

/-- One real round is close to a message-independent ideal receiver, including
verification feedback. Messages may depend on stored state, history and seed. -/
theorem one_step {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2^50000) (f : Str 1000000 → σ)
    (digits : Framing) (attack : Adversary σ) (messages : Messages σ)
    (h : History) (V : σ → SamplingKey → History → ℚ)
    (hV : ∀ s k h, 0 ≤ V s k h ∧ V s k h ≤ 1) :
    |PSIC.KeyReuse.probQ PSIC.StratifiedKey768.Ext f
        (fun s k z v => V s k (realStep digits attack messages s h z v)) -
      PSIC.KeyReuse.idealQ f (fun s k z v => V s k (idealStep digits attack s h z v))|
      ≤ roundError := by
  have he := PSIC.StratifiedKey768.one_round_distance hσ f
    (fun s k z v => V s k (realStep digits attack messages s h z v)) (fun s k z v => hV s k _)
  have hshift : PSIC.KeyReuse.idealQ f
      (fun s k z v => V s k (realStep digits attack messages s h z v)) =
      PSIC.KeyReuse.idealQ f (fun s k z v => V s k (post digits attack false s h z v)) := by
    exact PSIC.ActiveComposition.idealQ_xor f
      (fun s z => extendMessage (messages s h z))
      (fun s k z v => V s k (post digits attack false s h z v))
  rw [hshift] at he
  have hm := ideal_distance f
    (fun s k z v => V s k (post digits attack false s h z v))
    (fun s k z v => V s k (idealStep digits attack s h z v)) macError
    (fun s k z => post_distance digits attack s h z (V s k) (hV s k))
  exact (abs_sub_le _ _ _).trans (add_le_add he hm)

noncomputable def probability {σ : Type*} [Fintype σ] [DecidableEq σ]
    (digits : Framing) (attack : Adversary σ) (messages : Messages σ)
    (f : σ → History → Str 1000000 → σ) (D : σ → History → SamplingKey → Bool)
    (ideal : Bool) (T : ℕ) (st : σ) (h : History) : ℚ :=
  PSIC.ActiveComposition.P PSIC.StratifiedKey768.Ext f
    (realStep digits attack messages) (idealStep digits attack) D
    ((List.replicate T ()).map (·, ideal)) st h

/-- Active real/ideal simulation, including any final sampling-key disclosure. -/
theorem active_distance {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2^50000)
    (digits : Framing) (attack : Adversary σ) (messages : Messages σ)
    (f : σ → History → Str 1000000 → σ) (D : σ → History → SamplingKey → Bool)
    (T : ℕ) (st : σ) (h : History) :
    |probability digits attack messages f D false T st h -
      probability digits attack messages f D true T st h| ≤ (T : ℚ) * roundError := by
  simpa only [probability, List.length_replicate] using
    PSIC.ActiveComposition.real_sub_ideal_le PSIC.StratifiedKey768.Ext f
      (realStep digits attack messages) (idealStep digits attack) D roundError
      (fun st h V hV => one_step hσ (f st h) digits attack messages h V hV)
      (List.replicate T ()) st h

/-- The ideal game is exactly independent of the adaptively chosen messages. -/
theorem ideal_independent {σ : Type*} [Fintype σ] [DecidableEq σ]
    (digits : Framing) (attack : Adversary σ) (m₀ m₁ : Messages σ)
    (f : σ → History → Str 1000000 → σ) (D : σ → History → SamplingKey → Bool)
    (T : ℕ) (st : σ) (h : History) :
    probability digits attack m₀ f D true T st h = probability digits attack m₁ f D true T st h := by
  exact PSIC.ActiveComposition.ideal_independent PSIC.StratifiedKey768.Ext f
    (realStep digits attack m₀) (idealStep digits attack) D
    (realStep digits attack m₁) (List.replicate T ()) st h

/-- Adaptive message-pair confidentiality in the active feedback game. The
additional MAC term is explicit; the old passive 2^-128 bound is not reused. -/
theorem active_confidentiality {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2^50000)
    (digits : Framing) (attack : Adversary σ) (m₀ m₁ : Messages σ)
    (f : σ → History → Str 1000000 → σ) (D : σ → History → SamplingKey → Bool)
    (T : ℕ) (st : σ) :
    |probability digits attack m₀ f D false T st [] -
      probability digits attack m₁ f D false T st []| ≤ 2 * (T : ℚ) * roundError := by
  have h₀ := active_distance hσ digits attack m₀ f D T st []
  have h₁ := active_distance hσ digits attack m₁ f D T st []
  have hi := ideal_independent digits attack m₀ m₁ f D T st []
  rw [hi] at h₀
  have hb := abs_sub_le (probability digits attack m₀ f D false T st [])
    (probability digits attack m₁ f D true T st [])
    (probability digits attack m₁ f D false T st [])
  rw [abs_sub_comm (probability digits attack m₁ f D true T st [])] at hb
  linarith



/-- Ideal feedback cannot introduce a forged acceptance into a clean history. -/
theorem ideal_preserves_clean {σ : Type*} (digits : Framing) (attack : Adversary σ)
    (s : σ) (h : History) (z : Seed) (v : Pad) (hh : h.any forged = false) :
    (idealStep digits attack s h z v).any forged = false := by
  simp [idealStep, post, List.any_append, hh, safe_event_not_forged]

/-- No forged acceptance occurs in any number of ideal rounds. -/
theorem ideal_no_forgery {σ : Type*} [Fintype σ] [DecidableEq σ]
    (digits : Framing) (attack : Adversary σ) (messages : Messages σ)
    (f : σ → History → Str 1000000 → σ) (T : ℕ) (st : σ) :
    probability digits attack messages f (fun _ h _ => h.any forged) true T st [] = 0 := by
  exact PSIC.ActiveComposition.ideal_zero PSIC.StratifiedKey768.Ext f
    (realStep digits attack messages) (idealStep digits attack) (fun _ h _ => h.any forged)
    (fun h => h.any forged = false)
    (fun s h z v hh => ideal_preserves_clean digits attack s h z v hh)
    (fun _ _ _ hh => hh) (List.replicate T ()) st [] rfl

/-- Lifetime integrity with a reused sampling key, adaptive storage and
verification feedback: T(2^-129 + 441/p), one candidate per fresh record. -/
theorem lifetime_integrity {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2^50000)
    (digits : Framing) (attack : Adversary σ) (messages : Messages σ)
    (f : σ → History → Str 1000000 → σ) (T : ℕ) (st : σ) :
    probability digits attack messages f (fun _ h _ => h.any forged) false T st []
      ≤ (T : ℚ) * roundError := by
  have hd := active_distance hσ digits attack messages f (fun _ h _ => h.any forged) T st []
  rw [ideal_no_forgery, sub_zero] at hd
  exact (le_abs_self _).trans hd

theorem roundError_lt : roundError < (1 : ℚ) / 2^118 := by norm_num [roundError, macError]

end PSIC.ActiveRecord
