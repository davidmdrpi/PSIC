import PSIC.StratifiedKey768
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.LucasLehmer

/-! One-use substitution after one observed tag and one verification.
The polynomial coefficients are the little-endian base-2^120 wire digits;
the tag mask occupies the constant coefficient. -/
namespace PSIC.RecordMAC
open Polynomial Finset
open scoped BigOperators

instance : Fact (Nat.Prime (2^127-1)) :=
  ⟨lucas_lehmer_sufficiency 127 (by norm_num) (by norm_num)⟩

abbrev K := ZMod (2^127-1)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

/-- Digit zero multiplies X, allowing every nonzero digit difference to survive
changing the claimed tag by a constant. -/
noncomputable def frame (a : Fin d → F) : F[X] :=
  ∑ i, monomial (i.val + 1) (a i)

private theorem frame_coeff (a : Fin d → F) (i : Fin d) :
    (frame a).coeff (i.val+1) = a i := by
  classical
  rw [frame, finset_sum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_monomial, if_neg]
    intro h
    exact hj (Fin.ext (by omega))
  · simp

private theorem frame_degree (a : Fin d → F) : (frame a).natDegree ≤ d := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [frame, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial, if_neg]
  have := i.isLt
  omega

/-- For a fixed observed tag, the mask compatible with x is t - eval(x).
Thus a changed record can pass for at most d choices of the evaluation point. -/
theorem substitution_count (a b : Fin d → F) (hne : a ≠ b) (t u : F) :
    (univ.filter (fun x : F => (frame b).eval x + (t - (frame a).eval x) = u)).card ≤ d := by
  classical
  let p := frame b - frame a - C (u-t)
  have hn : p ≠ 0 := by
    intro h
    apply hne
    funext i
    have hc := congrArg (fun q : F[X] => q.coeff (i.val + 1)) h
    simp [p, coeff_sub, coeff_C, frame_coeff] at hc
    exact (sub_eq_zero.mp hc).symm
  have hd : p.natDegree ≤ d := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_sub_le _ _).trans (max_le (frame_degree _) (frame_degree _)))
      (by simp)
  apply le_trans _ hd
  apply le_trans _ (card_roots' p)
  apply le_trans _ (Multiset.toFinset_card_le p.roots)
  apply Finset.card_le_card
  intro x hx
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hn).mpr
  have h := (Finset.mem_filter.mp hx).2
  simp only [IsRoot, p, eval_sub, eval_C]
  calc _ = ((frame b).eval x + (t - (frame a).eval x)) - u := by ring
       _ = 0 := sub_eq_zero.mpr h

/-- A deterministic attacker may choose both the replacement digits and tag after
seeing the legitimate tag. Its public view and encryption pad can be fixed first. -/
structure Attempt (F : Type*) (d : ℕ) where
  original : Fin d → F
  replacement : F → Fin d → F
  claim : F → F

noncomputable def wins (A : Attempt F d) (t x : F) : ℚ := by
  classical
  exact if A.original ≠ A.replacement t ∧
    (frame (A.replacement t)).eval x + (t - (frame A.original).eval x) = A.claim t
    then 1 else 0

private theorem sum_wins (A : Attempt F d) (t : F) :
    ∑ x : F, wins A t x ≤ d := by
  classical
  by_cases h : A.original = A.replacement t
  · simp [wins, h]
  · have hc := substitution_count A.original (A.replacement t) h t (A.claim t)
    simp only [wins, ne_eq, h, not_false_eq_true, true_and, Finset.sum_boole]
    exact_mod_cast hc

/-- Count success over the actual independent (point, mask) coordinates. -/
theorem field_sum (A : Attempt F d) :
    (∑ x : F, ∑ m : F, wins A ((frame A.original).eval x + m) x)
      ≤ (Fintype.card F : ℚ) * d := by
  classical
  calc _ = ∑ x : F, ∑ t : F, wins A t x := by
            apply Finset.sum_congr rfl
            intro x _
            exact Equiv.sum_comp (Equiv.addLeft ((frame A.original).eval x)) (fun t => wins A t x)
       _ = ∑ t : F, ∑ x : F, wins A t x := Finset.sum_comm
       _ ≤ ∑ _t : F, (d : ℚ) := Finset.sum_le_sum (fun t _ => sum_wins A t)
       _ = _ := by simp

/-- Two exceptional 128-bit words abort. Each valid residue has two representatives. -/
abbrev Raw := (Fin 2 × K) ⊕ Fin 2
abbrev OTP := Fin 512 → Bool
abbrev Pad := Fin 768 → Bool
abbrev Seed := PSIC.BoundedStorageStat.Str (48 * 1024 + 768 - 1)
abbrev SamplingKey := Fin 48 → Fin 16

private def splitBits (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private def bitDigit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i = 1
  left_inv := by decide
  right_inv := by decide

private def flipByte (i : Fin 128) : Fin 128 :=
  ⟨(15 - i.val / 8) * 8 + i.val % 8, by omega⟩

private theorem flipByte_twice (i : Fin 128) : flipByte (flipByte i) = i := by
  apply Fin.ext
  simp only [flipByte]
  have := i.isLt
  omega

private def byteOrder : Fin 128 ≃ Fin 128 where
  toFun := flipByte
  invFun := flipByte
  left_inv := flipByte_twice
  right_inv := flipByte_twice

/-- Decode the big-endian word from the extractor's little-endian bit order. -/
noncomputable def wireWord : (Fin 128 → Bool) ≃ Raw :=
  (byteOrder.arrowCongr bitDigit).trans <| finFunctionFinEquiv.trans <|
  (finCongr (show 2^128 = 2 * (2^127-1) + 2 by norm_num)).trans <|
  finSumFinEquiv.symm.trans <| Equiv.sumCongr
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv _).toEquiv))
    (Equiv.refl _)

noncomputable def wirePack : Pad ≃ OTP × Raw × Raw :=
  (splitBits 512 256).trans (Equiv.prodCongr (Equiv.refl _)
    ((splitBits 128 128).trans (Equiv.prodCongr wireWord wireWord)))

noncomputable def rawWin (A : Attempt K 441) : Raw → Raw → ℚ
  | .inl (_,x), .inl (_,m) => wins A ((frame A.original).eval x + m) x
  | _, _ => 0

private theorem raw_sum (A : Attempt K 441) :
    (∑ x : Raw, ∑ m : Raw, rawWin A x m) ≤ 4 * ((2^127-1 : ℕ) : ℚ) * 441 := by
  classical
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, rawWin, Finset.sum_const_zero,
    add_zero, Fin.sum_univ_two, Finset.sum_add_distrib]
  have h := field_sum A
  rw [ZMod.card] at h
  norm_num at h ⊢
  linarith only [h]

private theorem raw_bounded (a : Attempt K 441) (x m : Raw) :
    0 ≤ rawWin a x m ∧ rawWin a x m ≤ 1 := by
  cases x <;> cases m <;> simp only [rawWin, wins] <;> (try split_ifs) <;> norm_num

private theorem pad_sum (pack : Pad ≃ OTP × Raw × Raw) (A : OTP → Attempt K 441) :
    (∑ v : Pad, rawWin (A (pack v).1) (pack v).2.1 (pack v).2.2) ≤
        2^768 * (441 / (2^127-1) : ℚ) := by
  rw [pack.sum_comp (fun w => rawWin (A w.1) w.2.1 w.2.2)]
  simp only [Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (fun e _ => raw_sum (A e))).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem avg_bound {N L : ℕ} {S I J : Type*}
    [Fintype S] [DecidableEq S] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (f : PSIC.BoundedStorageStat.Str N → S) (g : S → I → J → (Fin L → Bool) → ℚ)
    (B : ℚ) (h : ∀ s i j, ∑ v, g s i j v ≤ 2^L * B) : PSIC.KeyReuse.idealQ f g ≤ B := by
  unfold PSIC.KeyReuse.idealQ
  apply (div_le_iff₀ (by positivity)).mpr
  apply (Finset.sum_le_sum (fun R _ => Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => h (f R) i j)))).trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PSIC.BoundedStorageStat.Str,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- Concrete wire order, fresh 768-bit record pad, one adaptive substitution. -/
theorem accepted_substitution {σ : Type*} [Fintype σ] [DecidableEq σ]
    (hσ : Fintype.card σ ≤ 2^50000)
    (f : PSIC.BoundedStorageStat.Str 1000000 → σ)
    (attack : σ → SamplingKey → Seed → OTP → Attempt K 441) :
    PSIC.KeyReuse.probQ PSIC.StratifiedKey768.Ext f (fun s k z v =>
      let w := wirePack v
      rawWin (attack s k z w.1) w.2.1 w.2.2)
      ≤ 441 / (2^127-1) + 1/2^129 := by
  apply PSIC.StratifiedKey768.accepted_le hσ
  · intro s k z v
    exact raw_bounded _ _ _
  · apply avg_bound
    intro s k z
    exact pad_sum wirePack (attack s k z)


/-! ## Passive confidentiality of the tagged record

Masking a zero-extended message with the 768-bit pad encrypts its first
512 bits and leaves the two field words intact. The public record is a
deterministic postprocessing of that larger ciphertext and the public seed.
Both the next storage operation and the final distinguisher get the tagged
record history, including the absence of a record when a field word aborts.
-/

def extendMessage (m : OTP) : Pad :=
  fun i => if h : i.val < 512 then m ⟨i.val, h⟩ else false

/-- XOR with a zero-extended record encrypts exactly the OTP prefix.
The evaluation point and mask seen by the tag code are unchanged. -/
theorem wirePack_xor (m : OTP) (v : Pad) :
    wirePack (PSIC.KeyExpansion.xorVec (extendMessage m) v) =
      (PSIC.KeyExpansion.xorVec m (wirePack v).1, (wirePack v).2) := by
  have h : splitBits 512 256 (PSIC.KeyExpansion.xorVec (extendMessage m) v) =
      (PSIC.KeyExpansion.xorVec m ((splitBits 512 256 v).1), (splitBits 512 256 v).2) := by
    apply Prod.ext
    · funext i
      change xor (extendMessage m _) _ = xor (m i) _
      simp [extendMessage, finSumFinEquiv, i.isLt] <;> rfl
    · funext i
      change xor (extendMessage m _) _ = _
      simp [extendMessage, finSumFinEquiv] <;> rfl
  exact congrArg (Equiv.prodCongr (Equiv.refl OTP)
    ((splitBits 128 128).trans (Equiv.prodCongr wireWord wireWord))) h

abbrev PublicRecord := Seed × Option (OTP × K)

/-- Framing may depend on the public round number, seed and ciphertext. -/
abbrev Framing := ℕ → Seed → OTP → Fin 441 → K

noncomputable def publicRecord (digits : Framing) (i : ℕ) (z : Seed) (v : Pad) : PublicRecord :=
  let (ct, x, m) := wirePack v
  (z, match x, m with
    | .inl (_, point), .inl (_, mask) => some (ct, (frame (digits i z ct)).eval point + mask)
    | _, _ => none)

noncomputable def recordHistory (digits : Framing) (tr : List (Seed × Pad)) : List PublicRecord :=
  tr.enum.map fun (i, v) => publicRecord digits i v.1 v.2

noncomputable def recordProb {σ : Type*} [Fintype σ] [DecidableEq σ]
    (digits : Framing) (f : σ → List PublicRecord → PSIC.BoundedStorageStat.Str 1000000 → σ)
    (D : σ → List PublicRecord → SamplingKey → Bool) (ms : List OTP) (st : σ) : ℚ :=
  PSIC.KeyReuse.P PSIC.StratifiedKey768.Ext (fun s tr => f s (recordHistory digits tr))
    (fun s tr => D s (recordHistory digits tr)) ((ms.map extendMessage).map (·, false)) st

/-- Message-pair confidentiality against adaptive storage with final key disclosure. -/
theorem record_reuse {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2^50000)
    (digits : Framing) (f : σ → List PublicRecord → PSIC.BoundedStorageStat.Str 1000000 → σ)
    (D : σ → List PublicRecord → SamplingKey → Bool) (ms ms' : List OTP)
    (hlen : ms.length = ms'.length) (st : σ) :
    |recordProb digits f D ms st - recordProb digits f D ms' st| ≤ (ms.length : ℚ) / 2^128 := by
  simpa only [recordProb, List.length_map] using
    PSIC.KeyReuse.reuse_at_five_percent PSIC.StratifiedKey768.Ext
      PSIC.StratifiedKey768.stratified_extractsQ hσ (fun s tr => f s (recordHistory digits tr))
      (fun s tr => D s (recordHistory digits tr)) (ms.map extendMessage) (ms'.map extendMessage)
      (by simpa only [List.length_map] using hlen) st

theorem record_bsm {σ : Type*} [Fintype σ] [DecidableEq σ] (hσ : Fintype.card σ ≤ 2^50000)
    (digits : Framing) (f : σ → List PublicRecord → PSIC.BoundedStorageStat.Str 1000000 → σ)
    (D : σ → List PublicRecord → SamplingKey → Bool) (m m' : OTP) (st : σ) :
    |recordProb digits f D [m] st - recordProb digits f D [m'] st| ≤ 1 / 2^128 := by
  simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one] using
    record_reuse hσ digits f D [m] [m'] rfl st

end PSIC.RecordMAC
