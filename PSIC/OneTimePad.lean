/-!
# One-time pad: perfect secrecy

Messages, keys and ciphertexts are bit strings of length `n`, written as
`Fin n → Bool`. Encryption is bitwise XOR.

Perfect secrecy (Shannon) is equivalent, for a uniformly random key, to:
for every message `m` and every ciphertext `c` there is **exactly one** key
taking `m` to `c`. Then every ciphertext is equally likely whatever the
message, so the ciphertext carries zero information about the message. No
amount of intelligence or computation can extract information that is not
there.
-/

namespace PSIC.OneTimePad

/-- Bit strings of length `n`. -/
abbrev Bits (n : Nat) := Fin n → Bool

/-- Bitwise XOR. -/
def xor {n : Nat} (a b : Bits n) : Bits n := fun i => Bool.xor (a i) (b i)

theorem bxor_cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem bxor_comm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

theorem bxor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem xor_cancel {n : Nat} (a b : Bits n) : xor (xor a b) b = a := by
  funext i; exact bxor_cancel (a i) (b i)

theorem xor_cancel_left {n : Nat} (a b : Bits n) : xor a (xor a b) = b := by
  funext i; exact bxor_cancel_left (a i) (b i)

/-- One-time-pad encryption. -/
def enc {n : Nat} (key msg : Bits n) : Bits n := xor msg key

/-- One-time-pad decryption. -/
def dec {n : Nat} (key ct : Bits n) : Bits n := xor ct key

/-- Correctness. -/
theorem dec_enc {n : Nat} (key msg : Bits n) : dec key (enc key msg) = msg :=
  xor_cancel msg key

/-- **Perfect secrecy.** For every message and every ciphertext there is
exactly one key that encrypts the message to that ciphertext. -/
theorem perfect_secrecy {n : Nat} (msg ct : Bits n) :
    ∃ key, enc key msg = ct ∧ ∀ key', enc key' msg = ct → key' = key := by
  refine ⟨xor msg ct, xor_cancel_left msg ct, ?_⟩
  intro key' h
  -- from `msg ⊕ key' = ct` get `key' = msg ⊕ ct`
  have : xor msg (enc key' msg) = key' := xor_cancel_left msg key'
  rw [h] at this
  exact this.symm

/-- Consequence: the encryption map `key ↦ enc key msg` is a bijection for
every message, so a uniform key gives a uniform ciphertext regardless of
the message. -/
theorem enc_injective_in_key {n : Nat} (msg : Bits n) {k₁ k₂ : Bits n}
    (h : enc k₁ msg = enc k₂ msg) : k₁ = k₂ := by
  have h₁ : xor msg (enc k₁ msg) = k₁ := xor_cancel_left msg k₁
  have h₂ : xor msg (enc k₂ msg) = k₂ := xor_cancel_left msg k₂
  rw [← h₁, ← h₂, h]

end PSIC.OneTimePad
