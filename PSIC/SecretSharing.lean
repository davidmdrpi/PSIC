import PSIC.OneTimePad

/-!
# 2-of-2 XOR secret sharing

Secret `s`, random `r`. Shares: `share₁ = r`, `share₂ = s ⊕ r`.
Each share on its own is a uniformly random string whatever the secret
(it is a bijective image of `r`), so a party holding one share learns
nothing, even with unbounded computation. Both shares together recover `s`.
-/

namespace PSIC.SecretSharing
open PSIC.OneTimePad

def share₁ {n : Nat} (_s r : Bits n) : Bits n := r
def share₂ {n : Nat} (s r : Bits n) : Bits n := xor s r
def recover {n : Nat} (a b : Bits n) : Bits n := xor b a

theorem recover_correct {n : Nat} (s r : Bits n) :
    recover (share₁ s r) (share₂ s r) = s :=
  xor_cancel s r

/-- The second share alone: for every secret and every observed value,
exactly one choice of randomness produces it. Hence it is uniform and
independent of the secret. -/
theorem share₂_hiding {n : Nat} (s v : Bits n) :
    ∃ r, share₂ s r = v ∧ ∀ r', share₂ s r' = v → r' = r :=
  perfect_secrecy s v

/-- The first share alone does not depend on the secret at all. -/
theorem share₁_hiding {n : Nat} (s s' r : Bits n) : share₁ s r = share₁ s' r := rfl

end PSIC.SecretSharing
