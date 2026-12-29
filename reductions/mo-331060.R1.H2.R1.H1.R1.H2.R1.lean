import OMAReductions.R_mo_331060_R1_H2_R1_H1_R1

/-!
Refine H2 at a = 600.
-/

namespace OMA.R_mo_331060_R1_H2_R1_H1_R1_H2_R1

open OMA.S_mo_331060

def H1 : Prop :=
  ∀ a b c d r : ℕ, 300 < a → a ≤ 600 → 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → c = a+b+2*r → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

def H2 : Prop :=
  ∀ a b c d r : ℕ, 600 < a → 0 < a → a < b → b < c → c < d →
    a*b = r^2+1 → c = a+b+2*r → 4*b*c < d →
    IsSquare (a*c-1) → IsSquare (b*c-1) →
    IsSquare (a*d-1) → IsSquare (b*d-1) → IsSquare (c*d-1) → False

theorem main : H1 → H2 → OMA.R_mo_331060_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a b c d r hlo
  by_cases h : a ≤ 600
  · exact h1 a b c d r hlo h
  · exact h2 a b c d r (Nat.lt_of_not_ge h)

end OMA.R_mo_331060_R1_H2_R1_H1_R1_H2_R1
