import OMAReductions.R_oeis_a247225_R1_H2_R2_H3_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a247225_R1_H2_R2_H3_R1_H2_R1

open OMA.S_oeis_a247225

def H1 : Prop :=
  ∀ r p : ℕ, 300 < r → r ≤ 600 → 19 ≤ r → p.Prime → 2*p ≤ 2*r + r/8 + 18 → p ∈ terms (3*r)

def H2 : Prop :=
  ∀ r p : ℕ, 600 < r → 19 ≤ r → p.Prime → 2*p ≤ 2*r + r/8 + 18 → p ∈ terms (3*r)

theorem main : H1 → H2 → OMA.R_oeis_a247225_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 r p hlo
  by_cases h : r ≤ 600
  · exact h1 r p hlo h
  · exact h2 r p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247225_R1_H2_R2_H3_R1_H2_R1
