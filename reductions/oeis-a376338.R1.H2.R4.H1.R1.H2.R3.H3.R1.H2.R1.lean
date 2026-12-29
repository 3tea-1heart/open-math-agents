import OMAReductions.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1

open OMA.S_oeis_a376338 Finset

def H1 : Prop :=
  ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

def H2 : Prop :=
  ∀ p a : ℕ, 600 < p → p.Prime → p%8 = 7 → 4 < a → Even a → ¬ IsTerm (p^a)

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 600
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a376338_R1_H2_R4_H1_R1_H2_R3_H3_R1_H2_R1
