import OMAReductions.R_oeis_a321616_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a321616_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p a : ℕ, 300 < p → p ≤ 600 → p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →
    ¬ ((a ^ p - 1) / (a - 1)).Prime

def H2 : Prop :=
  ∀ p a : ℕ, 600 < p → p.Prime → 6 ≤ a → Even a → ¬ IsSquare a → p = a ^ 2 + 1 →
    ¬ ((a ^ p - 1) / (a - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a321616_R1_H1_R1.H2 := by
  intro h1 h2 p a hlo
  by_cases h : p ≤ 600
  · exact h1 p a hlo h
  · exact h2 p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a321616_R1_H1_R1_H2_R1
