import OMAReductions.R_oeis_a237121_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a237121_R1_H1_R1_H2_R1

open OMA.S_oeis_a237121

def H1 : Prop :=
  ∀ p r : ℕ, 300 < p → p ≤ 600 → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

def H2 : Prop :=
  ∀ p r : ℕ, 600 < p → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a237121_R1_H1_R1.H2 := by
  intro h1 h2 p r hlo
  by_cases h : p ≤ 600
  · exact h1 p r hlo h
  · exact h2 p r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237121_R1_H1_R1_H2_R1
