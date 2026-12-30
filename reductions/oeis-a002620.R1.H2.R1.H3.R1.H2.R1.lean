import OMAReductions.R_oeis_a002620_R1_H2_R1_H3_R1

/-!
Refine H2 at m = 2000600.
-/

namespace OMA.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1000300 < m → m ≤ 2000600 → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 2000600 < m → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002620_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 2000600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002620_R1_H2_R1_H3_R1_H2_R1
