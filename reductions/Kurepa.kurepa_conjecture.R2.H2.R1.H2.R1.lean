import OMAReductions.R_Kurepa_kurepa_conjecture_R2_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H2_R1

open BigOperators Finset Kurepa

def H1 : Prop :=
  ∀ p q : ℕ, 300 < p → p ≤ 600 → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

def H2 : Prop :=
  ∀ p q : ℕ, 600 < p → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 p q hlo
  by_cases h : p ≤ 600
  · exact h1 p q hlo h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1_H2_R1
