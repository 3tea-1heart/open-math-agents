import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H2_R1

/-!
Refine H2 at e = 600.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ e b : ℕ, 300 < e → e ≤ 600 → Even e → ¬ 3 ∣ e → ¬ 5 ∣ (e + 3) →
    Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 11 ∣ b →
    sigma 1 (sigma 1 (11 ^ (e + 2)) * b) ≠ 162 * 11 ^ e * b

def H2 : Prop :=
  ∀ e b : ℕ, 600 < e → Even e → ¬ 3 ∣ e → ¬ 5 ∣ (e + 3) →
    Odd b → ¬ 3 ∣ b → ¬ 5 ∣ b → ¬ 11 ∣ b →
    sigma 1 (sigma 1 (11 ^ (e + 2)) * b) ≠ 162 * 11 ^ e * b

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 e b hlo
  by_cases h : e ≤ 600
  · exact h1 e b hlo h
  · exact h2 e b (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H2_R1_H2_R1_H2_R1
