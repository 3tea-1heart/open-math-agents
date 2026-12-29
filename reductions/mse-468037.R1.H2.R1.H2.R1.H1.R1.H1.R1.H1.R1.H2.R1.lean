import OMAReductions.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ q m : ℕ, 300 < q → q ≤ 600 → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

def H2 : Prop :=
  ∀ q m : ℕ, 600 < q → q.Prime → q % 404 = 201 → 1009 ≤ q → q.Coprime m →
    Odd (q * m ^ 2) → Nat.Perfect (q * m ^ 2) →
    101 ∣ m → ¬ 101 ^ 2 ∣ m → 10303 ∣ m → q ∣ σ 1 (m ^ 2) → False

theorem main : H1 → H2 → OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q m hlo
  by_cases h : q ≤ 600
  · exact h1 q m hlo h
  · exact h2 q m (Nat.lt_of_not_ge h)

end OMA.R_mse_468037_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
