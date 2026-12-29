import OMAReductions.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1_H2_R1
