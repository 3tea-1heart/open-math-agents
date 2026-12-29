import OMAReductions.R_oeis_a249061_R1_H2_R2

/-!
Split H2 at n = 1299.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H2_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 999 < n → n ≤ 1299 → ∃ r ∈ Icc 1 8, (n + r * (r+1) / 2) % 4 = 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
      (∑ j ∈ range (t^10), ∑ d ∈ (32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).divisors
        with t < d, (μ d : ℝ) * Real.log d) ≤ ε * (t : ℝ)^10

def H2 : Prop :=
  ∀ n : ℕ, 1299 < n → ∃ r ∈ Icc 1 8, (n + r * (r+1) / 2) % 4 = 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop,
      (∑ j ∈ range (t^10), ∑ d ∈ (32*j^2 + (8*r+4)*j + (n + r*(r+1)/2)).divisors
        with t < d, (μ d : ℝ) * Real.log d) ≤ ε * (t : ℝ)^10

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1299
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249061_R1_H2_R2_H2_R1
