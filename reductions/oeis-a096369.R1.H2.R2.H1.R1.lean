import OMAReductions.R_oeis_a096369_R1_H2_R2

/-!
Split H1 at n = 400.
-/

namespace OMA.R_oeis_a096369_R1_H2_R2_H1_R1

open Finset OMA.S_oeis_a096369
open scoped BigOperators ComplexConjugate

def H1 : Prop :=
  ∀ n : ℕ, 100 ≤ n → n ≤ 400 → ∀ y : ℕ, 2^(n-1) ≤ y → y ≤ 2^n →
    |(∑ p ∈ (Ioc 0 y).filter Nat.Prime, Real.log p) - (y : ℝ)| ≤
      (n : ℝ)^2 * Real.sqrt (2^n) / 40

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∀ y : ℕ, 2^(n-1) ≤ y → y ≤ 2^n →
    |(∑ p ∈ (Ioc 0 y).filter Nat.Prime, Real.log p) - (y : ℝ)| ≤
      (n : ℝ)^2 * Real.sqrt (2^n) / 40

theorem main : H1 → H2 → OMA.R_oeis_a096369_R1_H2_R2.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a096369_R1_H2_R2_H1_R1
