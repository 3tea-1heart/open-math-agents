import OMAReductions.R_oeis_a096369_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 800.
-/

namespace OMA.R_oeis_a096369_R1_H2_R2_H2_R1_H2_R1

open Finset OMA.S_oeis_a096369
open scoped BigOperators ComplexConjugate

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → ∀ χ : DirichletCharacter ℂ (2^(n-2*n/5)), χ ≠ 1 →
    ∀ y : ℕ, y = 2^(n-1) ∨ y = 2^n →
    ‖∑ p ∈ (Ioc 0 y).filter Nat.Prime, (Real.log p : ℂ) * χ p‖ ≤
      (n : ℝ)^2 * Real.sqrt (2^n)

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ∀ χ : DirichletCharacter ℂ (2^(n-2*n/5)), χ ≠ 1 →
    ∀ y : ℕ, y = 2^(n-1) ∨ y = 2^n →
    ‖∑ p ∈ (Ioc 0 y).filter Nat.Prime, (Real.log p : ℂ) * χ p‖ ≤
      (n : ℝ)^2 * Real.sqrt (2^n)

theorem main : H1 → H2 → OMA.R_oeis_a096369_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 800
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a096369_R1_H2_R2_H2_R1_H2_R1
