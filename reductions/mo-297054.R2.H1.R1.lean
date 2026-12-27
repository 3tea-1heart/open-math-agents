import OMAReductions.R_mo_297054_R2

/-!
Split H1 by ‖f 0‖ ≤ 1 vs 1 < ‖f 0‖.
-/

namespace OMA.R_mo_297054_R2_H1_R1

open Metric Complex
open scoped BigOperators

def H1 : Prop :=
  ∀ (f : ℂ → ℂ), ‖f 0‖ ≤ 1 → DifferentiableOn ℂ f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ‖iteratedDeriv n f 0 / n.factorial‖ ≤ 2 / Real.exp 1

def H2 : Prop :=
  ∀ (f : ℂ → ℂ), 1 < ‖f 0‖ → DifferentiableOn ℂ f (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, f z ≠ 0 ∧ ‖f z‖ ≤ 1) →
      ∀ n : ℕ, 1 ≤ n → n ≤ 7 → ‖iteratedDeriv n f 0 / n.factorial‖ ≤ 2 / Real.exp 1

theorem main : H1 → H2 → OMA.R_mo_297054_R2.H1 := by
  intro h1 h2 f
  by_cases h : ‖f 0‖ ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_mo_297054_R2_H1_R1
