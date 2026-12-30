import OMAReductions.R_Bloch_landauConstant_exact_value_R3

/-!
Split H3 by ‖g 0‖ ≤ 1 vs 1 < ‖g 0‖.
-/

namespace OMA.R_Bloch_landauConstant_exact_value_R3_H3_R1

open Metric Set

def H1 : Prop :=
  ∀ (g : ℂ → ℂ), ‖g 0‖ ≤ 1 → DifferentiableOn ℂ g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 →
    (∀ z ∈ ball 0 1, deriv g z ≠ 0) →
    ∃ c, ball c (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)) ⊆
      g '' ball 0 1

def H2 : Prop :=
  ∀ (g : ℂ → ℂ), 1 < ‖g 0‖ → DifferentiableOn ℂ g (ball 0 1) → g 0 = 0 → deriv g 0 = 1 →
    (∀ z ∈ ball 0 1, deriv g z ≠ 0) →
    ∃ c, ball c (Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)) ⊆
      g '' ball 0 1

theorem main : H1 → H2 → OMA.R_Bloch_landauConstant_exact_value_R3.H3 := by
  intro h1 h2 g
  by_cases h : ‖g 0‖ ≤ 1
  · exact h1 g h
  · exact h2 g (lt_of_not_ge h)

end OMA.R_Bloch_landauConstant_exact_value_R3_H3_R1
