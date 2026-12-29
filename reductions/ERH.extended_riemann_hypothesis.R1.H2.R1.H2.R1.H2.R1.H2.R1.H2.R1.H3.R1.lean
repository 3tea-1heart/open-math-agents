import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H3 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Complex Finset Filter MeasureTheory Set Asymptotics NumberField
open scoped Topology Interval FourierTransform NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} →
    (∀ s : ℂ, 1 < s.re → F s * dedekindZeta K s = 1) →
    ∀ b : ℝ, 1 / 2 < b → b < 1 → ∀ d : ℝ, 0 < d →
      ∃ C T : ℝ, ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → T ≤ |s.im| →
        ‖F s‖ ≤ C * (1 + |s.im|) ^ d

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ), 2 < Module.finrank ℚ K → DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} →
    (∀ s : ℂ, 1 < s.re → F s * dedekindZeta K s = 1) →
    ∀ b : ℝ, 1 / 2 < b → b < 1 → ∀ d : ℝ, 0 < d →
      ∃ C T : ℝ, ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → T ≤ |s.im| →
        ‖F s‖ ≤ C * (1 + |s.im|) ^ d

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 K _ _ F
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K F h
  · exact h2 K F (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
