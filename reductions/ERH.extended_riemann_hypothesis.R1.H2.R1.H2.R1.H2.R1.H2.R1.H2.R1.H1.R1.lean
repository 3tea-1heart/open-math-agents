import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ L = 2.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Complex Finset Filter MeasureTheory Set Asymptotics NumberField
open scoped Topology Interval FourierTransform NumberField

def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L ≤ 2 → IsGalois ℚ L →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s * dedekindZeta L s = 1

def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], 2 < Module.finrank ℚ L → IsGalois ℚ L →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s * dedekindZeta L s = 1

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 L _ _
  by_cases h : Module.finrank ℚ L ≤ 2
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
