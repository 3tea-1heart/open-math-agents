import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset Filter MeasureTheory Set Asymptotics NumberField
open scoped Topology Interval FourierTransform NumberField

def H1 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L], Module.finrank ℚ K ≤ 2 → IsGalois K L →
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → Q s * dedekindZeta K s = dedekindZeta L s

def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L], 2 < Module.finrank ℚ K → IsGalois K L →
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → Q s * dedekindZeta K s = dedekindZeta L s

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K L _ _ _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K L h
  · exact h2 K L (Nat.lt_of_not_ge h)

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
