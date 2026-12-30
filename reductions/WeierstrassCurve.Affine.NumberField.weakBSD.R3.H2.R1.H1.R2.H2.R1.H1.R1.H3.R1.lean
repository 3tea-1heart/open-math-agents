import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1

/-!
Split H3 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → 3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → 3 ≤ Module.finrank ℚ K →
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ (c : ℝ) (w : ℂ), 0 < c ∧
      ∀ᶠ z : ℂ in 𝓝[≠] 1,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H1_R1_H3_R1
