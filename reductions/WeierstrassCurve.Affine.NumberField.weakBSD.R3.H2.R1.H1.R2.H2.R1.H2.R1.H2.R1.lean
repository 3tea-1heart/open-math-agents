import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (m : ℤ), Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≡ (Module.finrank ℤ E.Point : ℤ) [ZMOD 2]

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ) (m : ℤ), 2 < Module.finrank ℚ K → Module.finrank ℚ K = 2 →
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (m : WithTop ℤ) →
    m ≡ (Module.finrank ℤ E.Point : ℤ) [ZMOD 2]

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L m
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L m h
  · exact h2 K E L m (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
