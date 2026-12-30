import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K ≤ 2 → Module.finrank ℚ K = 1 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], 2 < Module.finrank ℚ K → Module.finrank ℚ K = 1 →
    ∀     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1_H2_R1_H1_R1
