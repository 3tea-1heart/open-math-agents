import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1_H2_R1

open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasAnalyticContinuation E F →
    ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j F 1 = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasAnalyticContinuation E F →
    ∀ j : ℕ, j < Module.finrank ℤ E.Point → iteratedDeriv j F 1 = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ F
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E F h
  · exact h2 K E F (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R2_H2_R1_H2_R1_H2_R1
