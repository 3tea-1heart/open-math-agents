import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1_H1_R1

open Complex Filter
open scoped Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H3_R1_H1_R1
