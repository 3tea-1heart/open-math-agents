import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1

open WeierstrassCurve HasseWeil

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K ≤ 2 → 1 < Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], 2 < Module.finrank ℚ K → 1 < Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3.H2 := by
  intro h1 h2 K _ _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R3_H2_R1
