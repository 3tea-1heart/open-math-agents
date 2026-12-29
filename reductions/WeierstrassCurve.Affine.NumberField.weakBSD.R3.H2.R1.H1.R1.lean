import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = (-1 : ℂ) ^ Module.finrank ℤ E.Point ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = (-1 : ℂ) ^ Module.finrank ℤ E.Point ∧
      ∀ᶠ z in 𝓝[≠] (1 : ℂ), L (2 - z) = u z * L z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R1
