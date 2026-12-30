import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1

/-!
Split H3 by Module.finrank ℚ K ≤ 2 vs 2 < Module.finrank ℚ K.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1

open scoped Classical WeierstrassCurve.Affine BigOperators
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1

def H1 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → ¬ IsTotallyReal K → ¬ IsCMField K → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [DecidableEq K]
    [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    [IsScalarTower ℚ K F] [FiniteDimensional K F] [IsGalois K F]
    (E : Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → ¬ IsTotallyReal K → ¬ IsCMField K → Module.finrank K F = 2 →
      (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄F) L) →
      ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 K F _ _ _ _ _ _ _ _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K F E h
  · exact h2 K F E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R3_H2_R1_H2_R1_H3_R1
