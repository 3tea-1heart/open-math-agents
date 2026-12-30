import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    Module.finrank ℤ E.Point = 0 →
    ¬ (meromorphicOrderAt L 1 = ⊤ ∨ ∃ a : ℤ, 0 ≤ a ∧ meromorphicOrderAt L 1 = a) →
    ∀ᶠ x : ℝ in 𝓝[>] 1,
      (Module.finrank ℤ E.Point : ℝ) - 1 / 2 ≤ (((x : ℂ) - 1) * logDeriv L (x : ℂ)).«re»

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2.H1 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H2_R2_H1_R1
