import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1

open Filter Topology

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), Module.finrank ℚ K ≤ 2 → HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ), 2 < Module.finrank ℚ K → HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ ⊤ →
    ∀ (Γ : ℂ → ℂ) (w : ℤ),
      AnalyticAt ℂ Γ 1 → Γ 1 ≠ 0 → (w = 1 ∨ w = -1) →
      (∀ᶠ z : ℂ in 𝓝[≠] 1, Γ (2 - z) * L (2 - z) = (w : ℂ) * (Γ z * L z)) →
      (w : ℂ) = (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2.H2 := by
  intro h1 h2 K _ _ _ E _ L
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E L h
  · exact h2 K E L (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R2_H2_R1
