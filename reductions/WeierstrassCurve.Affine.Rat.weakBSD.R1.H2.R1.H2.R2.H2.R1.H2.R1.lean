import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    Finite E.tateShafarevich

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 E _ L
  by_cases h : 0 < E.Δ
  · exact h1 E L h
  · exact h2 E L (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R1_H2_R1
