import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → (E.j = 0 ∨ E.j = 1728) →
    (∃ (L g : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ g 1 ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) ∧
      (g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0))) →
    Finite E.tateShafarevich

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → (E.j = 0 ∨ E.j = 1728) →
    (∃ (L g : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ g 1 ∧ (∀ᶠ z in 𝓝[≠] (1 : ℂ), L z = g z) ∧
      (g 1 ≠ 0 ∨ (g 1 = 0 ∧ deriv g 1 ≠ 0))) →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
