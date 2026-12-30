import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1_H2_R1

open WeierstrassCurve Filter
open scoped Topology

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ), 0 < E.Δ → HasseWeil.HasAnalyticContinuation E F → analyticOrderAt F 1 < 2 →
    meromorphicOrderAt F 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ), E.Δ ≤ 0 → HasseWeil.HasAnalyticContinuation E F → analyticOrderAt F 1 < 2 →
    meromorphicOrderAt F 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 E _ F
  by_cases h : 0 < E.Δ
  · exact h1 E F h
  · exact h2 E F (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R3_H2_R1_H2_R1_H2_R1
