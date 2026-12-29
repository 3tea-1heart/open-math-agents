import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R1

open Filter
open scoped Topology
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
open Set
open WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (d : ℕ), 0 < E.Δ → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    d ≤ 1 → Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = d ∧ Finite E.tateShafarevich

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (d : ℕ), E.Δ ≤ 0 → HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    d ≤ 1 → Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = d ∧ Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 E _ L d
  by_cases h : 0 < E.Δ
  · exact h1 E L d h
  · exact h2 E L d (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1_H2_R1
