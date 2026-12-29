import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2_H2_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2_H2_R1_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups WeierstrassCurve.Affine NNReal

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich), 0 < E.Δ → (E.j = 0 ∨ E.j = 1728) →
    (2 : ℕ) • x = 0 → x ≠ 0 →
    ∃ H : AddSubgroup E.tateShafarevich, H.FiniteIndex ∧ x ∉ H

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (x : E.tateShafarevich), E.Δ ≤ 0 → (E.j = 0 ∨ E.j = 1728) →
    (2 : ℕ) • x = 0 → x ≠ 0 →
    ∃ H : AddSubgroup E.tateShafarevich, H.FiniteIndex ∧ x ∉ H

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 E _ x
  by_cases h : 0 < E.Δ
  · exact h1 E x h
  · exact h2 E x (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R2_H2_R2_H2_R1_H1_R1
