import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

open MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Real

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ (N : ℕ) (f : CuspForm (Gamma0 N) 2) (lam : ℂ),
      0 < N ∧ (∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      ∀ z w : ℍ, (w : ℂ) = -1 / ((N : ℂ) * (z : ℂ)) →
        f w = lam * (N : ℂ) * (z : ℂ)^2 * f z

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ (N : ℕ) (f : CuspForm (Gamma0 N) 2) (lam : ℂ),
      0 < N ∧ (∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
      ∀ z w : ℍ, (w : ℂ) = -1 / ((N : ℂ) * (z : ℂ)) →
        f w = lam * (N : ℂ) * (z : ℂ)^2 * f z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
