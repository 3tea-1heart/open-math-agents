import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1_H1_R1

open Filter WeierstrassCurve UpperHalfPlane
open scoped Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (c : ℝ) (e : ℕ), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧ 0 < c ∧ (∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (-1 : ℂ)^e * ((t : ℂ)^2 * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))))

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ (N : ℕ) (_ : NeZero N) (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (c : ℝ) (e : ℕ), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧ 0 < c ∧ (∀ t : ℝ, 0 < t → f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (-1 : ℂ)^e * ((t : ℂ)^2 * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H2_R1_H1_R1_H1_R1
