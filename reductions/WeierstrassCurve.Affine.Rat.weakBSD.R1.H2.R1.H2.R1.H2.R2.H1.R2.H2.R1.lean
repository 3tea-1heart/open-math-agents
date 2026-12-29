import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2_H2_R1

open WeierstrassCurve.Affine UpperHalfPlane

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), 0 < E.Δ → 0 < N →
    (∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n = (E.LFunction n : ℂ)) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (N : ℕ)
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), E.Δ ≤ 0 → 0 < N →
    (∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n = (E.LFunction n : ℂ)) →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2.H2 := by
  intro h1 h2 E _ N f
  by_cases h : 0 < E.Δ
  · exact h1 E N f h
  · exact h2 E N f (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H1_R2_H2_R1
