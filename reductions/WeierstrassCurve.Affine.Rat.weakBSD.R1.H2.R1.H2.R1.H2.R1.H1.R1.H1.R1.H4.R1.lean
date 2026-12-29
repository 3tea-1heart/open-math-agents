import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Split H4 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

open Filter WeierstrassCurve UpperHalfPlane
open scoped Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), 0 < E.Δ → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), E.Δ ≤ 0 → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 E _ N _ f
  by_cases h : 0 < E.Δ
  · exact h1 E N f h
  · exact h2 E N f (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
