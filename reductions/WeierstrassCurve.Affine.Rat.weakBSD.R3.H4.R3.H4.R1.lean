import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

/-!
Split H4 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), 0 < E.Δ → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), E.Δ ≤ 0 → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      n ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H4 := by
  intro h1 h2 E _ N _ f
  by_cases h : 0 < E.Δ
  · exact h1 E N f h
  · exact h2 E N f (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1
