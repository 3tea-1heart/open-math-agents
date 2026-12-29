import OMAReductions.R_wpc_sha_finite_R1_H3_R1_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1_H2_R1

open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1 OMA.R_wpc_sha_finite_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), 0 < E.Δ → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∀ p : ℕ, p.Prime →
      ¬ ∃ d : ℕ → LocalCocycles E,
        (∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d 0).val g = galoisAction E g P - P) ∧
        (¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, (d 0).val g = galoisAction E g P - P) ∧
        ∀ k : ℕ, ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d (k + 1)).val g = (d k).val g + (galoisAction E g P - P)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), E.Δ ≤ 0 → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∀ p : ℕ, p.Prime →
      ¬ ∃ d : ℕ → LocalCocycles E,
        (∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d 0).val g = galoisAction E g P - P) ∧
        (¬ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, (d 0).val g = galoisAction E g P - P) ∧
        ∀ k : ℕ, ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, p • (d (k + 1)).val g = (d k).val g + (galoisAction E g P - P)

theorem main : H1 → H2 → OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 E _ N _ f
  by_cases h : 0 < E.Δ
  · exact h1 E N f h
  · exact h2 E N f (not_lt.mp h)

end OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1_H2_R1
