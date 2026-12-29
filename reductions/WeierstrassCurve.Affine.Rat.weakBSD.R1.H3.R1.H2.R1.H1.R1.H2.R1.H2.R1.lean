import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) * (χ n : ℂ)) s

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) * (χ n : ℂ)) s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
