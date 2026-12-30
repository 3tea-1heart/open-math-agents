import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1_H2_R1
