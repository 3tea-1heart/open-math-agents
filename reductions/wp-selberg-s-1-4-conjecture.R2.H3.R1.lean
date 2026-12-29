import OMAReductions.R_wp_selberg_s_1_4_conjecture_R2

/-!
Split H3 by Γ = ⊤ vs Γ ≠ ⊤.
-/

namespace OMA.R_wp_selberg_s_1_4_conjecture_R2_H3_R1

open MeasureTheory
open scoped ContDiff MatrixGroups UpperHalfPlane

def H1 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), Γ = ⊤ → CongruenceSubgroup.IsCongruenceSubgroup Γ → Γ ≠ ⊤ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 6 / 25 ≤ eigenvalue → eigenvalue < 1 / 4 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

def H2 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)), Γ ≠ ⊤ → CongruenceSubgroup.IsCongruenceSubgroup Γ → Γ ≠ ⊤ →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 6 / 25 ≤ eigenvalue → eigenvalue < 1 / 4 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : Γ) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    False

theorem main : H1 → H2 → OMA.R_wp_selberg_s_1_4_conjecture_R2.H3 := by
  intro h1 h2 Γ
  by_cases h : Γ = ⊤
  · exact h1 Γ h
  · exact h2 Γ (h)

end OMA.R_wp_selberg_s_1_4_conjecture_R2_H3_R1
