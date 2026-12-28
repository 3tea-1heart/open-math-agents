import OMAStatements.S_arxiv_2610_21462

-- Reduction arxiv-2610.21462.R2 of Semiclassical Band Splitting in the Infinite Chern Band Model
-- Credit: @adavidzh

namespace OMA.R_arxiv_2610_21462_R2
open OMA.S_arxiv_2610_21462

/-- First half. -/
def H1 : Prop :=
  ∀ (B h : ℝ), B < 0 → 0 ≤ B → B < Real.pi → 0 < h →
      ∀ k₁ k₂ : ℝ,
        ∃ (E : ℝ) (u : Lattice → ℂ), IsEigenvector B h k₁ k₂ E u ∧
          (∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E') ∧
          ∀ v, IsEigenvector B h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j

/-- Second half. -/
def H2 : Prop :=
  ∀ (B h : ℝ), ¬ (B < 0) → 0 ≤ B → B < Real.pi → 0 < h →
      ∀ k₁ k₂ : ℝ,
        ∃ (E : ℝ) (u : Lattice → ℂ), IsEigenvector B h k₁ k₂ E u ∧
          (∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E') ∧
          ∀ v, IsEigenvector B h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2610_21462.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B h
  by_cases hc : B < 0
  · exact @h1 B h hc
  · exact @h2 B h hc

end OMA.R_arxiv_2610_21462_R2
