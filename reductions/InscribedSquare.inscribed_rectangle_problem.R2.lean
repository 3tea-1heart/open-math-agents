import FormalConjectures.Wikipedia.InscribedSquare

-- Reduction InscribedSquare.inscribed_rectangle_problem.R2 of Inscribed rectangle problem
-- Credit: @adavidzh

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R2
open InscribedSquare
open Topology ContDiff Manifold
open scoped EuclideanGeometry

/-- First half. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²) (hγ : IsEmbedding γ) (r : ℝ) (hr : r > 0), Function.Injective γ → ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

/-- Second half. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²) (hγ : IsEmbedding γ) (r : ℝ) (hr : r > 0), ¬ Function.Injective γ → ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

theorem main : H1 → H2 →
    type_of% @InscribedSquare.inscribed_rectangle_problem := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro γ hγ r hr
  by_cases hc : Function.Injective γ
  · exact @h1 γ hγ r hr hc
  · exact @h2 γ hγ r hr hc

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R2
