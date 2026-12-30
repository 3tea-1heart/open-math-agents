import OMAStatements.S_arxiv_2208_09939

-- Reduction arxiv-2208.09939.R2 of The minimal number of critical points of a smooth function on a closed manifold and the ball category
-- Credit: @adavidzh

namespace OMA.R_arxiv_2208_09939_R2
open OMA.S_arxiv_2208_09939
open Set
open scoped BigOperators ContDiff

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n), n % 2 = 0 → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Coordinates n)) (f : Coordinates n → ℝ) (x₀ : Coordinates n), n % 2 ≠ 0 → IsOpen U → x₀ ∈ U → ContDiffOn ℝ ∞ f U → fderiv ℝ f x₀ = 0 →
      (∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) →
      ∃ H : Set (Coordinates n), IsCylindricalBall U f x₀ H

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2208_09939.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n U f x₀
  by_cases hc : n % 2 = 0
  · exact @h1 n U f x₀ hc
  · exact @h2 n U f x₀ hc

end OMA.R_arxiv_2208_09939_R2
