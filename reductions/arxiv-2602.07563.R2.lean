import OMAStatements.S_arxiv_2602_07563

-- Reduction arxiv-2602.07563.R2 of Moment generating functions in combinatorial optimization: Bipartite matching
-- Credit: @adavidzh

namespace OMA.R_arxiv_2602_07563_R2
open OMA.S_arxiv_2602_07563
open MeasureTheory

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k m n : ℕ), k % 2 = 0 → 0 < k → k ≤ m → k ≤ n →
      ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k → momentGF k m n z ≠ 0

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k m n : ℕ), k % 2 ≠ 0 → 0 < k → k ≤ m → k ≤ n →
      ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k → momentGF k m n z ≠ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2602_07563.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k m n
  by_cases hc : k % 2 = 0
  · exact @h1 k m n hc
  · exact @h2 k m n hc

end OMA.R_arxiv_2602_07563_R2
