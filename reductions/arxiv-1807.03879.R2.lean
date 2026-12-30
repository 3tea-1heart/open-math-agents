import OMAStatements.S_arxiv_1807_03879

-- Reduction arxiv-1807.03879.R2 of Expansion in simple groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_1807_03879_R2
open OMA.S_arxiv_1807_03879
open Filter Topology

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n : ℕ => expandingProbability n k ε) atTop (𝓝 1)

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
    Tendsto (fun n : ℕ => expandingProbability n k ε) atTop (𝓝 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1807_03879.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_arxiv_1807_03879_R2
