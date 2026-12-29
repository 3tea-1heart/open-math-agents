import OMAStatements.S_arxiv_2609_09972

-- Reduction arxiv-2609.09972.R3 of Percolation of the contact process on the regular tree
-- Credit: @adavidzh

namespace OMA.R_arxiv_2609_09972_R3
open OMA.S_arxiv_2609_09972
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 2 ≤ d → survivalThreshold d < percolationThreshold d

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d → survivalThreshold d < percolationThreshold d

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2609_09972.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2609_09972_R3
