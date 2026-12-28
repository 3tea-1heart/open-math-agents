import OMAStatements.S_arxiv_2609_09972

-- Reduction arxiv-2609.09972.R2 of Percolation of the contact process
-- Credit: @adavidzh

namespace OMA.R_arxiv_2609_09972_R2

open OMA.S_arxiv_2609_09972

/-- Even tree degrees. -/
def H1 : Prop :=
  ∀ d : ℕ, Even d → 2 ≤ d → survivalThreshold d < percolationThreshold d

/-- Odd tree degrees. -/
def H2 : Prop :=
  ∀ d : ℕ, Odd d → 2 ≤ d → survivalThreshold d < percolationThreshold d

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2609_09972.main := by
  intro h1 h2 d hd
  rcases Nat.even_or_odd d with he | ho
  · exact h1 d he hd
  · exact h2 d ho hd

end OMA.R_arxiv_2609_09972_R2
