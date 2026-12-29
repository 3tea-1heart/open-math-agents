import OMAStatements.S_arxiv_2106_00346

-- Reduction arxiv-2106.00346.R1 of Groups of prime degree and the Bateman-Horn Conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2106_00346_R1
open OMA.S_arxiv_2106_00346

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n.Prime → 3 ≤ n →
    {q : ℕ | q.Prime ∧ (∑ i ∈ Finset.range n, q ^ i).Prime}.Infinite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n.Prime → 3 ≤ n →
    {q : ℕ | q.Prime ∧ (∑ i ∈ Finset.range n, q ^ i).Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2106_00346.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2106_00346_R1
