import OMAStatements.S_arxiv_2609_04980

-- Reduction arxiv-2609.04980.R2 of On the Divisibility Relation $σ(n)\midσ(n+h)$ and a Generalized Erdős--Sierpiński Conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2609_04980_R2
open OMA.S_arxiv_2609_04980

/-- Even residues. -/
def H1 : Prop :=
  ∀ (h k : ℕ), h % 2 = 0 → 1 ≤ h → 1 ≤ k →
      {n : ℕ | 1 ≤ n ∧ ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (h k : ℕ), h % 2 ≠ 0 → 1 ≤ h → 1 ≤ k →
      {n : ℕ | 1 ≤ n ∧ ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2609_04980.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro h k
  by_cases hc : h % 2 = 0
  · exact @h1 h k hc
  · exact @h2 h k hc

end OMA.R_arxiv_2609_04980_R2
