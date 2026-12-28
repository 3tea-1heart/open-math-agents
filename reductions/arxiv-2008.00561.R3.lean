import OMAStatements.S_arxiv_2008_00561

-- Reduction arxiv-2008.00561.R3 of Tree pivot-minors and linear rank-width
-- Credit: @adavidzh

namespace OMA.R_arxiv_2008_00561_R3
open OMA.S_arxiv_2008_00561

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → ∃ bound : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
        ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → ∃ bound : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
        ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2008_00561.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_arxiv_2008_00561_R3
