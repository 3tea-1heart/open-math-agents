import OMAStatements.S_arxiv_2008_00561

-- Reduction arxiv-2008.00561.R2 of Tree pivot-minors and linear rank-width
-- Credit: @adavidzh

namespace OMA.R_arxiv_2008_00561_R2

open OMA.S_arxiv_2008_00561

/-- Even forbidden pivot-minor orders. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 0 < k → ∃ bound : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

/-- Odd forbidden pivot-minor orders. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 0 < k → ∃ bound : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ HasPathPivotMinor G k →
      ∃ order : Equiv.Perm (Fin n), ∀ j ≤ n, cutRank G order j ≤ bound

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2008_00561.main := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he hk
  · exact h2 k ho hk

end OMA.R_arxiv_2008_00561_R2
