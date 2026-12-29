import OMAStatements.S_arxiv_2203_05746

-- Reduction arxiv-2203.05746.R2 of Asymptotic dimension of Artin groups and a new upper bound for Coxeter groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2203_05746_R2
open OMA.S_arxiv_2203_05746
open scoped ENat

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)), n % 2 = 0 → AsdimLe M (definingGraph M).cliqueNum

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : CoxeterMatrix (Fin n)), n % 2 ≠ 0 → AsdimLe M (definingGraph M).cliqueNum

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2203_05746.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M
  by_cases hc : n % 2 = 0
  · exact @h1 n M hc
  · exact @h2 n M hc

end OMA.R_arxiv_2203_05746_R2
