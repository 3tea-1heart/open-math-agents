import OMAStatements.S_arxiv_2607_10971

-- Reduction arxiv-2607.10971.R2 of Lattice point counting in Cygan--Korányi balls on Heisenberg groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2607_10971_R2
open OMA.S_arxiv_2607_10971

/-- Even residues. -/
def H1 : Prop :=
  ∀ (q : ℕ), q % 2 = 0 → 3 ≤ q →
      IsGLB {κ : ℝ | AdmissibleExponent q κ} (2 * (q : ℝ) - 1)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (q : ℕ), q % 2 ≠ 0 → 3 ≤ q →
      IsGLB {κ : ℝ | AdmissibleExponent q κ} (2 * (q : ℝ) - 1)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2607_10971.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : q % 2 = 0
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_arxiv_2607_10971_R2
