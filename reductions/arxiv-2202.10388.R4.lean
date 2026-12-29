import OMAStatements.S_arxiv_2202_10388

-- Reduction arxiv-2202.10388.R4 of On Ramsey size-linear graphs and related questions
-- Credit: @adavidzh

namespace OMA.R_arxiv_2202_10388_R4
open OMA.S_arxiv_2202_10388

/-- Even residues. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 1 ≤ k → ∀ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected →
    ((H.edgeSet.ncard : ℤ) - (m : ℤ) ≤ ((k + 1).choose 2 : ℤ) - 2) →
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (ramsey H n : ℝ)) (fun n : ℕ => (n : ℝ) ^ k)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2202_10388.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_arxiv_2202_10388_R4
