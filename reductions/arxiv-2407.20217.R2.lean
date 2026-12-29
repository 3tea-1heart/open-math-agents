import OMAStatements.S_arxiv_2407_20217

-- Reduction arxiv-2407.20217.R2 of A new framework for identifying most reliable graphs and a correction to the $K_{3,3}$-theorem
-- Credit: @adavidzh

namespace OMA.R_arxiv_2407_20217_R2
open OMA.S_arxiv_2407_20217
open scoped BigOperators

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ →
        (∀ H : MultiGraph n (n + 5), ConnectedWith H Finset.univ →
          reliability H p ≤ reliability G p) →
        BalancedWeakSubdivision G

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ G : MultiGraph n (n + 5), ConnectedWith G Finset.univ →
        (∀ H : MultiGraph n (n + 5), ConnectedWith H Finset.univ →
          reliability H p ≤ reliability G p) →
        BalancedWeakSubdivision G

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2407_20217.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2407_20217_R2
