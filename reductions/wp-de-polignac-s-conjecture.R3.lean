import OMAStatements.S_wp_de_polignac_s_conjecture

-- Reduction wp-de-polignac-s-conjecture.R3 of De Polignac's conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_de_polignac_s_conjecture_R3
open OMA.S_wp_de_polignac_s_conjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → Even n →
    {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → Even n →
    {p : ℕ | p.Prime ∧ (p + n).Prime ∧ ∀ q : ℕ, p < q → q < p + n → ¬ q.Prime}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_de_polignac_s_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_wp_de_polignac_s_conjecture_R3
