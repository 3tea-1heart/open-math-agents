import OMAStatements.S_wp_newman_s_conjecture

-- Reduction wp-newman-s-conjecture.R2 of Newman's conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_newman_s_conjecture_R2
open OMA.S_wp_newman_s_conjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (m r : ℕ), m % 2 = 0 → 0 < m → r < m →
      {n : ℕ | Fintype.card (Nat.Partition n) % m = r}.Infinite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (m r : ℕ), m % 2 ≠ 0 → 0 < m → r < m →
      {n : ℕ | Fintype.card (Nat.Partition n) % m = r}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_newman_s_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m r
  by_cases hc : m % 2 = 0
  · exact @h1 m r hc
  · exact @h2 m r hc

end OMA.R_wp_newman_s_conjecture_R2
