import FormalConjectures.Wikipedia.CollatzConjecture

-- Reduction CollatzConjecture.collatz_conjecture.R19 of Collatz conjecture
-- Credit: @adavidzh

namespace OMA.R_CollatzConjecture_collatz_conjecture_R19
open CollatzConjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : n > 0), n % 2 = 0 → ∃ m, collatzStep^[m] n = 1

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : n > 0), n % 2 ≠ 0 → ∃ m, collatzStep^[m] n = 1

theorem main : H1 → H2 →
    type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n hn
  by_cases hc : n % 2 = 0
  · exact @h1 n hn hc
  · exact @h2 n hn hc

end OMA.R_CollatzConjecture_collatz_conjecture_R19
