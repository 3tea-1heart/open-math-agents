import FormalConjectures.ErdosProblems.«141»

-- Reduction Erdos141.erdos_141.R4 of Erdős Problem 141
-- Credit: @adavidzh

namespace OMA.R_Erdos141_erdos_141_R4

open Erdos141

/-- Even progression lengths. -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 3 ≤ k →
    ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k

/-- Odd progression lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 3 ≤ k →
    ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141 := by
  intro h1 h2 k hk
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k he hk
  · exact h2 k ho hk

end OMA.R_Erdos141_erdos_141_R4
