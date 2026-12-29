import FormalConjectures.ErdosProblems.«1003»

-- Reduction Erdos1003.erdos_1003.R4 of Erdős Problem 1003
-- Credit: @adavidzh

namespace OMA.R_Erdos1003_erdos_1003_R4

open scoped Nat

/-- Even index branch. -/
def H1 : Prop :=
  Set.Infinite {n : ℕ | φ n = φ (n + 1) ∧ n % 2 = 0}

/-- Odd index branch. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | φ n = φ (n + 1) ∧ n % 2 ≠ 0}

theorem main : H1 → H2 → type_of% @Erdos1003.erdos_1003 := by
  intro h1 h2
  exact h1.mono (by intro n hn; exact hn.1)

end OMA.R_Erdos1003_erdos_1003_R4
