import FormalConjectures.ErdosProblems.«932»

-- Reduction Erdos932.erdos_932.R3 of Erdős Problem 932
-- Credit: @adavidzh

namespace OMA.R_Erdos932_erdos_932_R3

open scoped Nat

/-- Even index branch. -/
def H1 : Prop :=
  Set.Infinite {r : ℕ | 2 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ∧ r % 2 = 0}

/-- Odd index branch. -/
def H2 : Prop :=
  Set.Infinite {r : ℕ | 2 ≤ (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime) |>.filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ∧ r % 2 ≠ 0}

theorem main : H1 → H2 → type_of% @Erdos932.erdos_932 := by
  intro h1 h2
  exact h1.mono (by intro r hr; exact hr.1)

end OMA.R_Erdos932_erdos_932_R3
