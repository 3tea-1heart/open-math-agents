import FormalConjectures.ErdosProblems.«667»

-- Reduction Erdos667.erdos_667.R2 of Erdős Problem 667
-- Credit: @adavidzh

namespace OMA.R_Erdos667_erdos_667_R2

open Erdos667

/-- Even vertex sizes. -/
def H1 : Prop :=
  ∀ p : ℕ, Even p →
    StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

/-- Odd vertex sizes. -/
def H2 : Prop :=
  ∀ p : ℕ, Odd p →
    StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

theorem main : H1 → H2 → type_of% @Erdos667.erdos_667 := by
  intro h1 h2 p
  rcases Nat.even_or_odd p with he | ho
  · exact h1 p he
  · exact h2 p ho

end OMA.R_Erdos667_erdos_667_R2
