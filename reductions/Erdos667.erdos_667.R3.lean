import FormalConjectures.ErdosProblems.«667»

-- Reduction Erdos667.erdos_667.R3 of Erdős Problem 667
-- Credit: @adavidzh

namespace OMA.R_Erdos667_erdos_667_R3
open Erdos667
open SimpleGraph Filter
open Classical in

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

theorem main : H1 → H2 →
    type_of% @Erdos667.erdos_667 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_Erdos667_erdos_667_R3
