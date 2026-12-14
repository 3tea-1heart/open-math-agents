import OMAStatements.S_arxiv_2610_36179
import Mathlib

/-!
# Short-Mutation vs Deep-Mutation Split of Non-Increasing Height Quiver Acyclicity (arxiv-2610.36179)

Splits existence of a height-non-increasing acyclicity mutation word for skew-symmetric
4-vertex quivers into those already reaching acyclicity within 2 mutations and those
requiring at least 3 mutations.
-/

namespace OMA.R_arxiv_2610_36179_R2

open OMA.S_arxiv_2610_36179

/-- Quivers admitting an acyclicity mutation word of length at most 2. -/
def H1 : Prop :=
  ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) →
    (∃ word : List (Fin 4), word.length ≤ 2 ∧ Acyclic (runMutations B word)) →
    ∃ word : List (Fin 4), Acyclic (runMutations B word) ∧
      ∀ t ≤ word.length, height (runMutations B (word.take t)) ≤ height B

/-- Quivers requiring at least 3 mutations to reach acyclicity. -/
def H2 : Prop :=
  ∀ B : QuiverMatrix, (∀ i j, B i j = -B j i) →
    (∃ word : List (Fin 4), Acyclic (runMutations B word)) →
    (∀ word : List (Fin 4), word.length ≤ 2 → ¬ Acyclic (runMutations B word)) →
    ∃ word : List (Fin 4), Acyclic (runMutations B word) ∧
      ∀ t ≤ word.length, height (runMutations B (word.take t)) ≤ height B

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_36179.main := by
  intro h1 h2 B hskew hex
  by_cases hshort : ∃ word : List (Fin 4), word.length ≤ 2 ∧ Acyclic (runMutations B word)
  · exact h1 B hskew hshort
  · push Not at hshort
    exact h2 B hskew hex hshort

end OMA.R_arxiv_2610_36179_R2
