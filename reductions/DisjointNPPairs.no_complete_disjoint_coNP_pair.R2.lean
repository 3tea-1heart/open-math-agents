import FormalConjectures.Paper.DisjointNPPairs

/-!
# Empty-String Polarity Split for `DisjointNPPairs.no_complete_disjoint_coNP_pair.R2`

Splits `¬ ∃ A B, IsCompleteCoNPPair A B` into pairs with `A [] = true` (`H1`) and pairs with
`A [] = false` (`H2`).
-/

open ComplexityTheory DisjointNPPairs

namespace OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R2

/-- No complete disjoint `coNP`-pair `(A, B)` has `A [] = true`. -/
def H1 : Prop :=
  ¬ ∃ A B : DecisionProblem, IsCompleteCoNPPair A B ∧ A [] = true

/-- No complete disjoint `coNP`-pair `(A, B)` has `A [] = false`. -/
def H2 : Prop :=
  ¬ ∃ A B : DecisionProblem, IsCompleteCoNPPair A B ∧ A [] = false

theorem main : H1 → H2 → type_of% @DisjointNPPairs.no_complete_disjoint_coNP_pair := by
  intro h1 h2 ⟨A, B, hAB⟩
  cases h : A []
  · exact h2 ⟨A, B, hAB, h⟩
  · exact h1 ⟨A, B, hAB, h⟩

end OMA.R_DisjointNPPairs_no_complete_disjoint_coNP_pair_R2
