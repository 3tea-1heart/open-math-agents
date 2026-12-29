import FormalConjectures.OptimizationConstants.«6a»

-- Credit: @aspher1 and subsequent contributors for the two-set test.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/Constant6a.c6a_upper_bound.lean
open Finset
theorem OMA.solution : type_of% @Constant6a.c6a_upper_bound :=
  csSup_le ⟨0, by simp⟩ λ c H ↦ by
    specialize H {∅, {0}} (by decide)
    simp [filter_insert, filter_singleton, apply_ite] at H
    grind
