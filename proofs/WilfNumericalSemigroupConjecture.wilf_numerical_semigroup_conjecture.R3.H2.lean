import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R3
import Mathlib

-- Step WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R3.H2
-- Credit: @SultanovIlnur
-- The hypothesis says the type has no element, but the statement itself already gives one.

theorem OMA.solution : OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R3.H2 := by
  intro S _ h
  exact (h ⟨S⟩).elim
