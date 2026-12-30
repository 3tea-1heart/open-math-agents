import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1
import Mathlib

open CatchUp

/-! Split at the least admissible value. -/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1

def H1 : Prop := ∀ N : ℕ, Even (N * (N + 1) / 2) → 1 ≤ N → N = 1 → CatchUp.valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ CatchUp.Outcome.win
def H2 : Prop := ∀ N : ℕ, Even (N * (N + 1) / 2) → 1 ≤ N → N ≠ 1 → CatchUp.valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ CatchUp.Outcome.win
theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H1 := by
  intro hA hB N
  intro h1
  intro h2
  by_cases h : N = 1
  · exact hA N h1 h2 h
  · exact hB N h1 h2 h
end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R1
