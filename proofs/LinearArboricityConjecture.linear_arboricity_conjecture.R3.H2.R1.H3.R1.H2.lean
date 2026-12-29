import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1.H2 := by
  unfold OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R1_H3_R1.H2
  intro V _ G k hV hcyc
  exfalso
  apply hcyc
  intro v
  exact (hV ⟨v⟩).elim
