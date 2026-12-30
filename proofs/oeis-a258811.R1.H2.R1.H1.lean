import OMAReductions.R_oeis_a258811_R1_H2_R1

/-
Step oeis-a258811.R1.H2.R1.H1:
The hypotheses r <= 0 and 0 < r for r : Q are contradictory.
-/

theorem OMA.solution : OMA.R_oeis_a258811_R1_H2_R1.H1 := by
  intro r hle hlt
  exact False.elim (not_lt_of_ge hle hlt)
