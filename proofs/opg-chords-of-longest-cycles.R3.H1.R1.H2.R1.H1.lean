import OMAReductions.R_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1

-- Step opg-chords-of-longest-cycles.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction opg-chords-of-longest-cycles.R3.H1.R1.H2.R1
-- Credit: @yidakra
-- Two hypotheses give incompatible numeric bounds on Fintype.card V (lower 12, upper 10), so the step holds vacuously.

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1.H1 := by
  intro x0
  intros
  exfalso
  omega
