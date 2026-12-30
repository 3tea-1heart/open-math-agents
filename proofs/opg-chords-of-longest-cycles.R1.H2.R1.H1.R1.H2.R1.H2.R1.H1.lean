import OMAReductions.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @PythonProgrammer77
/-! Six-label rim search, part H1 of @bigdegenenergy's reduction. -/

set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_opg_chords_of_longest_cycles_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  repeat' apply And.intro
  all_goals decide +kernel
