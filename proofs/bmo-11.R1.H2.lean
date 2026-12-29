import OMAReductions.R_bmo_11_R1

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_bmo_11_R1.H2 := by
  unfold OMA.R_bmo_11_R1.H2
  decide +kernel
