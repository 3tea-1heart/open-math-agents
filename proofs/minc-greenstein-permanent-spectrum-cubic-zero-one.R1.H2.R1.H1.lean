import OMAReductions.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1_H2_R1

-- Credit: @bigdegenenergy

open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1_H2_R1.H1 := by
  unfold H1
  decide +kernel
