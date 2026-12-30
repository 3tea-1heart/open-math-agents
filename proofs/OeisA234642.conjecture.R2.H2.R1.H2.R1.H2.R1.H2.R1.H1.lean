import OMAReductions.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA234642.conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t _ _ _ _
  interval_cases t <;> first | (use 5; norm_num; done) | (use 7; norm_num; done) | (use 11; norm_num; done) | (use 13; norm_num; done) | (use 17; norm_num; done) | (use 19; norm_num; done) | (use 23; norm_num; done) | (use 31; norm_num; done) | (use 29; norm_num; done) | (use 43; norm_num; done) | (use 37; norm_num; done) | (use 73; norm_num; done) | (use 47; norm_num; done) | (use 41; norm_num; done) | (use 61; norm_num; done) | (use 53; norm_num; done) | (use 67; norm_num; done) | (use 139; norm_num; done) | (use 79; norm_num; done)
