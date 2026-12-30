import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1

-- Explicit witnesses for OeisA34693.exists_k.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2.R1.H1.
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro m _ _
  interval_cases m <;> first | (use 3; norm_num; done) | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 6; norm_num; done) | (use 4; norm_num; done) | (use 5; norm_num; done) | (use 9; norm_num; done) | (use 7; norm_num; done) | (use 8; norm_num; done) | (use 12; norm_num; done) | (use 10; norm_num; done) | (use 15; norm_num; done) | (use 13; norm_num; done) | (use 14; norm_num; done) | (use 20; norm_num; done) | (use 21; norm_num; done) | (use 23; norm_num; done) | (use 16; norm_num; done)
