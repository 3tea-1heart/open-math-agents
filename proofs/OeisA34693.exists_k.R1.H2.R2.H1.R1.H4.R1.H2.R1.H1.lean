import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro m _ _ h
  interval_cases m <;> first | (norm_num at h; done) | (use 2; norm_num; done) | (use 1; norm_num; done) | (use 3; norm_num; done) | (use 5; norm_num; done) | (use 4; norm_num; done) | (use 6; norm_num; done) | (use 7; norm_num; done) | (use 8; norm_num; done) | (use 9; norm_num; done) | (use 11; norm_num; done) | (use 14; norm_num; done) | (use 12; norm_num; done) | (use 13; norm_num; done) | (use 10; norm_num; done) | (use 23; norm_num; done) | (use 15; norm_num; done)
