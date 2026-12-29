import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m _ _ _ h4 h3
  interval_cases m <;> first | (norm_num at h4; done) | (norm_num at h3; done) | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 4; norm_num; done) | (use 5; norm_num; done) | (use 3; norm_num; done) | (use 7; norm_num; done) | (use 6; norm_num; done) | (use 8; norm_num; done) | (use 11; norm_num; done) | (use 9; norm_num; done) | (use 18; norm_num; done) | (use 15; norm_num; done)
