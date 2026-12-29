import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1_H2_R1

-- Credit: @vavo

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m _ _ ho
  interval_cases m <;> first | (norm_num [Nat.odd_iff] at ho; done) | (use 1; norm_num; done) | (use 0; norm_num; done) | (use 3; norm_num; done) | (use 2; norm_num; done) | (use 4; norm_num; done) | (use 5; norm_num; done) | (use 6; norm_num; done) | (use 8; norm_num; done) | (use 11; norm_num; done) | (use 7; norm_num; done) | (use 9; norm_num; done) | (use 14; norm_num; done) | (use 10; norm_num; done) | (use 13; norm_num; done) | (use 16; norm_num; done) | (use 12; norm_num; done) | (use 24; norm_num; done) | (use 22; norm_num; done) | (use 18; norm_num; done) | (use 23; norm_num; done) | (use 21; norm_num; done) | (use 19; norm_num; done)
