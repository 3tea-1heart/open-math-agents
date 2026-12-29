import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x _ _ ho
  interval_cases x <;> first | (norm_num [Nat.odd_iff] at ho; done) | (use 2; norm_num; done) | (use 6; norm_num; done) | (use 1; norm_num; done) | (use 5; norm_num; done) | (use 9; norm_num; done) | (use 8; norm_num; done) | (use 3; norm_num; done) | (use 4; norm_num; done) | (use 14; norm_num; done) | (use 11; norm_num; done) | (use 7; norm_num; done) | (use 10; norm_num; done) | (use 15; norm_num; done) | (use 17; norm_num; done) | (use 24; norm_num; done) | (use 19; norm_num; done) | (use 29; norm_num; done) | (use 20; norm_num; done) | (use 23; norm_num; done) | (use 16; norm_num; done) | (use 54; norm_num; done) | (use 21; norm_num; done)
