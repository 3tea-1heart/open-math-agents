import OMAReductions.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ ho _ hn
  interval_cases n <;> first | (norm_num [Nat.odd_iff] at ho; done) | (norm_num at hn; done) | (use 4; norm_num; done) | (use 10; norm_num; done) | (use 2; norm_num; done) | (use 8; norm_num; done) | (use 20; norm_num; done) | (use 22; norm_num; done) | (use 6; norm_num; done) | (use 16; norm_num; done) | (use 12; norm_num; done) | (use 30; norm_num; done) | (use 14; norm_num; done) | (use 18; norm_num; done) | (use 26; norm_num; done) | (use 32; norm_num; done) | (use 24; norm_num; done) | (use 28; norm_num; done) | (use 34; norm_num; done) | (use 44; norm_num; done) | (use 50; norm_num; done)
