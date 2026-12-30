import OMAReductions.R_oeis_a057368_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ he _
  interval_cases n <;> first | (norm_num [Nat.even_iff] at he; done) | (use 1; norm_num; done) | (use 5; norm_num; done) | (use 13; norm_num; done) | (use 7; norm_num; done) | (use 3; norm_num; done) | (use 11; norm_num; done) | (use 9; norm_num; done) | (use 25; norm_num; done) | (use 23; norm_num; done) | (use 17; norm_num; done) | (use 19; norm_num; done) | (use 27; norm_num; done) | (use 35; norm_num; done) | (use 15; norm_num; done) | (use 31; norm_num; done) | (use 33; norm_num; done) | (use 53; norm_num; done) | (use 75; norm_num; done) | (use 55; norm_num; done) | (use 21; norm_num; done) | (use 29; norm_num; done) | (use 65; norm_num; done)
