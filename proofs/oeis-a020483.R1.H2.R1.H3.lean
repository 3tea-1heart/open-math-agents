import OMAReductions.R_oeis_a020483_R1_H2_R1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1.H3 := by
  intro n _ _
  interval_cases n <;> first | (use 3; norm_num; done) | (use 5; norm_num; done) | (use 7; norm_num; done) | (use 11; norm_num; done) | (use 13; norm_num; done) | (use 17; norm_num; done) | (use 19; norm_num; done) | (use 23; norm_num; done) | (use 29; norm_num; done) | (use 31; norm_num; done) | (use 37; norm_num; done) | (use 43; norm_num; done) | (use 41; norm_num; done) | (use 61; norm_num; done) | (use 67; norm_num; done) | (use 47; norm_num; done) | (use 79; norm_num; done) | (use 53; norm_num; done) | (use 59; norm_num; done) | (use 97; norm_num; done) | (use 73; norm_num; done) | (use 89; norm_num; done) | (use 109; norm_num; done) | (use 137; norm_num; done) | (use 157; norm_num; done) | (use 107; norm_num; done)
