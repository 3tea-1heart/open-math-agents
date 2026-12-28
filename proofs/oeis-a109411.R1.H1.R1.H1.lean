import OMAReductions.R_oeis_a109411_R1_H1_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a109411_R1_H1_R1.H1 := by
  intro s _ _ he _ _ _ _
  interval_cases s <;> first | (norm_num [Nat.even_iff] at he; done) | (use 2; norm_num; done) | (use 3; norm_num; done) | (use 5; norm_num; done) | (use 7; norm_num; done) | (use 13; norm_num; done) | (use 11; norm_num; done) | (use 19; norm_num; done) | (use 17; norm_num; done) | (use 37; norm_num; done) | (use 31; norm_num; done) | (use 43; norm_num; done)
