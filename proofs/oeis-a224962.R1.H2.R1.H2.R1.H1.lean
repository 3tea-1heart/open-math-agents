import OMAReductions.R_oeis_a224962_R1_H2_R1_H2_R1

-- Credit: @vavo

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a224962_R1_H2_R1_H2_R1.H1 := by
  intro p _ _ hp
  interval_cases p <;> first | (norm_num at hp; done) | (use 5; norm_num; done) | (use 2; norm_num; done) | (use 3; norm_num; done) | (use 23; norm_num; done) | (use 11; norm_num; done) | (use 7; norm_num; done) | (use 17; norm_num; done) | (use 71; norm_num; done) | (use 41; norm_num; done) | (use 13; norm_num; done)
