import OMAReductions.R_oeis_a212275_R1_H1_R1_H2_R1

-- Credit: @<handle>

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a212275_R1_H1_R1_H2_R1.H1 := by
  intro c _ _ h
  interval_cases c <;> first | (norm_num at h; done) | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 4; norm_num; done) | (use 5; norm_num; done) | (use 3; norm_num; done) | (use 10; norm_num; done) | (use 6; norm_num; done) | (use 9; norm_num; done) | (use 8; norm_num; done) | (use 7; norm_num; done) | (use 16; norm_num; done) | (use 12; norm_num; done) | (use 20; norm_num; done) | (use 13; norm_num; done) | (use 17; norm_num; done) | (use 15; norm_num; done) | (use 23; norm_num; done) | (use 11; norm_num; done) | (use 22; norm_num; done) | (use 14; norm_num; done) | (use 26; norm_num; done) | (use 21; norm_num; done)
