import OMAReductions.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a254688_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m _ _ ho
  interval_cases m <;> first | (norm_num [Nat.odd_iff] at ho; done) | (use 6; norm_num; done) | (use 18; norm_num; done) | (use 30; norm_num; done) | (use 14; norm_num; done) | (use 36; norm_num; done) | (use 54; norm_num; done) | (use 90; norm_num; done) | (use 48; norm_num; done) | (use 20; norm_num; done) | (use 8; norm_num; done) | (use 2; norm_num; done) | (use 138; norm_num; done) | (use 186; norm_num; done) | (use 26; norm_num; done) | (use 68; norm_num; done) | (use 44; norm_num; done) | (use 50; norm_num; done) | (use 78; norm_num; done) | (use 168; norm_num; done) | (use 56; norm_num; done) | (use 120; norm_num; done) | (use 98; norm_num; done) | (use 114; norm_num; done) | (use 74; norm_num; done) | (use 156; norm_num; done) | (use 128; norm_num; done) | (use 270; norm_num; done) | (use 140; norm_num; done) | (use 116; norm_num; done)
