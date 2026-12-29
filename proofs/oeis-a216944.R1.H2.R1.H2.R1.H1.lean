import OMAReductions.R_oeis_a216944_R1_H2_R1_H2_R1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a216944_R1_H2_R1_H2_R1.H1 := by
  intro r _ _ hp
  interval_cases r <;> first | (norm_num at hp; done) | (use 3, 25147; norm_num; done) | (use 13, 25127; norm_num; done) | (use 3, 25163; norm_num; done) | (use 7, 25153; norm_num; done) | (use 5, 25171; norm_num; done) | (use 3, 25183; norm_num; done) | (use 11, 25189; norm_num; done) | (use 23, 25163; norm_num; done) | (use 7, 25219; norm_num; done) | (use 3, 25237; norm_num; done) | (use 7, 25229; norm_num; done) | (use 3, 25247; norm_num; done) | (use 7, 25243; norm_num; done) | (use 17, 25253; norm_num; done) | (use 23, 25237; norm_num; done) | (use 3, 25301; norm_num; done) | (use 3, 25303; norm_num; done) | (use 5, 25309; norm_num; done) | (use 7, 25321; norm_num; done) | (use 13, 25307; norm_num; done) | (use 3, 25343; norm_num; done) | (use 7, 25339; norm_num; done) | (use 7, 25349; norm_num; done) | (use 3, 25367; norm_num; done) | (use 7, 25373; norm_num; done) | (use 7, 25391; norm_num; done) | (use 19, 25357; norm_num; done) | (use 5, 25411; norm_num; done) | (use 11, 25409; norm_num; done) | (use 13, 25411; norm_num; done)
