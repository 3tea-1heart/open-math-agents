import OMAReductions.R_oeis_a281292_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @yidakra

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a281292_R1_H2_R1_H1_R1.H1 := by
  intro k _ _
  interval_cases k <;> first | (use 4; norm_num; done) | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 5; norm_num; done) | (use 10; norm_num; done) | (use 3; norm_num; done) | (use 8; norm_num; done) | (use 6; norm_num; done) | (use 13; norm_num; done) | (use 7; norm_num; done) | (use 15; norm_num; done) | (use 16; norm_num; done) | (use 9; norm_num; done) | (use 29; norm_num; done) | (use 22; norm_num; done)
