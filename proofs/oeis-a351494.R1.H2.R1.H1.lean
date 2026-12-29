import OMAReductions.R_oeis_a351494_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a351494_R1_H2_R1.H1 := by
  intro n _ _ hroot _
  interval_cases n <;> first | (use 1; norm_num; done) | (use 2; norm_num; done) | (use 4; norm_num; done) | (use 6; norm_num; done) | (use 8; norm_num; done) | (use 16; norm_num; done) | (use 22; norm_num; done) | (refine (hroot (1 / 3) ?_).elim; norm_num; done) | (refine (hroot (1 / 4) ?_).elim; norm_num; done) | (refine (hroot (1 / 5) ?_).elim; norm_num; done) | (refine (hroot (1 / 6) ?_).elim; norm_num; done)
