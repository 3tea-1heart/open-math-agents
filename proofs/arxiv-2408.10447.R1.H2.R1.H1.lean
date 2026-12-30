import OMAReductions.R_arxiv_2408_10447_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_arxiv_2408_10447_R1_H2_R1.H1 := by
  intro s hle hgt
  exact ((not_lt_of_ge hle) (lt_trans (by norm_num) hgt)).elim
