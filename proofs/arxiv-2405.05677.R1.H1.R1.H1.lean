import OMAReductions.R_arxiv_2405_05677_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The two parameter bounds are disjoint. -/

theorem OMA.solution : OMA.R_arxiv_2405_05677_R1_H1_R1.H1 := by
  intro α hi lo
  exact False.elim ((not_lt_of_ge hi) (lt_trans zero_lt_one lo))
