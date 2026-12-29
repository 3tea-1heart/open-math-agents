import OMAReductions.R_arxiv_2607_23004_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R2_H1_R1.H1 := by
  intro A small _ _ _ _
  exact small.trans (by decide : (10 : ℕ) ≤ 82)
