import OMAReductions.R_arxiv_2110_09029_R2
import Mathlib

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_arxiv_2110_09029_R2.H2 := by
  intro x h
  exact (h ⟨x⟩).elim
