import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R2
import Mathlib

-- Credit: @jmillertasirio
/-! Exclude noninjective circle embeddings. -/

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_rectangle_problem_R2.H2 := by
  intro γ emb r hr bad
  exact (bad emb.injective).elim
