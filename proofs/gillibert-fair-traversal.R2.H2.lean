import OMAReductions.R_gillibert_fair_traversal_R2
import Mathlib

-- Credit: @jmillertasirio
/-! Connected graphs have a vertex. -/

theorem OMA.solution : OMA.R_gillibert_fair_traversal_R2.H2 := by
  intro V _ _ G empty conn
  exact (empty conn.nonempty).elim
