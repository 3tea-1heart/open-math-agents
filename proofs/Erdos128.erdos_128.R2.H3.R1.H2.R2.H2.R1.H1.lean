import OMAReductions.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The lower bound on the graph order rules out this small case before
the density assumptions are needed.
-/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro V _ G small lower
  exact absurd (lower.trans small) (by decide)
