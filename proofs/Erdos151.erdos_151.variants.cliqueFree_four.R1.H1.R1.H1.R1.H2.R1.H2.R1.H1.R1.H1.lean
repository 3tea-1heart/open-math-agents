import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The classification concerns graphs on exactly twenty-two vertices.
No graph in the small range can meet that order requirement.
-/

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro V _ _ M _ small size
  rw [size] at small
  exact absurd small (by decide)
