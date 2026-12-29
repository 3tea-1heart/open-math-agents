import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The parent step already restricts the graph to more than 21 vertices.
This side of the split therefore has no instances.
-/

theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro V _ _ G _ hsmall hlarge
  exact False.elim ((not_lt_of_ge (hsmall.trans (by decide : 10 ≤ 21))) hlarge)
