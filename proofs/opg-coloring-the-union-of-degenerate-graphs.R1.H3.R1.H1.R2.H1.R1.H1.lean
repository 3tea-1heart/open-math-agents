import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The cardinality bounds in this branch have disjoint ranges.
-/

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H3_R1_H1_R2_H1_R1.H1 := by
  intro V _ _ F D _ _ small large
  exact (absurd (large.trans small) (by decide))
