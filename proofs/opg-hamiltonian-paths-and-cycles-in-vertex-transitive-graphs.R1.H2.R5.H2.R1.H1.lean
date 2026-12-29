import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5_H2_R1

-- Step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R5.H2.R1.H1: vacuous, since Fintype.card V ≤ 10 and 15 ≤ Fintype.card V cannot hold together.

theorem OMA.solution : OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R5_H2_R1.H1 := by
  intro V _ _ G hle hbig
  exfalso
  omega
