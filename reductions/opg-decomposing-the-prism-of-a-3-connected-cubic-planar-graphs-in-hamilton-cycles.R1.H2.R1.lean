import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H2_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → ¬ G.IsHamiltonian →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → ¬ G.IsHamiltonian →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

theorem main : H1 → H2 → OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H2_R1
