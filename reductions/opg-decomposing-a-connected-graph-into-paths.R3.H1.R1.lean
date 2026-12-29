import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R3_H1_R1

open OMA.S_opg_decomposing_a_connected_graph_into_paths SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → G.Connected → (∀ v : V, Even (G.degree v)) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 3 ≤ Fintype.card V → G.Connected → (∀ v : V, Even (G.degree v)) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R3.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R3_H1_R1
