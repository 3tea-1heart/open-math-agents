import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1_H1_R1

open SimpleGraph
open OMA.S_opg_decomposing_a_connected_graph_into_paths
open SimpleGraph GallaiPendant OMA.S_opg_decomposing_a_connected_graph_into_paths

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.Connected → Fintype.card V % 2 = 0 →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 3) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.Connected → Fintype.card V % 2 = 0 →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 3) →
    ∃ m : ℕ, 2*m ≤ Fintype.card V ∧ HasPathDecomposition G m

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1_H2_R1_H1_R1
