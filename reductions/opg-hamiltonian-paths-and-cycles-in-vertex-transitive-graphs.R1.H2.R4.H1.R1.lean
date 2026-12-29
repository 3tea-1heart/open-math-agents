import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4_H1_R1

open SimpleGraph
open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x y u v, G.Adj x y → G.Adj u v →
      ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)) →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → 3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x y u v, G.Adj x y → G.Adj u v →
      ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)) →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4.H1 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4_H1_R1
