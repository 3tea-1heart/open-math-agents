import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H1_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), Fintype.card V ≤ 10 → 9 ≤ Fintype.card V → Odd (Fintype.card V) → ¬ (Fintype.card V).Prime →
    4 ≤ d → Even d → G.IsRegularOfDegree d →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), 10 < Fintype.card V → 9 ≤ Fintype.card V → Odd (Fintype.card V) → ¬ (Fintype.card V).Prime →
    4 ≤ d → Even d → G.IsRegularOfDegree d →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _ d
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G d h
  · exact h2 V G d (Nat.lt_of_not_ge h)

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R1_H1_R1
