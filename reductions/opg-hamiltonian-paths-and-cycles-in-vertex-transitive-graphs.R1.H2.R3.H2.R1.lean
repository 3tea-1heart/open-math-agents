import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H2_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G → ¬ Even (Fintype.card V) →
    (¬ ∃ (r c : ℕ) (e : Fin r × Fin c ≃ V), 2 ≤ r ∧ 2 ≤ c ∧
      (∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
        G.Adj (e (i, j)) (e (i, j'))) ∧
      (∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
        G.Adj (e (i, j)) (e (i', j)))) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → 3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G → ¬ Even (Fintype.card V) →
    (¬ ∃ (r c : ℕ) (e : Fin r × Fin c ≃ V), 2 ≤ r ∧ 2 ≤ c ∧
      (∀ (i : Fin r) (j j' : Fin c), j.val + 1 = j'.val →
        G.Adj (e (i, j)) (e (i, j'))) ∧
      (∀ (i i' : Fin r) (j : Fin c), i.val + 1 = i'.val →
        G.Adj (e (i, j)) (e (i', j)))) →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3.H2 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H2_R1
