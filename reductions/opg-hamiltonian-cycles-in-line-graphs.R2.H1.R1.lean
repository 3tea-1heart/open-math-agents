import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1

open OMA.S_opg_hamiltonian_cycles_in_line_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → IsLineGraph G → IsKConnected G 4 →
    9 ≤ Fintype.card V →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, (G.neighborSet v).ncard = 4) →
    (∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V) →
    G.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → IsLineGraph G → IsKConnected G 4 →
    9 ≤ Fintype.card V →
    (∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
      a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c) →
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    (∃ v : V, (G.neighborSet v).ncard = 4) →
    (∃ v : V, 2 * (G.neighborSet v).ncard < Fintype.card V) →
    G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2.H1 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R2_H1_R1
