import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → Fintype.card V ≤ 21 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        (¬ ∃ (K : SimpleGraph V) (decK : DecidableRel K.Adj),
            letI := decK
            K ≤ G ∧ (∀ e, e ∈ c.edges → e ∈ K.edgeSet) ∧
              ∃ e, e ∈ c.edges ∧ ∀ u, K.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → Fintype.card V ≤ 21 → G.IsRegularOfDegree 4 →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        (¬ ∃ (K : SimpleGraph V) (decK : DecidableRel K.Adj),
            letI := decK
            K ≤ G ∧ (∀ e, e ∈ c.edges → e ∈ K.edgeSet) ∧
              ∃ e, e ∈ c.edges ∧ ∀ u, K.degree u % 2 ≠ 1 → u ∈ e) →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1_H2_R1
