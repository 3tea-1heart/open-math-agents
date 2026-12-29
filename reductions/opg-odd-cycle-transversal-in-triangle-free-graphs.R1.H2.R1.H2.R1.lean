import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 →
    13 * (Fintype.card V : ℝ) ^ 2 / 100 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) < (Fintype.card V : ℝ) ^ 2 / 5 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3 * (Fintype.card V : ℝ) / 5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 5) →
    (∀ v : V, (4 * (Fintype.card V : ℝ) - 2) / 25 < ((G.neighborSet v).ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 →
    13 * (Fintype.card V : ℝ) ^ 2 / 100 < (G.edgeSet.ncard : ℝ) →
    (G.edgeSet.ncard : ℝ) < (Fintype.card V : ℝ) ^ 2 / 5 →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → (I.card : ℝ) < 3 * (Fintype.card V : ℝ) / 5) →
    (∃ v : V, ((G.neighborSet v).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 5) →
    (∀ v : V, (4 * (Fintype.card V : ℝ) - 2) / 25 < ((G.neighborSet v).ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1
