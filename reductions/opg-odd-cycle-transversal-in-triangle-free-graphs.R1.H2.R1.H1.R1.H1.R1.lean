import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 →
    (G.edgeSet.ncard : ℝ) ≤ 1243*(Fintype.card V : ℝ)^2/10000 →
    (¬ G.Colorable 3 ∨ 3*(Fintype.card V : ℝ)^2/25 < (G.edgeSet.ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 →
    (G.edgeSet.ncard : ℝ) ≤ 1243*(Fintype.card V : ℝ)^2/10000 →
    (¬ G.Colorable 3 ∨ 3*(Fintype.card V : ℝ)^2/25 < (G.edgeSet.ncard : ℝ)) →
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ)^2/25 ∧
      ∀ (v : V) (w : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        w.IsCycle → Even w.length

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H1_R1_H1_R1
