import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1_H1_R1

open OMA.S_opg_odd_cycle_transversal_in_triangle_free_graphs
open OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3
open OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.CliqueFree 3 → ¬ G.Colorable 2 → G.Colorable 3 →
    6 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    5 * Nat.card {p : V × V // G.Adj p.1 p.2} < 2 * (Fintype.card V) ^ 2 →
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → 5 * A.card < 3 * Fintype.card V) →
    (∀ u : V, 5 * Nat.card {w : V // G.Adj u w} < 3 * Fintype.card V) →
    50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3 <
      25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.CliqueFree 3 → ¬ G.Colorable 2 → G.Colorable 3 →
    6 * (Fintype.card V) ^ 2 < 25 * Nat.card {p : V × V // G.Adj p.1 p.2} →
    5 * Nat.card {p : V × V // G.Adj p.1 p.2} < 2 * (Fintype.card V) ^ 2 →
    (∀ A : Finset V, (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) → 5 * A.card < 3 * Fintype.card V) →
    (∀ u : V, 5 * Nat.card {w : V // G.Adj u w} < 3 * Fintype.card V) →
    50 * ∑ v : V, (Nat.card {w : V // G.Adj v w}) ^ 2 + 2 * (Fintype.card V) ^ 3 <
      25 * Fintype.card V * Nat.card {p : V × V // G.Adj p.1 p.2} →
      ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
        ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
          c.IsCycle → Even c.length

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R3_H2_R1_H2_R1_H1_R1
