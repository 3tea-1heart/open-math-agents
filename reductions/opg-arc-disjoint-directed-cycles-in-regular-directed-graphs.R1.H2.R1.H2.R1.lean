import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1_H2_R1

open Finset
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V, (k+1).choose 2 < (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card)) →
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∃ u v, G.Adj u v ∧ ¬ G.Adj v u) →
    (∃ u v, G.Adj u v ∧ G.Adj v u) →
    (∀ e : Fin (Fintype.card V) ≃ V, (k+1).choose 2 < (∑ v, (univ.filter (fun u => v < u ∧ G.Adj ((e) u) ((e) v))).card)) →
    ∃ (len : Fin ((k+1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R1_H2_R1_H2_R1
