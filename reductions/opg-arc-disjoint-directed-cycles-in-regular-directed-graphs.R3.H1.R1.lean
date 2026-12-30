import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1

open Finset Function OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    0 < k →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    0 < k →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, a = b ∨ G.Adj a b) →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3.H1 := by
  intro h1 h2 V _ _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1
