import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1_H1_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.maxDegree = 3 →
    ¬ EdgeColorable G 3 →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3) →
    (∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v) →
    (∃ u v : V, G.Adj u v ∧ G.degree u < 3) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = 3) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = 4 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u, v) ∧ a ∈ L s(u, w)) →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∀ M : Finset (Sym2 V), M.Nonempty → M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) →
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) →
          3 ≤ ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.maxDegree = 3 →
    ¬ EdgeColorable G 3 →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3) →
    (∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v) →
    (∃ u v : V, G.Adj u v ∧ G.degree u < 3) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = 3) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = 4 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u, v) ∧ a ∈ L s(u, w)) →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∀ M : Finset (Sym2 V), M.Nonempty → M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) →
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) →
          3 ≤ ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1_H1_R1
