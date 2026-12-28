import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1_H2_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    4 ≤ orderedNonEdges G →
    2 * Fintype.card V < orderedNonEdges G →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj], 10 < Fintype.card V → (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    4 ≤ orderedNonEdges G →
    2 * Fintype.card V < orderedNonEdges G →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1_H2_R1_H2_R1
