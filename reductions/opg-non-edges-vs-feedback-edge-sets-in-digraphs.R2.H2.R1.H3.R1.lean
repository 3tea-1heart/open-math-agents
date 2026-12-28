import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1_H3_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
      ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
        z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z) →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∀ (x : V) (w : ((G.toSimpleGraphInclusive)ᶜ).Walk x x), Odd w.length →
    (∀ order : V ≃ Fin (Fintype.card V), ∃ u v w,
      @sbtw _ (LT.toSBtw _) (order u) (order v) (order w) ∧
      G.Adj u w ∧ ¬ (G.Adj u v ∧ G.Adj v w)) →
    ∃ r : V → ℕ,
      4 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).card ≤
        orderedNonEdges G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj], 10 < Fintype.card V → (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    (∃ (m : ℕ) (c : Fin m → V), IsDirectedCycle G c) →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ¬ G.Adj v u →
      ∃ z t, G.Adj u z ∧ G.Adj z v ∧ G.Adj v t ∧ G.Adj t u ∧
        z ≠ t ∧ ¬ G.Adj z t ∧ ¬ G.Adj t z) →
    orderedNonEdges G < 2 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card →
    ∀ (x : V) (w : ((G.toSimpleGraphInclusive)ᶜ).Walk x x), Odd w.length →
    (∀ order : V ≃ Fin (Fintype.card V), ∃ u v w,
      @sbtw _ (LT.toSBtw _) (order u) (order v) (order w) ∧
      G.Adj u w ∧ ¬ (G.Adj u v ∧ G.Adj v w)) →
    ∃ r : V → ℕ,
      4 * (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ r p.2 ≤ r p.1)).card ≤
        orderedNonEdges G

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1.H3 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1_H3_R1
