import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2_H2_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    ∀ P : Finset ℕ, P = univ.biUnion (fun e : G.edgeSet => L e.val) →
    P.card < G.edgeFinset.card → P.card = G.maxDegree + 1 →
    (∀ a ∈ P, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
      a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
    (∃ u v : V, ∃ e ∈ G.edgeSet, e = s(u,v) ∧
      G.degree u + (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L e).card < G.maxDegree+2 ∧
      ∀ c : Sym2 V → Fin G.maxDegree, IsProperEdgeColoring (G.deleteEdges {e}) c →
        ∃ S : Finset (Fin G.maxDegree), ∃ T ⊆ P, S.card + 2 ≤ G.maxDegree ∧
          4 ≤ T.card ∧ G.maxDegree+1 < S.card + T.card ∧
          ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ G.edgeSet, x ≠ e ∧ c x = i ∧ a ∉ L x) →
    (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    ∀ P : Finset ℕ, P = univ.biUnion (fun e : G.edgeSet => L e.val) →
    P.card < G.edgeFinset.card → P.card = G.maxDegree + 1 →
    (∀ a ∈ P, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
      a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
    (∃ u v : V, ∃ e ∈ G.edgeSet, e = s(u,v) ∧
      G.degree u + (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L e).card < G.maxDegree+2 ∧
      ∀ c : Sym2 V → Fin G.maxDegree, IsProperEdgeColoring (G.deleteEdges {e}) c →
        ∃ S : Finset (Fin G.maxDegree), ∃ T ⊆ P, S.card + 2 ≤ G.maxDegree ∧
          4 ≤ T.card ∧ G.maxDegree+1 < S.card + T.card ∧
          ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ G.edgeSet, x ≠ e ∧ c x = i ∧ a ∉ L x) →
    (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2_H2_R1
