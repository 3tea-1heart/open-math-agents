import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H1_R1

open OMA.S_opg_partitioning_planar_digraphs
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), Fintype.card V ≤ 10 → IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V, S.Nonempty →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), 10 < Fintype.card V → IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V, S.Nonempty →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

theorem main : H1 → H2 → OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H1_R1
