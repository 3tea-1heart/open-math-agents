import OMAReductions.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1

open OMA.S_opg_partitioning_planar_digraphs
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), Fintype.card V ≤ 10 → IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V,
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → G.Adj x z →
      (∀ w ∈ S, G.Adj x w → w = y ∨ w = z) →
      (∀ w ∈ S, G.Adj w z → w = x ∨ w = y) →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ G.Adj y a ∧ G.Adj y b) ∧
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ G.Adj a y ∧ G.Adj b y)) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ c w = i}

variable {V : Type} {G : Digraph V} {S T : Set V} {v : V}
  {c d : V → Fin 2}

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), 10 < Fintype.card V → IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∀ S : Set V,
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj y z → G.Adj x z →
      (∀ w ∈ S, G.Adj x w → w = y ∨ w = z) →
      (∀ w ∈ S, G.Adj w z → w = x ∨ w = y) →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ G.Adj y a ∧ G.Adj y b) ∧
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ G.Adj a y ∧ G.Adj b y)) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {w | w ∈ S ∧ c w = i}

variable {V : Type} {G : Digraph V} {S T : Set V} {v : V}
  {c d : V → Fin 2}

theorem main : H1 → H2 → OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1_H1_R1_H2_R1
