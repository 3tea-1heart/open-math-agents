import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1

/-!
Split H1 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices
open SimpleGraph
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≤ 10 → IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (p : G.Walk a b),
      c.IsCycle ∧ b ∈ c.support ∧ p.IsPath ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a ∨ v = b) ∧
      Disjoint p.toSubgraph.spanningCoe c.toSubgraph.spanningCoe ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support)

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 10 < Nat.card V → IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (p : G.Walk a b),
      c.IsCycle ∧ b ∈ c.support ∧ p.IsPath ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a ∨ v = b) ∧
      Disjoint p.toSubgraph.spanningCoe c.toSubgraph.spanningCoe ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support)

theorem main : H1 → H2 → OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1_H1_R1
