import OMAReductions.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1

/-!
Split H2 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices
open SimpleGraph
open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), Nat.card V ≤ 10 → IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (d : G.Walk b b) (p : G.Walk a b),
      c.IsCycle ∧ d.IsCycle ∧ p.IsPath ∧
      (∀ v, v ∈ c.support → v ∉ d.support) ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a) ∧
      (∀ v, v ∈ p.support → v ∈ d.support → v = b) ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support ∨ v ∈ d.support)

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 10 < Nat.card V → IsThrackle G →
    ∀ a b : V, a ≠ b → ¬ (∃ (c : G.Walk a a) (d : G.Walk b b) (p : G.Walk a b),
      c.IsCycle ∧ d.IsCycle ∧ p.IsPath ∧
      (∀ v, v ∈ c.support → v ∉ d.support) ∧
      (∀ v, v ∈ p.support → v ∈ c.support → v = a) ∧
      (∀ v, v ∈ p.support → v ∈ d.support → v = b) ∧
      G = p.toSubgraph.spanningCoe ⊔ c.toSubgraph.spanningCoe ⊔ d.toSubgraph.spanningCoe ∧
      ∀ v, v ∈ p.support ∨ v ∈ c.support ∨ v ∈ d.support)

theorem main : H1 → H2 → OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G
  by_cases h : Nat.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1_H2_R1_H2_R1_H2_R1
