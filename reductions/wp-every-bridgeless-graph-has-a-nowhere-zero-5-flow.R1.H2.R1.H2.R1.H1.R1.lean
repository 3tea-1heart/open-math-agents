import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow
open OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
open OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1
open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 5 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (¬ ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)) →
    (∃ v : V, (G.neighborSet v).ncard ≤ 2) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → 5 ≤ Fintype.card V →
    (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    (∀ v : V, (G.neighborSet v).ncard ≠ 1) →
    (¬ ∃ H₁ H₂ : SimpleGraph V, H₁ ≤ G ∧ H₂ ≤ G ∧
      (∀ v : V, Even (H₁.neighborSet v).ncard) ∧
      (∀ v : V, Even (H₂.neighborSet v).ncard) ∧
      (∀ u v : V, G.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)) →
    (∃ v : V, (G.neighborSet v).ncard ≤ 2) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 → OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1_H2_R1_H1_R1
