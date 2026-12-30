import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 → ¬ G.Connected →
    (¬ ∃ A : Fin 3 → V → V → Bool,
      (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
      (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
        ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
      (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
      (∀ u v, A 0 u v = true → A 1 v u = true →
        A 2 u v = false → A 2 v u = false → False) ∧
      (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 → ¬ G.Connected →
    (¬ ∃ A : Fin 3 → V → V → Bool,
      (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
      (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
        ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
      (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
      (∀ u v, A 0 u v = true → A 1 v u = true →
        A 2 u v = false → A 2 v u = false → False) ∧
      (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 → OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2_H2_R1
