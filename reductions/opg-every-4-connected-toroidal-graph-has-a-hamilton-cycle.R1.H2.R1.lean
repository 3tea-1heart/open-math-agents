import OMAReductions.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1_H2_R1

open SimpleGraph OMA.S_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → ¬ ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1))) ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
          ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
          ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
        ∀ u v, G.Adj u v ↔
          e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)) →
    IsKVertexConnected G 4 → IsToroidal G → G.IsHamiltonian

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → ¬ ((∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) ∨
      G.IndepSetFree 5 ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1))) ∨
      (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ ∃ e : V ≃ ZMod a × ZMod b,
        ∀ u v, G.Adj u v ↔
          ((e u).1 = (e v).1 ∧ ((e v).2 = (e u).2 + 1 ∨ (e u).2 = (e v).2 + 1)) ∨
          ((e u).2 = (e v).2 ∧ ((e v).1 = (e u).1 + 1 ∨ (e u).1 = (e v).1 + 1)) ∨
          ((e v).1 = (e u).1 + 1 ∧ (e v).2 = (e u).2 + 1) ∨
          ((e u).1 = (e v).1 + 1 ∧ (e u).2 = (e v).2 + 1)) ∨
      (∃ n : ℕ, 5 ≤ n ∧ ∃ e : V ≃ ZMod n,
        ∀ u v, G.Adj u v ↔
          e v = e u + 1 ∨ e u = e v + 1 ∨ e v = e u + 2 ∨ e u = e v + 2)) →
    IsKVertexConnected G 4 → IsToroidal G → G.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1.H2 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_every_4_connected_toroidal_graph_has_a_hamilton_cycle_R1_H2_R1
