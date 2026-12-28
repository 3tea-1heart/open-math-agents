import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H2_R1

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → G.Connected →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      p₁.length + 1 < Fintype.card V →
      Fintype.card V < 2 * (p₁.length + 1) →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → G.Connected →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      p₁.length + 1 < Fintype.card V →
      Fintype.card V < 2 * (p₁.length + 1) →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

theorem main : H1 → H2 → OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H2_R1
