import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3_H2_R1

open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs
open Classical in

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → 6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)) →
    ¬ G.CliqueFree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → 6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    (¬ ∃ c : Sym2 V → Fin 3, ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      c s(u, v) ≠ c s(u, w)) →
    ¬ G.CliqueFree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

theorem main : H1 → H2 → OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R3_H2_R1
