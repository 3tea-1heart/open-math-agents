import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1_H2_R1

open SimpleGraph OMA.S_opg_intersecting_two_perfect_matchings

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
        (¬ ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ M₁.edgeSet ∩ M₂.edgeSet = ∅) →
          ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧
            ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
      ∀ M₁ : G.Subgraph, M₁.IsPerfectMatching →
        (¬ ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧ M₁.edgeSet ∩ M₂.edgeSet = ∅) →
          ∃ M₂ : G.Subgraph, M₂.IsPerfectMatching ∧
            ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

theorem main : H1 → H2 → OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_intersecting_two_perfect_matchings_R1_H2_R1_H2_R1
