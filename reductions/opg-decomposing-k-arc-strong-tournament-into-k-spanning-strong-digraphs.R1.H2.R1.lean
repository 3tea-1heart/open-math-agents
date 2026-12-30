import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H2_R1

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), Fintype.card V ≤ 10 → 3 ≤ k → IsTournament G →
    IsKArcStrong G k →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V) (k : ℕ), 10 < Fintype.card V → 3 ≤ k → IsTournament G →
    IsKArcStrong G k →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

theorem main : H1 → H2 → OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1.H2 := by
  intro h1 h2 V _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H2_R1
