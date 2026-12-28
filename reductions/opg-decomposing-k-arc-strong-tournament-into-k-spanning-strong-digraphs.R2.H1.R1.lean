import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H1_R1

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), Fintype.card V ≤ 10 → 1 ≤ k → IsTournament G → IsKArcStrong G k → Fintype.card V ≤ 4*k+2 →
    (∀ v : V, ∃ u : V,
      (G.Adj u v ∧ (Finset.univ.filter (G.Adj u)).card = k) ∨
      (G.Adj v u ∧ (Finset.univ.filter (fun x => G.Adj x u)).card = k)) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), 10 < Fintype.card V → 1 ≤ k → IsTournament G → IsKArcStrong G k → Fintype.card V ≤ 4*k+2 →
    (∀ v : V, ∃ u : V,
      (G.Adj u v ∧ (Finset.univ.filter (G.Adj u)).card = k) ∨
      (G.Adj v u ∧ (Finset.univ.filter (fun x => G.Adj x u)).card = k)) →
    ∃ col : V → V → Fin k, ∀ i : Fin k,
      IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

theorem main : H1 → H2 → OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2.H1 := by
  intro h1 h2 V _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R2_H1_R1
