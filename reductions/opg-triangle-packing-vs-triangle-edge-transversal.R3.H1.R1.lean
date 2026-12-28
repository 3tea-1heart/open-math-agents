import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), Fintype.card V ≤ 10 → (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    (∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    (∀ P : Finset (Finset V), P.card = 3 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ T.card = k ∧
        (∀ t ∈ T, G.IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 10 < Fintype.card V → (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    (∀ (P : Finset (Finset V)) (D : Finset (Sym2 V)),
      (∀ t ∈ P, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ k ≤ T.card + (P.card + D.card - 1) / 2 ∧
        (∀ t ∈ T, (G.deleteEdges (D : Set (Sym2 V))).IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    (∀ P : Finset (Finset V), P.card = 3 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∃ T : Finset (Finset V), P ⊆ T ∧ T.card = k ∧
        (∀ t ∈ T, G.IsNClique 3 t) ∧
        (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3.H1 := by
  intro h1 h2 V _ _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R3_H1_R1
