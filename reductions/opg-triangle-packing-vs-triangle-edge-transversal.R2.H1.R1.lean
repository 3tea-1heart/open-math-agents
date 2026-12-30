import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), Fintype.card V ≤ 10 → G.CliqueFree 4 →
    (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 10 < Fintype.card V → G.CliqueFree 4 →
    (∀ P : Finset (Finset V), P.Nonempty → P.card ≤ 2 →
      (∀ t ∈ P, G.IsNClique 3 t) →
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) →
      ∀ X : Finset (Sym2 V), X.card ≤ 2 * P.card →
        ∃ u, (G.deleteEdges (X : Set (Sym2 V))).IsNClique 3 u ∧
          ∃ t ∈ P, 1 < (t ∩ u).card) →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2.H1 := by
  intro h1 h2 V _ _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R2_H1_R1
