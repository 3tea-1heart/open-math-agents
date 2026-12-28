import OMAReductions.R_arxiv_1908_05879_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_1908_05879

/-- The diameter bound for caterpillars in the sparse-packing case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    (∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = G.diam ∧
    (∃ x, x ∉ p.support) ∧
    ∀ x, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y) →
    (∀ (m : ℕ) (B : Fin m → Finset V),
    (∀ i, ∃ u v : V, u ≠ v ∧
      (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w) →
    Pairwise (fun i j => Disjoint (B i) (B j)) → m + 1 < G.diam) → ∀ W : Finset V, IsMResolving G W →
    ∃ U : Finset V, IsMResolving G U ∧ U.card + G.diam ≤ Fintype.card V + 1

/-- This step excludes all non-path caterpillars, for both parities and arbitrary
diameter and degree. Every diameter path in the remaining branched trees has
a vertex at distance at least two from it. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ¬ (∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = G.diam ∧
    (∃ x, x ∉ p.support) ∧
    ∀ x, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y) →
    2 ≤ {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard →
    (∀ (m : ℕ) (B : Fin m → Finset V),
    (∀ i, ∃ u v : V, u ≠ v ∧
      (B i).val.map (G.dist u) = (B i).val.map (G.dist v) ∧
      ∀ w : V, w ∉ B i → G.dist u w = G.dist v w) →
    Pairwise (fun i j => Disjoint (B i) (B j)) → m + 1 < G.diam) →
    ∀ W : Finset V, IsMResolving G W →
    (∀ w ∈ W, ∃ u v : V, u ≠ v ∧ G.dist u w ≠ G.dist v w ∧
      (W.erase w).val.map (G.dist u) = (W.erase w).val.map (G.dist v)) →
    W.card + G.diam ≤ Fintype.card V + 1 ∨
    ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card

theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G hT hbranch hsparse W hW hmin
  by_cases h : ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧ p.length = G.diam ∧
    (∃ x, x ∉ p.support) ∧
    ∀ x, x ∈ p.support ∨ ∃ y ∈ p.support, G.Adj x y
  · obtain ⟨U, hU, hb⟩ := h1 V G hT h hsparse W hW
    by_cases hle : W.card ≤ U.card
    · exact Or.inl (by omega)
    · exact Or.inr ⟨U, hU, by omega⟩
  · exact h2 V G hT h hbranch hsparse W hW hmin

end OMA.R_arxiv_1908_05879_R1_H2_R1_H2_R1_H2_R1
