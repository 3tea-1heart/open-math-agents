import OMAReductions.R_opg_double_critical_graph_conjecture_R1_H3_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1

open SimpleGraph Finset OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Fintype.card V ≤ 10 → 4 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = ↑(k+2) →
    (∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k) →
    (∀ x, k+4 ≤ (univ.filter (G.Adj x)).card) →
    (∀ x y, G.Adj x y → k ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card ∧
      ∀ z, z ≠ y → G.Adj x z → ¬ G.Adj y z →
        ∃ t, t ≠ y ∧ G.Adj x t ∧ ¬ G.Adj y t ∧ G.Adj z t) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 10 < Fintype.card V → 4 ≤ k →
    IsDoubleCritical G → G.chromaticNumber = ↑(k+2) →
    (∀ S : Finset V, G.IsClique (S : Set V) → S.card ≤ k) →
    (∀ x, k+4 ≤ (univ.filter (G.Adj x)).card) →
    (∀ x y, G.Adj x y → k ≤ ((univ.filter (G.Adj x)).filter (G.Adj y)).card ∧
      ∀ z, z ≠ y → G.Adj x z → ¬ G.Adj y z →
        ∃ t, t ≠ y ∧ G.Adj x t ∧ ¬ G.Adj y t ∧ G.Adj z t) → False

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2.H2 := by
  intro h1 h2 V _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1
