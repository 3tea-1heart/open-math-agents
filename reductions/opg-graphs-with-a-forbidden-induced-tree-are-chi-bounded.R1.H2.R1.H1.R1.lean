import OMAReductions.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1

/-!
Split H1 at Fintype.card W = 10.
-/

namespace OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), Fintype.card W ≤ 10 → T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), 10 < Fintype.card W → T.IsTree → 5 ≤ Fintype.card W →
    ¬ (∃ c : W, ∀ w : W, w ≠ c → T.Adj c w) →
    (∃ a b : W, T.Adj a b ∧ ∀ w : W, w = a ∨ w = b ∨ T.Adj a w ∨ T.Adj b w) →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ T.IsIndContained G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

theorem main : H1 → H2 → OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1.H1 := by
  intro h1 h2 W _ T
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W T h
  · exact h2 W T (Nat.lt_of_not_ge h)

end OMA.R_opg_graphs_with_a_forbidden_induced_tree_are_chi_bounded_R1_H2_R1_H1_R1
