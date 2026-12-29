import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W), Fintype.card V ≤ 10 → 4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G + 1 ≤ Fintype.card V → dominationNumber H + 1 ≤ Fintype.card W →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    (¬ ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
        (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v))) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W), 10 < Fintype.card V → 4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G + 1 ≤ Fintype.card V → dominationNumber H + 1 ≤ Fintype.card W →
    (¬ ∃ P : Finset V, P.card = dominationNumber G ∧
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, (v = p₁ ∨ G.Adj v p₁) → ¬ (v = p₂ ∨ G.Adj v p₂)) →
    (¬ ∃ Q : Finset W, Q.card = dominationNumber H ∧
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ w : W, (w = q₁ ∨ H.Adj w q₁) → ¬ (w = q₂ ∨ H.Adj w q₂)) →
    (¬ ((∃ c : V → Fin (dominationNumber G), ∀ u v : V, u ≠ v → c u = c v → G.Adj u v) ∨
        (∃ c : W → Fin (dominationNumber H), ∀ u v : W, u ≠ v → c u = c v → H.Adj u v))) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 → OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V W _ _ G H
  by_cases h : Fintype.card V ≤ 10
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1_H2_R1_H2_R1_H2_R1
