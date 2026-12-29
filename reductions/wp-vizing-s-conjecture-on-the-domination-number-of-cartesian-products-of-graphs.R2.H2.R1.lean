import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

/-- Complete-factor case `G = ⊤ ∨ H = ⊤`: `dominationNumber ⊤ ≤ 1`, vacuously discharging `4 ≤ dominationNumber`. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (G = ⊤ ∨ H = ⊤) →
    (∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card+1=dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) →
    (∀ v w : W, v ≠ w → ¬ H.Adj v w →
      ∃ D : Finset W, D.card+1=dominationNumber H ∧
        ((w ∈ D ∧ ∀ x : W, x≠v → x ∈ D ∨ ∃ d ∈ D, H.Adj x d) ∨
         (v ∈ D ∧ ∀ x : W, x≠w → x ∈ D ∨ ∃ d ∈ D, H.Adj x d))) →
    4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

/-- Non-complete critical factors `G ≠ ⊤ ∧ H ≠ ⊤` with domination number at least 4. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (G ≠ ⊤ ∧ H ≠ ⊤) →
    (∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ∃ D : Finset V, D.card+1=dominationNumber G ∧
        ((w ∈ D ∧ ∀ x : V, x≠v → x ∈ D ∨ ∃ d ∈ D, G.Adj x d) ∨
         (v ∈ D ∧ ∀ x : V, x≠w → x ∈ D ∨ ∃ d ∈ D, G.Adj x d))) →
    (∀ v w : W, v ≠ w → ¬ H.Adj v w →
      ∃ D : Finset W, D.card+1=dominationNumber H ∧
        ((w ∈ D ∧ ∀ x : W, x≠v → x ∈ D ∨ ∃ d ∈ D, H.Adj x d) ∨
         (v ∈ D ∧ ∀ x : W, x≠w → x ∈ D ∨ ∃ d ∈ D, H.Adj x d))) →
    4 ≤ dominationNumber G → 4 ≤ dominationNumber H →
    dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 → OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2.H2 := by
  classical
  intro h1 h2 V W _ _ G H hcritG hcritH h4G h4H
  by_cases htop : G = ⊤ ∨ H = ⊤
  · exact h1 G H htop hcritG hcritH h4G h4H
  · exact h2 G H (not_or.mp htop) hcritG hcritH h4G h4H

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R2_H2_R1
