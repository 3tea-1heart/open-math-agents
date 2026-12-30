import OMAReductions.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3_H2_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W), Fintype.card V ≤ 10 → 2 ≤ dominationNumber G → 2 ≤ dominationNumber H →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W), 10 < Fintype.card V → 2 ≤ dominationNumber G → 2 ≤ dominationNumber H →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

theorem main : H1 → H2 → OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3.H2 := by
  intro h1 h2 V W _ _ G H
  by_cases h : Fintype.card V ≤ 10
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R3_H2_R1
