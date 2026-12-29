import OMAReductions.R_wp_orchard_planting_problem_R2_H2_R1

/-!
Split H2 at P.card = 10.
-/

namespace OMA.R_wp_orchard_planting_problem_R2_H2_R1_H2_R1

open OMA.S_wp_orchard_planting_problem

def H1 : Prop :=
  ∀ P : Finset Plane, P.card ≤ 10 → 20 ≤ P.card →
    ¬ Collinear ℝ (P : Set Plane) →
    threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

def H2 : Prop :=
  ∀ P : Finset Plane, 10 < P.card → 20 ≤ P.card →
    ¬ Collinear ℝ (P : Set Plane) →
    threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

theorem main : H1 → H2 → OMA.R_wp_orchard_planting_problem_R2_H2_R1.H2 := by
  intro h1 h2 P
  by_cases h : P.card ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_wp_orchard_planting_problem_R2_H2_R1_H2_R1
