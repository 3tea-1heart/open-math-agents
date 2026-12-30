import OMAReductions.R_wp_finite_lattice_representation_problem_R2

/-!
Split H1 by Nat.card L ≤ 10 vs 10 < Nat.card L.
-/

namespace OMA.R_wp_finite_lattice_representation_problem_R2_H1_R1

open OMA.S_wp_finite_lattice_representation_problem

def H1 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L], Nat.card L ≤ 10 → ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (L ≃o Set.Ici H)

def H2 : Prop :=
  ∀ (L : Type) [Lattice L] [Finite L] [Nonempty L], 10 < Nat.card L → ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (L ≃o Set.Ici H)

theorem main : H1 → H2 → OMA.R_wp_finite_lattice_representation_problem_R2.H1 := by
  intro h1 h2 L _ _ _
  by_cases h : Nat.card L ≤ 10
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_wp_finite_lattice_representation_problem_R2_H1_R1
