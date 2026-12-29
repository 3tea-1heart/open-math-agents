import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H2_R1

open Polynomial IntermediateField

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 100 → ¬ Group.IsSolvable G →
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ), InverseGalois.IsRealizable ℚ Γ ∧
      ∃ f : Γ →* G, Function.Surjective f

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], 100 < Nat.card G → ¬ Group.IsSolvable G →
    ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ), InverseGalois.IsRealizable ℚ Γ ∧
      ∃ f : Γ →* G, Function.Surjective f

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 G _ _
  by_cases h : Nat.card G ≤ 100
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R2_H2_R1
