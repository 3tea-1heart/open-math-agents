import OMAReductions.R_InverseGalois_inverse_galois_problem_R2

/-!
Split H1 at Nat.card S = 100.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R2_H1_R1

open InverseGalois IntermediateField

def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S ≤ 100 → ¬ IsMulCommutative S →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* S), Function.Surjective π

def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], 100 < Nat.card S → ¬ IsMulCommutative S →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : (L ≃ₐ[ℚ] L) →* S), Function.Surjective π

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R2.H1 := by
  intro h1 h2 S _ _ _
  by_cases h : Nat.card S ≤ 100
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R2_H1_R1
