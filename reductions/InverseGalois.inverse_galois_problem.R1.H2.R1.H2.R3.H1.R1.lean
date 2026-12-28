import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3

/-!
Split H1 by Nat.card D ≤ 100 vs 100 < Nat.card D.
-/

namespace OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H1_R1

open Polynomial IntermediateField

def H1 : Prop :=
  ∀ (D M : Type) [Group D] [Group M] [Finite D] [Finite M], Nat.card D ≤ 100 → (Nat.card D).Prime →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* M), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* RegularWreathProduct D M), Function.Surjective π

def H2 : Prop :=
  ∀ (D M : Type) [Group D] [Group M] [Finite D] [Finite M], 100 < Nat.card D → (Nat.card D).Prime →
    (∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (_ : FiniteDimensional ℚ K)
      (_ : IsGalois ℚ K) (π : Gal(K/ℚ) →* M), Function.Surjective π) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (π : Gal(L/ℚ) →* RegularWreathProduct D M), Function.Surjective π

theorem main : H1 → H2 → OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 D M _ _ _ _
  by_cases h : Nat.card D ≤ 100
  · exact h1 D M h
  · exact h2 D M (Nat.lt_of_not_ge h)

end OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R3_H1_R1
