import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1

/-!
Split H2 by Finite R vs ¬ Finite R.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1_H2_R1

open CategoryTheory TensorProduct
open CategoryTheory.Limits CategoryTheory.MonoidalCategory IsLocalRing

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime], Finite R → (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) →
    ∀ (b : Bool) (N C : Type)
      [AddCommGroup N] [Module R N] [Module.Finite R N]
      [AddCommGroup C] [Module R C] [Module.Finite R C],
    (∀ x ∈ Q, ∀ m : N, x • m = 0) → (∀ x ∈ P, ∀ m : C, x • m = 0) → (∃ x ∉ P, ∀ c : C, x • c = 0) →
    (if b then Module.intersectionMultiplicity R N C
        else Module.intersectionMultiplicity R C N) = 0

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime], ¬ Finite R → (IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Q)) ∧
    ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R) →
    ∀ (b : Bool) (N C : Type)
      [AddCommGroup N] [Module R N] [Module.Finite R N]
      [AddCommGroup C] [Module R C] [Module.Finite R C],
    (∀ x ∈ Q, ∀ m : N, x • m = 0) → (∀ x ∈ P, ∀ m : C, x • m = 0) → (∃ x ∉ P, ∀ c : C, x • c = 0) →
    (if b then Module.intersectionMultiplicity R N C
        else Module.intersectionMultiplicity R C N) = 0

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1.H2 := by
  intro h1 h2 R _ _ P Q _ _
  by_cases h : Finite R
  · exact h1 R P Q h
  · exact h2 R P Q (h)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_quotient_R1_H2_R1
