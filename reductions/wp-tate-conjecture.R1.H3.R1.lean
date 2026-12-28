import OMAReductions.R_wp_tate_conjecture_R1

/-!
Split H3 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_wp_tate_conjecture_R1_H3_R1

open AlgebraicGeometry CategoryTheory OMA.S_wp_tate_conjecture

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ), Finite K → letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    ringChar K ≠ 0 →
    Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, 2 ≤ i → tateInDegree f ℓ i

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
    (f : X ⟶ fieldSpec K) (N : ℕ), ¬ Finite K → letI : GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra
    ∀ (e : X ⟶ Proj (projectiveGrading K N)),
    ringChar K ≠ 0 →
    Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, 2 ≤ i → tateInDegree f ℓ i

theorem main : H1 → H2 → OMA.R_wp_tate_conjecture_R1.H3 := by
  intro h1 h2 K _ _ X _ f N
  by_cases h : Finite K
  · exact h1 K X f N h
  · exact h2 K X f N (h)

end OMA.R_wp_tate_conjecture_R1_H3_R1
