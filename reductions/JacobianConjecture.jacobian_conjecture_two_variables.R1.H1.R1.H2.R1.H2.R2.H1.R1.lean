import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2

/-!
Split H1 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1

open MvPolynomial RegularFunction

def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (F : RegularFunction K (Fin 2) (Fin 2)), Finite K → (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
    (∀ i j : Fin 2, MvPolynomial.constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    Function.Injective (fun a : Fin 2 → K => F.aeval a)

def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (F : RegularFunction K (Fin 2) (Fin 2)), ¬ Finite K → (∀ i : Fin 2, MvPolynomial.constantCoeff (F i) = 0) →
    F.Jacobian.det = 1 →
    (∀ i j : Fin 2, MvPolynomial.constantCoeff (F.Jacobian i j) = if i = j then 1 else 0) →
    Function.Injective (fun a : Fin 2 → K => F.aeval a)

theorem main : H1 → H2 → OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 K _ _ _ F
  by_cases h : Finite K
  · exact h1 F h
  · exact h2 F (h)

end OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1
