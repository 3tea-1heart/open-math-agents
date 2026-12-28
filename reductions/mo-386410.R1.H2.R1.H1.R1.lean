import OMAReductions.R_mo_386410_R1_H2_R1

/-!
Split H1 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_mo_386410_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K] [Algebra k K], Finite k → ∀ p q : MvPolynomial (Fin 2) k,
      IsUnit (MvPolynomial.map (algebraMap k K) (OMA.S_mo_386410.jacobianDet p q)) →
      Algebra.adjoin K
        ({MvPolynomial.map (algebraMap k K) p, MvPolynomial.map (algebraMap k K) q} :
          Set (MvPolynomial (Fin 2) K)) = ⊤

def H2 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K] [Algebra k K], ¬ Finite k → ∀ p q : MvPolynomial (Fin 2) k,
      IsUnit (MvPolynomial.map (algebraMap k K) (OMA.S_mo_386410.jacobianDet p q)) →
      Algebra.adjoin K
        ({MvPolynomial.map (algebraMap k K) p, MvPolynomial.map (algebraMap k K) q} :
          Set (MvPolynomial (Fin 2) K)) = ⊤

theorem main : H1 → H2 → OMA.R_mo_386410_R1_H2_R1.H1 := by
  intro h1 h2 k K _ _ _ _ _
  by_cases h : Finite k
  · exact h1 k K h
  · exact h2 k K (h)

end OMA.R_mo_386410_R1_H2_R1_H1_R1
