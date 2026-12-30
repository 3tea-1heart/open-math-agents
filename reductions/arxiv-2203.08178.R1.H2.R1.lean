import OMAReductions.R_arxiv_2203_08178_R1

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_arxiv_2203_08178_R1_H2_R1

def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k), Finite k → Function.Surjective φ →
    (∀ i : Fin 3, (φ (MvPolynomial.X i)).natDegree ≠ 1 ∧ (φ (MvPolynomial.X i)).natDegree ≠ 2) →
    OMA.S_arxiv_2203_08178.Rectifiable φ

def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (φ : MvPolynomial (Fin 3) k →ₐ[k] Polynomial k), ¬ Finite k → Function.Surjective φ →
    (∀ i : Fin 3, (φ (MvPolynomial.X i)).natDegree ≠ 1 ∧ (φ (MvPolynomial.X i)).natDegree ≠ 2) →
    OMA.S_arxiv_2203_08178.Rectifiable φ

theorem main : H1 → H2 → OMA.R_arxiv_2203_08178_R1.H2 := by
  intro h1 h2 k _ _ _ φ
  by_cases h : Finite k
  · exact h1 k φ h
  · exact h2 k φ (h)

end OMA.R_arxiv_2203_08178_R1_H2_R1
