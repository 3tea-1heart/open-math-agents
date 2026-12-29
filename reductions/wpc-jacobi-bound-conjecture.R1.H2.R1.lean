import OMAReductions.R_wpc_jacobi_bound_conjecture_R1

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_wpc_jacobi_bound_conjecture_R1_H2_R1

open OMA.S_wpc_jacobi_bound_conjecture MvPolynomial

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)), Finite K → IsComponent δ U P →
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0 →
    ¬ (n = 0 ∨ n = 1 ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) ∨
      (∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
        ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
          (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
          pderiv (τ i, m i) (U (σ i)) ∉ P)) →
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)), ¬ Finite K → IsComponent δ U P →
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0 →
    ¬ (n = 0 ∨ n = 1 ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) ∨
      (∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
        ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
          (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
          pderiv (τ i, m i) (U (σ i)) ∉ P)) →
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal)

theorem main : H1 → H2 → OMA.R_wpc_jacobi_bound_conjecture_R1.H2 := by
  intro h1 h2 K _ _ δ n U P
  by_cases h : Finite K
  · exact h1 K δ n U P h
  · exact h2 K δ n U P (h)

end OMA.R_wpc_jacobi_bound_conjecture_R1_H2_R1
