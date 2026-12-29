import OMAStatements.S_wpc_exponential_closedness

-- Reduction wpc-exponential-closedness.R3 of Zilber's exponential-algebraic closedness conjecture
-- Credit: @adavidzh

namespace OMA.R_wpc_exponential_closedness_R3
open OMA.S_wpc_exponential_closedness

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (I : Ideal (PolyRing n)), n % 2 = 0 → I.IsPrime →
      (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
      IsAdditivelyFree I →
      IsMultiplicativelyFree I →
      IsRotund I →
      ∃ z : Fin n → ℂ,
        ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Ideal (PolyRing n)), n % 2 ≠ 0 → I.IsPrime →
      (∏ i : Fin n, MvPolynomial.X (Sum.inr i)) ∉ I →
      IsAdditivelyFree I →
      IsMultiplicativelyFree I →
      IsRotund I →
      ∃ z : Fin n → ℂ,
        ∀ p ∈ I, MvPolynomial.eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_exponential_closedness.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n I
  by_cases hc : n % 2 = 0
  · exact @h1 n I hc
  · exact @h2 n I hc

end OMA.R_wpc_exponential_closedness_R3
