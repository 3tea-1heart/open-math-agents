import OMAStatements.S_mo_495145

-- Reduction mo-495145.R1 of Lower bounds on positive $\sin$-polynomials
-- Credit: @adavidzh

namespace OMA.R_mo_495145_R1
open OMA.S_mo_495145

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), n % 2 = 0 → (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
      ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r : ℕ, 0 < g r) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), 1 / (g (Nat.floor ‖x‖) : ℝ) < sineEval p x

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), n % 2 ≠ 0 → (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
      ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r : ℕ, 0 < g r) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), 1 / (g (Nat.floor ‖x‖) : ℝ) < sineEval p x

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_495145.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n p
  by_cases hc : n % 2 = 0
  · exact @h1 n p hc
  · exact @h2 n p hc

end OMA.R_mo_495145_R1
