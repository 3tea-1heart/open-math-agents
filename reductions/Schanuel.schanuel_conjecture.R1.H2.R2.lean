import OMAReductions.R_Schanuel_schanuel_conjecture_R1

/-!
Splits `Schanuel.schanuel_conjecture.R1.H2` (`1 ≤ n`, separated `ℚ`-linearly independent tuples)
into three regimes:
- `H1`: `n = 1` (the classical Hermite-Lindemann transcendence theorem),
- `H2`: `n = 2` (two-variable Schanuel conjecture),
- `H3`: `3 ≤ n` (general multivariable Schanuel conjecture).
-/

open IntermediateField
open scoped Real Complex

namespace OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2

/-- One-variable case (`n = 1`, Hermite-Lindemann regime): for any `z : ℂ` with `1 ≤ ‖z‖`,
at least one of `z` or `exp z` is transcendental (hence `ℚ(z, exp z)` has an algebraically
independent element over `ℚ`). -/
def H1 : Prop :=
  ∀ w : Fin 1 → ℂ, LinearIndependent ℚ w → (∀ i : Fin 1, 1 ≤ ‖w i‖) →
    ∃ t : Fin 1 → ℂ,
      (∀ i : Fin 1, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

/-- Two-variable Schanuel conjecture (`n = 2`, separated `ℚ`-linearly independent pair). -/
def H2 : Prop :=
  ∀ w : Fin 2 → ℂ, LinearIndependent ℚ w →
    (∀ i : Fin 2, 1 ≤ ‖w i‖) → (∀ i j : Fin 2, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ∃ t : Fin 2 → ℂ,
      (∀ i : Fin 2, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

/-- General multivariable Schanuel conjecture (`3 ≤ n`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ), 3 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem main : H1 → H2 → H3 → OMA.R_Schanuel_schanuel_conjecture_R1.H2 := by
  intro h1 h2 h3 n w hn hlin hnorm hsep
  by_cases hn1 : n = 1
  · subst hn1
    exact h1 w hlin hnorm
  · by_cases hn2 : n = 2
    · subst hn2
      exact h2 w hlin hnorm hsep
    · exact h3 n w (by omega) hlin hnorm hsep

end OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2
