import OMAReductions.R_DirichletCharacter_simple_prop_lt_R2
import Mathlib

/-!
# Separation of `riemannZeta` (`M = 1`) and Even vs. Odd Primitive Characters for Simple-Zero Proportion

Refines `DirichletCharacter.simple_prop_lt.R2.H2` by proving unconditionally:
1. For `M = 1`, `DirichletCharacter.LFunction χ = riemannZeta`, isolating the Riemann zeta
   simple-zero proportion (`H1`).
2. Every Dirichlet character `χ : DirichletCharacter ℂ M` satisfies `χ (-1) = 1 ∨ χ (-1) = -1`
   (from `(-1)^2 = 1`), splitting primitive characters of conductor `M ≥ 2` into even characters
   (`χ (-1) = 1`, `H2`) and odd characters (`χ (-1) = -1`, `H3`).
-/

open ZetaZeros

namespace OMA.R_DirichletCharacter_simple_prop_lt_R2_H2_R1

private lemma char_neg_one_eq_one_or_neg_one {M : ℕ} (χ : DirichletCharacter ℂ M) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    simp
  exact sq_eq_one_iff.mp hsq

/-- Simple-zero proportion above `2 - montgomeryTaylorConst⁻¹` for `riemannZeta` (`M = 1`). -/
def H1 : Prop :=
  ∃ a b : ℕ, 0 < b ∧ 2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
    ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
      j * a * N riemannZeta T (2 * T) ≤
        j * b * Ns riemannZeta T (2 * T) + b * N riemannZeta T (2 * T)

/-- Simple-zero proportion for even primitive Dirichlet characters (`2 ≤ M`, `χ (-1) = 1`). -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ (-1) = 1 →
    ∃ a b : ℕ, 0 < b ∧ 2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
          j * b * Ns (DirichletCharacter.LFunction χ) T (2 * T) +
            b * N (DirichletCharacter.LFunction χ) T (2 * T)

/-- Simple-zero proportion for odd primitive Dirichlet characters (`2 ≤ M`, `χ (-1) = -1`). -/
def H3 : Prop :=
  ∀ (M : ℕ) [NeZero M], 2 ≤ M → ∀ (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
    χ (-1) = -1 →
    ∃ a b : ℕ, 0 < b ∧ 2 - montgomeryTaylorConst⁻¹ < (a : ℝ) / b ∧
      ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀,
        j * a * N (DirichletCharacter.LFunction χ) T (2 * T) ≤
          j * b * Ns (DirichletCharacter.LFunction χ) T (2 * T) +
            b * N (DirichletCharacter.LFunction χ) T (2 * T)

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_simple_prop_lt_R2.H2 := by
  intro h1 h2 h3 M hneM χ hprim
  have hM0 : M ≠ 0 := hneM.out
  by_cases hM1 : M = 1
  · subst hM1
    have hfun : DirichletCharacter.LFunction χ = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq (χ := χ)
    rw [hfun]
    exact h1
  · rcases char_neg_one_eq_one_or_neg_one χ with heven | hodd
    · exact h2 M (by omega) χ hprim heven
    · exact h3 M (by omega) χ hprim hodd

end OMA.R_DirichletCharacter_simple_prop_lt_R2_H2_R1
