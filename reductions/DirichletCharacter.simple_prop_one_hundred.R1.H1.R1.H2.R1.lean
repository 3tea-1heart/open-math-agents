import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1
import Mathlib

/-!
# Parity Splitting (Even vs. Odd Primitive Characters) for Upper Quarter-Strip GRH

Refines `DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H2` by separating the Riemann zeta
quarter-strip nonvanishing (`H1`) from primitive Dirichlet characters of conductor `M ≥ 3`, and
unconditionally proving that every Dirichlet character `χ : DirichletCharacter ℂ M` satisfies
`χ (-1) = 1 ∨ χ (-1) = -1` (since `(-1)^2 = 1` in `ZMod M`), splitting conductor `M ≥ 3` into
even primitive characters (`H2`) and odd primitive characters (`H3`).
-/

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1

private lemma char_neg_one_eq_one_or_neg_one {M : ℕ} (χ : DirichletCharacter ℂ M) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have hsq : χ (-1) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    simp
  exact sq_eq_one_iff.mp hsq

/-- Upper right quarter-strip nonvanishing for `riemannZeta`. -/
def H1 : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

/-- Upper right quarter-strip nonvanishing for even primitive Dirichlet characters (`M ≥ 3`, `χ (-1) = 1`). -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    χ (-1) = 1 →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0

/-- Upper right quarter-strip nonvanishing for odd primitive Dirichlet characters (`M ≥ 3`, `χ (-1) = -1`). -/
def H3 : Prop :=
  ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    χ (-1) = -1 →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1.H2 := by
  intro h1 h2 h3
  refine ⟨h1, fun M _ hM3 χ hprim s hs1 hs2 hs3 => ?_⟩
  rcases char_neg_one_eq_one_or_neg_one χ with heven | hodd
  · exact h2 M hM3 χ hprim heven s hs1 hs2 hs3
  · exact h3 M hM3 χ hprim hodd s hs1 hs2 hs3

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1
