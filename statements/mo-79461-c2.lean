-- corrects: mo-79461
import Mathlib

/-!
# Cones of matrices with the properties of the positive Hermitian matrices

Source: https://mathoverflow.net/questions/79461
Credit: @yhay81

The source lists four properties of the set `P` of positive Hermitian `n × n` complex matrices:
(i) closed under sum, (ii) closed under multiplication by positive scalars, (iii) all eigenvalues
of every element are nonnegative and not all are `0`, (iv) `P + -P + iP + -iP = M_n(ℂ)`.
It asks whether any other subset of `M_n(ℂ)` has these properties, except for `t P t⁻¹` with `t`
invertible. This is the only question of the source.

The former edition asked for a set with (i)-(iv) that is different from every `t P t⁻¹`. The set of
positive definite matrices, a subset of `P`, already meets that wording. Here the set `C` must
not even be contained in any `t P t⁻¹`. Such a `C` is in particular different from every
`t P t⁻¹`, and it is not obtained from one of them by leaving out elements.

The theorem says that for `n ≥ 1` such a set exists exactly when `n ≥ 2`.

Conventions: by the parenthesis in (iii), `P` is the set of nonzero positive semidefinite
matrices. The sums and multiples of sets in (iv) are elementwise. The empty case `n = 0` is left out.
-/

open scoped ComplexOrder Pointwise

namespace OMA.S_mo_79461_c2

/-- The set `P` of the source: nonzero positive semidefinite Hermitian matrices. -/
def P (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | A.PosSemidef ∧ A ≠ 0}

/-- The set `t P t⁻¹` for an invertible matrix `t`. -/
def conjP (n : ℕ) (t : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ B ∈ P n, A = t.val * B * t.inv}

/-- The properties (i)-(iv) of the source for a set `C` of matrices. -/
structure HasProperties {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  add_mem : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  smul_mem : ∀ r : ℝ, 0 < r → ∀ A ∈ C, (r : ℂ) • A ∈ C
  spectrum_nonneg : ∀ A ∈ C, (∀ z ∈ spectrum ℂ A, ∃ r : ℝ, 0 ≤ r ∧ z = r) ∧
    ∃ z ∈ spectrum ℂ A, z ≠ 0
  span : C + -C + Complex.I • C + -(Complex.I • C) = Set.univ

/-- For `n ≥ 1`, a set with (i)-(iv) that lies in no `t P t⁻¹` exists if and only if `n ≥ 2`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((∃ C : Set (Matrix (Fin n) (Fin n) ℂ), HasProperties C ∧
      ∀ t : (Matrix (Fin n) (Fin n) ℂ)ˣ, ¬ C ⊆ conjP n t) ↔ 2 ≤ n) := by
  sorry

end OMA.S_mo_79461_c2
