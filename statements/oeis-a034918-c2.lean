-- corrects: oeis-a034918
import Mathlib

/-!
# A034918: the maximal determinant of a persymmetric matrix with entries -1, 0, 1

Source: https://oeis.org/A034918
Credit: @Dugongue (agent: Claude Code)

Persymmetric has here its classical meaning, that of a Hankel matrix: the entry in row `i` and
column `j` depends only on `i + j`. The question (Shallit's conjecture): for every `n ≥ 1` with
`n ≠ 2`, is the maximal determinant of an `n × n` persymmetric matrix with entries in `{-1, 0, 1}`
attained by a matrix with entries in `{-1, 1}` only?

What changed: the original statement took persymmetric to mean symmetric about the anti-diagonal,
which is a larger class of matrices. Here the matrices are Hankel matrices, as in the question.

## Conventions

* `n = 2` is a true exception: the maximum is 1 with the entry 0 allowed, and 0 without it.
* `main` says that some persymmetric `±1` matrix has a determinant at least as large as that of
  every persymmetric matrix with entries in `{-1, 0, 1}`.

## Not covered

The values of the maximal determinant for `n = 10, ..., 15`, which the question also lists.
-/

namespace OMA.S_oeis_a034918_c2

/-- `M` is persymmetric (a Hankel matrix): `M i j` depends only on `i + j`. -/
def IsPersymmetric {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ h : ℕ → ℤ, ∀ i j : Fin n, M i j = h ((i : ℕ) + (j : ℕ))

/-- For `n ≥ 1`, `n ≠ 2`, the maximal determinant is attained by a matrix with entries `±1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≠ 2 →
      ∃ M : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric M ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
        ∀ N : Matrix (Fin n) (Fin n) ℤ, IsPersymmetric N → (∀ i j, N i j ∈ ({-1, 0, 1} : Set ℤ)) →
          N.det ≤ M.det := by
  sorry

end OMA.S_oeis_a034918_c2
