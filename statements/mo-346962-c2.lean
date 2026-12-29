-- corrects: mo-346962
import Mathlib

/-!
# Symmetrization of pentadiagonal matrices by similarity

Source: https://mathoverflow.net/questions/346962
Credit: @yhay81

The source recalls that a real tridiagonal matrix with strictly positive products of opposite
off-diagonal entries is made symmetric by a diagonal similarity. It then asks three things about a
pentadiagonal matrix `T`: whether an invertible `P` exists with `P⁻¹ * T * P` symmetric, whether `P`
can possibly be taken lower bidiagonal, and whether similar conditions must hold for `T`.

The theorem answers them for real `n × n` matrices and real `P`, in three parts.

1. For every `n` and every pentadiagonal `T`, such a `P` exists if and only if the minimal
   polynomial of `T` is a product of distinct linear factors over the reals, that is, `T` is
   diagonalizable over the reals. (The comment by lcv already notes that some condition is needed,
   since the eigenvalues of `T` may be complex.)
2. The analogue of the tridiagonal condition is not sufficient: for every `n ≥ 3` there is a
   pentadiagonal `T` for which all products `T i j * T j i` with `|i - j| = 1` or `|i - j| = 2` are
   strictly positive and no such `P` exists.
3. Lower bidiagonal `P` are not enough: for every `n ≥ 3` there is a pentadiagonal `T` with the same
   strictly positive products for which some `P` exists, but no lower bidiagonal one.

The former edition is about one `2 × 2` rotation matrix. It does not satisfy the positivity
condition of the source, and it says nothing about conditions on `T` or about bidiagonal `P`.

Conventions: indices are in `Fin n`, `P` is invertible when its determinant is a unit, and nothing
is required of the symmetric matrix `P⁻¹ * T * P` beyond symmetry. In parts 2 and 3 the sizes
`n ≤ 2` are left out because there the second off-diagonals are empty.
-/

namespace OMA.S_mo_346962_c2

/-- `T` is pentadiagonal: entries more than two places away from the diagonal vanish. -/
def Pentadiagonal {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 2 < j → T i j = 0 ∧ T j i = 0

/-- Opposite entries on the first and second off-diagonals have strictly positive products. -/
def PositiveProducts {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i < j → (j : ℕ) ≤ i + 2 → 0 < T i j * T j i

/-- `P` is lower bidiagonal: only the diagonal and the first subdiagonal may be nonzero. -/
def LowerBidiagonal {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 → P i j = 0

/-- `P` is invertible and the similarity by `P` makes `T` symmetric. -/
def Symmetrizes {n : ℕ} (P T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧ (P⁻¹ * T * P).IsSymm

theorem main :
    (∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℝ), Pentadiagonal T →
      ((∃ P, Symmetrizes P T) ↔ (minpoly ℝ T).Splits ∧ Squarefree (minpoly ℝ T))) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Pentadiagonal T ∧ PositiveProducts T ∧ ¬ ∃ P, Symmetrizes P T) ∧
    (∀ n : ℕ, 3 ≤ n → ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Pentadiagonal T ∧ PositiveProducts T ∧ (∃ P, Symmetrizes P T) ∧
        ¬ ∃ P, LowerBidiagonal P ∧ Symmetrizes P T) := by
  sorry

end OMA.S_mo_346962_c2
