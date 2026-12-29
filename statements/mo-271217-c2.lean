-- corrects: mo-271217
import Mathlib

/-!
# Two determinants of falling factorials and the Vandermonde product, for every n

Source: https://mathoverflow.net/questions/271217
Credit: @yhay81

Write (x)_k = x(x-1)...(x-k+1). The source displays two evaluations, for i, j = 1..n,
  det[((x_i)_{2j-1} - (-x_i)_{2j-1}) / x_i] = 2^n prod_{i<j} (x_j^2 - x_i^2),
  det[((x_i)_{2j} - (-x_i)_{2j}) / x_i] = (-1)^n (2n)! prod_{i<j} (x_j^2 - x_i^2),
and asks whether there is a conceptual reason for them, namely why the Vandermonde determinant
stays almost unchanged under the change of basis from monomials to falling factorials.

The former edition states the two evaluations only for n = 1, 2, 3 and over the rationals.
Here n is arbitrary and the x_i are nonzero elements of an arbitrary field (the source divides by x_i).

`Conceptual reason` is not a formal notion. Besides the two evaluations, the statement contains a
base change from which they follow: each matrix is the Vandermonde matrix in the squares x_i^2 times an
upper triangular integer matrix that does not depend on the x_i, with diagonal entries 2 in the first
case and -(2j)(2j-1) in the second. This makes precise the reason given in the comments by
darij grinberg (the entries are polynomials of degree j-1 in x_i^2, and one computes their leading
coefficients) and fedja (adding linear combinations of previous rows, or columns, does not change the
determinant).

In Lean the indices start at 0, so the column j of the source is the column with index j-1 here.
-/

namespace OMA.S_mo_271217_c2

/-- The falling factorial `(x)_k = x (x - 1) ... (x - k + 1)`. -/
noncomputable def falling {K : Type*} [Field K] (x : K) (k : ℕ) : K :=
  (descPochhammer K k).eval x

/-- The matrix with entries `((x_i)_{2j-1} - (-x_i)_{2j-1}) / x_i`, `j = 1, ..., n`. -/
noncomputable def oddMatrix {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (falling (x i) (2 * (j : ℕ) + 1) - falling (-x i) (2 * (j : ℕ) + 1)) / x i

/-- The matrix with entries `((x_i)_{2j} - (-x_i)_{2j}) / x_i`, `j = 1, ..., n`. -/
noncomputable def evenMatrix {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (falling (x i) (2 * (j : ℕ) + 2) - falling (-x i) (2 * (j : ℕ) + 2)) / x i

theorem main : ∀ n : ℕ, ∃ A B : Matrix (Fin n) (Fin n) ℤ,
    (∀ l j : Fin n, j < l → A l j = 0 ∧ B l j = 0) ∧
    (∀ j : Fin n, A j j = 2 ∧ B j j = -((2 * (j : ℤ) + 2) * (2 * (j : ℤ) + 1))) ∧
    ∀ (K : Type*) [Field K] (x : Fin n → K), (∀ i, x i ≠ 0) →
      oddMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * A.map (Int.cast : ℤ → K) ∧
      evenMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * B.map (Int.cast : ℤ → K) ∧
      (oddMatrix x).det = 2 ^ n * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j ^ 2 - x i ^ 2) ∧
      (evenMatrix x).det =
        (-1) ^ n * ((2 * n).factorial : K) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j ^ 2 - x i ^ 2) := by
  sorry

end OMA.S_mo_271217_c2
