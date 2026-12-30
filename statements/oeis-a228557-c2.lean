-- corrects: oeis-a228557
import Mathlib

/-!
# OEIS A228557: determinants of prime pair indicator matrices

Source: https://oeis.org/A228557
Credit: Sudharsan Rajendiran

For a positive even `d`, let `D(d,n)` be the determinant of the n X n matrix whose (i,j)-entry is 1
or 0 according as i + j and i + j + d are both prime or not. A228557(n) is `D(2,n)`. The question
(general conjecture of Zhi-Wei Sun): for every positive even `d`, is `D(d,2n)` nonzero for all
sufficiently large `n`?

What changed: the original statement was the case `d = 2` only. The page asks for the general
conjecture, which implies de Polignac's conjecture for every `d`.

For odd `n` the determinant is 0.

Conventions: rows and columns are indexed by i, j in 1..n, encoded as `Fin n` with value
`i.val + 1`; the determinant is taken over ℤ. The bound `N` may depend on `d`.
-/

namespace OMA.S_oeis_a228557_c2

/-- The n X n matrix with (i,j)-entry 1 if i + j and i + j + d are both prime, else 0
(indices i, j in 1..n). -/
def M (d n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if ((i.val + 1) + (j.val + 1)).Prime ∧ ((i.val + 1) + (j.val + 1) + d).Prime
    then 1 else 0

/-- `D(d,n)`: the determinant of `M d n`. -/
noncomputable def D (d n : ℕ) : ℤ := (M d n).det

theorem main : ∀ d : ℕ, 0 < d → Even d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → D d (2 * n) ≠ 0 := by
  sorry

end OMA.S_oeis_a228557_c2
