-- corrects: oeis-a326405
import Mathlib

/-!
# A326405: the Minesweeper sequence on the antidiagonal grid

Source: https://oeis.org/A326405
Credit: Sudharsan Rajendiran

The positive integers are written on the grid `ℕ × ℕ` (row, column) starting with 1 in the top left
corner and continuing along ascending antidiagonals. If `n` is prime, `a(n) = -1`; otherwise `a(n)`
is the number of primes in the (up to 8) cells adjacent to the cell of `n`. The question: does
`a(n)` take the value 4 for infinitely many `n`?

What changed: the original statement joined this with a second conjecture, `a(n) < 5` for all `n`.
The question does not contain it. Here only the question is stated.

## Conventions

* The `k`-th entry (`k = 0, ..., d`) of the antidiagonal `d` is at row `k`, column `d - k`, and
  holds `d(d+1)/2 + k + 1`. All antidiagonals run in the same direction. Reflecting the grid does
  not change the sequence.
* The antidiagonal of `n ≥ 1` is the greatest `d` with `d(d+1)/2 < n`.
* Adjacent cells are those with row and column each differing by at most 1, without the cell itself.
  The natural subtraction in `r - 1` and `c - 1` only drops the cells outside the grid.

## Not covered

The claim that `a(n) < 5` for all `n`.
-/

namespace OMA.S_oeis_a326405_c2

/-- The number written in the grid cell at row `r`, column `c`. -/
def val (r c : ℕ) : ℕ := (r + c) * (r + c + 1) / 2 + r + 1

/-- The antidiagonal containing `n` (for `n ≥ 1`). -/
def diag (n : ℕ) : ℕ := Nat.findGreatest (fun d => d * (d + 1) / 2 < n) n

/-- The row of the cell containing `n`. -/
def row (n : ℕ) : ℕ := n - 1 - diag n * (diag n + 1) / 2

/-- The column of the cell containing `n`. -/
def col (n : ℕ) : ℕ := diag n - row n

/-- A326405(n): `-1` if `n` is prime, otherwise the number of primes in the cells adjacent to the
cell of `n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    (((Finset.Icc (row n - 1) (row n + 1) ×ˢ Finset.Icc (col n - 1) (col n + 1)).filter
      (fun p => p ≠ (row n, col n) ∧ (val p.1 p.2).Prime)).card : ℤ)

/-- The value 4 occurs infinitely often. -/
theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4} := by
  sorry

end OMA.S_oeis_a326405_c2
