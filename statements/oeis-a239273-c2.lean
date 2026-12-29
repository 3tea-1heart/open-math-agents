-- corrects: oeis-a239273
import Mathlib

/-!
# A239273: the number of domicule tilings of a 2n X 2n square grid

Source: https://oeis.org/A239273

A domicule is a pair of unit squares that share a side or a corner, and `a(n)` is the number of
partitions of the `2n X 2n` grid into domicules, where two diagonal pairs may cross. The question:
is `a(n)` asymptotic to `c * d^(n^2) / f^n` with `c = 1.43791803...`, `d = 9.6027320273133...` and
`f = 6.93196613224...`?

What changed: the original statement only said that some constants with this asymptotic formula
exist. The numerical values are part of the question, and they are added here.

## Conventions

* A tiling is a map `mate` that exchanges the two cells of each pair: an involution without fixed
  point that moves the row and the column by at most 1.
* The constants are determined by the asymptotic formula. `main` says that they agree with the
  printed decimals up to one unit in the last printed place.
* The first values are `a(1) = 3` and `a(2) = 280`.
-/

namespace OMA.S_oeis_a239273_c2

open Filter
open scoped Topology

/-- The cells of the `2n X 2n` grid. -/
abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

/-- The number of domicule tilings of the `2n X 2n` grid. -/
noncomputable def tilingCount (n : ℕ) : ℕ :=
  Nat.card {mate : Cell n → Cell n // Function.Involutive mate ∧
    ∀ u, mate u ≠ u ∧
      Nat.dist (mate u).1.val u.1.val ≤ 1 ∧ Nat.dist (mate u).2.val u.2.val ≤ 1}

/-- `a(n) ~ c * d^(n^2) / f^n`, with constants that agree with the printed decimals. -/
theorem main :
    ∃ c d f : ℝ, |c - 1.43791803| ≤ 1 / 10 ^ 8 ∧ |d - 9.6027320273133| ≤ 1 / 10 ^ 13 ∧
      |f - 6.93196613224| ≤ 1 / 10 ^ 11 ∧
      Tendsto (fun n : ℕ => (tilingCount n : ℝ) / (c * d ^ (n ^ 2) / f ^ n)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a239273_c2
