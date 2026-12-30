-- corrects: oeis-a103670
import Mathlib

/-!
# A103670: does A102730 take every positive value?

Source: https://oeis.org/A103670
Credit: @max-otc

`A102730(m)` is the number of factorials whose binary representation occurs as a block of
consecutive digits in the binary representation of `m!`. The question: is there, for every `n ≥ 1`,
an `m` with `A102730(m) = n`?

What changed: the original statement joined this with the bound `a(n) = O(n^n)` on the smallest such
`m`, an expectation added to the main question.

## Conventions

* `f m` counts the `k ≥ 0` such that the binary digits of `k!` are a block of those of `m!`. Only
  `k ≤ m` can occur. The indices 0 and 1 are both counted, as in the data of A102730:
  `f 0, ..., f 7 = 1, 2, 3, 4, 5, 6, 5, 6`.

## Not covered

The bound `a(n) = O(n^n)`.
-/

namespace OMA.S_oeis_a103670_c2

/-- A102730: number of k with binary expansion of k! a contiguous block of that of m!. -/
def f (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter
    (fun k => (Nat.digits 2 (k.factorial)).IsInfix (Nat.digits 2 (m.factorial)))).card

/-- Every `n ≥ 1` is a value of A102730. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, f m = n := by
  sorry

end OMA.S_oeis_a103670_c2
