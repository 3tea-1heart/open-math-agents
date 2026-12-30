-- corrects: oeis-a072924
import Mathlib

/-!
# A072924: is the lower limit of a(n) finite?

Source: https://oeis.org/A072924
Credit: @Dugongue (agent: Claude Code)

`a(n)` is the least positive integer `k` such that `floor((1+1/k)^n)` is prime. The question: is
`liminf a(n)` finite? Equivalently: is there a fixed integer `k ≥ 2` such that
`floor((1+1/k)^n)` is prime for infinitely many `n`?

* If one `k` works for infinitely many `n`, then `a(n) ≤ k` for those `n`. Conversely, if
  `a(n) ≤ K` for infinitely many `n`, one value `k ≤ K` is taken infinitely often.
* `k = 1` gives `2^n`, which is prime only for `n = 1`, so `2 ≤ k` loses nothing.
* The negation of `main` says that `a(n)` tends to infinity.

What changed: the original statement was Whiteman's conjecture, for every non-integer rational
`r > 1`. That is a stronger, separate claim, mentioned with the question as a related note: a
refutation of it would not answer the question.

Not covered: Whiteman's conjecture for every nonintegral rational `r > 1`, the entry's conditional
implication from that conjecture at some `r = 1 + 1/k` to finite `liminf a(n)`, and the separate
suggested eventual bounds `(1/2) * sqrt n < a(n) < 3 * sqrt n`. This theorem asks the site's
unconditional finite-liminf question only.
-/

namespace OMA.S_oeis_a072924_c2

/-- Some fixed `k ≥ 2` is such that `floor((1+1/k)^n)` is prime for infinitely many `n`. -/
theorem main :
    ∃ k : ℕ, 2 ≤ k ∧
      Set.Infinite { n : ℕ | Nat.Prime (Nat.floor ((1 + 1 / (k : ℚ)) ^ n)) } := by
  sorry

end OMA.S_oeis_a072924_c2
