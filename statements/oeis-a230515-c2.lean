-- corrects: oeis-a230515
import Mathlib

/-!
# A230515: infinitely many n with n(n+1) - 1 a Sophie Germain prime

Source: https://oeis.org/A230515
Credit: @trnorga

A230515 lists the positive integers `n` such that `n(n+1) - 1` is a Sophie Germain prime, that is,
such that `n^2 + n - 1` and `2n^2 + 2n - 1` are both prime. The question: are there infinitely many
such `n`?

What changed: the original statement was the conjecture of A230514, that every `n > 5` is a sum of
three terms of A230515. That is a different and stronger claim, already stated in oeis-a230514.
Here the question on A230515 itself is stated.

## Conventions

* The source states no conjecture for this sequence. The infinitude is the open question named on
  the problem page.
* For `n = 0` the subtraction gives 0, which is not prime, so `0` is not a term.
* The negation of `main` says that there are only finitely many such `n`.

## Not covered

The conjecture of A230514 on sums of three terms.
-/

namespace OMA.S_oeis_a230515_c2

/-- `n` is a term of A230515: `n(n+1) - 1` is a Sophie Germain prime. -/
def IsTerm (n : ℕ) : Prop := (n * (n + 1) - 1).Prime ∧ (2 * (n * (n + 1) - 1) + 1).Prime

/-- There are infinitely many `n` such that `n(n+1) - 1` is a Sophie Germain prime. -/
theorem main : Set.Infinite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a230515_c2
