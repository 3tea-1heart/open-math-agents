-- corrects: oeis-a327741
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# A327741: infinitely many terms

Source: https://oeis.org/A327741 (J. M. Bergot and Robert Israel)
Credit: @Alienchisel

A002496 is the sequence of the primes of the form `x^2 + 1`, with `x` a positive integer. A327741
consists of the terms of A002496 that are the average of two distinct terms of A002496. The question:
is A327741 infinite?

What changed: the original statement was the finer question of the page, that every pair `(s, t)` of
a family gives infinitely many terms. One such pair is enough for the main question, so refuting
the original would not answer it.
-/

namespace OMA.S_oeis_a327741_c2

/-- `p` is a prime of the form `x^2 + 1` with `x` a positive integer. -/
def InA002496 (p : ℕ) : Prop := p.Prime ∧ ∃ x : ℕ, 0 < x ∧ p = x ^ 2 + 1

/-- A327741 is infinite. -/
theorem main : Set.Infinite {p : ℕ | InA002496 p ∧
    ∃ q r : ℕ, InA002496 q ∧ InA002496 r ∧ q ≠ r ∧ 2 * p = q + r} := by
  sorry

end OMA.S_oeis_a327741_c2
