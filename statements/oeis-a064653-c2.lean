-- corrects: oeis-a064653
import Mathlib

/-!
# A064653: is every n > 1260 of the form p + q * a^2?

Source: https://oeis.org/A064653
Credit: @divmxnd0x

The question: can every integer `n > 1260` be written as `n = p + q * a^2` with `p`, `q` prime and
`a > 1` an integer?

What changed: the original statement joined this with a stronger conjecture of Dean Hickerson, in
which `a` is the least prime that does not divide `n`. The question says that a counterexample to
the stronger form alone does not settle it.

`p = q` is allowed. The negation of `main` gives an `n > 1260` with no such representation.

## Not covered

The conjecture of Hickerson, which implies `main`.
-/

namespace OMA.S_oeis_a064653_c2

/-- `n` is `p + q * a^2` with primes `p, q` and an integer `a > 1`. -/
def IsRep (n : ℕ) : Prop :=
  ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ 1 < a ∧ n = p + q * a ^ 2

/-- Every `n > 1260` is `p + q * a^2` with `p`, `q` prime and `a > 1`. -/
theorem main : ∀ n : ℕ, 1260 < n → IsRep n := by
  sorry

end OMA.S_oeis_a064653_c2
