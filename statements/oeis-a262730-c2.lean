-- corrects: oeis-a262730
import Mathlib

/-!
# A262730: primes p with p^2 = pi(x^3) + pi(y^3)

Source: https://oeis.org/A262730
Credit: @gblacher2

Let `π(m)` be the number of primes `≤ m`. The question (Zhi-Wei Sun): are there infinitely many
primes `p` such that `p^2 = π(x^3) + π(y^3)` for some positive integers `x` and `y`?

What changed: the original statement joined this with a second conjecture of the source, on
`p^2 = π(x^3 + y^3)`, a separate claim. Here only the question is stated.

`π(m)` is `Nat.primeCounting m`.

## Not covered

The second conjecture, on `π(x^3 + y^3)`.
-/

namespace OMA.S_oeis_a262730_c2

/-- The terms of A262730: primes `p` with `p^2 = pi(x^3) + pi(y^3)` for some `x, y > 0`. -/
def S : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
    p ^ 2 = Nat.primeCounting (x ^ 3) + Nat.primeCounting (y ^ 3)}

/-- The sequence has infinitely many terms. -/
theorem main : S.Infinite := by
  sorry

end OMA.S_oeis_a262730_c2
