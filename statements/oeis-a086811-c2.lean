-- corrects: oeis-a086811
import Mathlib

/-!
# A086811: is the average n-th coefficient of the cyclotomic polynomials never negative?

Source: https://oeis.org/A086811
Credit: Sudharsan Rajendiran

Let `a_k(n)` be the coefficient of `x^n` in the `k`-th cyclotomic polynomial, and `A(n)` the average
of `a_k(n)` over all `k`, multiplied by an explicit positive factor. The question (conjecture of
H. Möller, 1970): is `A(n) ≥ 0` for every `n ≥ 1`?

What changed: the original statement joined this with a second question, whether every `A(n)` is an
integer (conjecture of Y. Gallot). An `A(n)` that is not an integer would have refuted the statement
without answering the main question.

## Conventions

* The source gives an explicit formula (P. Moree): for `n ≥ 2`, with `M_n = n * ∏_{p ≤ n} p` and `q`
  any prime greater than `n`, `A(n) = M_n * ∑_{d ∣ M_n} (a_d(n) + a_{dq}(n)) / (2d)`. `b n q` is the
  right-hand side, a rational number that does not depend on the choice of `q`.
* `A(1) = 0`, so `n = 1` is left out.
* `(Polynomial.cyclotomic d ℚ).coeff n` is `a_d(n)`, and `primorial n` is the product of the primes
  up to `n`.

## Not covered

The question whether every `A(n)` is an integer.
-/

namespace OMA.S_oeis_a086811_c2

/-- `M_n = n * Prod_{p prime, p <= n} p`. -/
def M (n : ℕ) : ℕ := n * primorial n

/-- The explicit formula for A086811(n), `n >= 2`, using the prime `q > n`:
`M_n * Sum_{d | M_n} (a_d(n) + a_{d q}(n)) / (2 d)`. -/
noncomputable def b (n q : ℕ) : ℚ :=
  (M n : ℚ) * ∑ d ∈ (M n).divisors,
    ((Polynomial.cyclotomic d ℚ).coeff n + (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
      (2 * (d : ℚ))

/-- No term `A(n)` is negative. -/
theorem main : ∀ n q : ℕ, 2 ≤ n → q.Prime → n < q → 0 ≤ b n q := by
  sorry

end OMA.S_oeis_a086811_c2
