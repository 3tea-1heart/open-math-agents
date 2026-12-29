-- corrects: oeis-a241605
import Mathlib

/-!
# A241605: the least Fibonacci number that is a quadratic nonresidue modulo p

Source: https://oeis.org/A241605
Credit: Sudharsan Rajendiran

For an odd prime `p` let `f(p)` be the least Fibonacci number that is a quadratic nonresidue
modulo `p`. The question: is `f(p) = O(p^c)` for every constant `c > log_2((1 + sqrt 5) / 2)`? It
includes that `f(p)` exists for all large `p`.

What changed: the original statement defined `f(p)` with `sInf`, which gives 0 when no such
Fibonacci number exists, so the bound held for free in that case. Here the existence is part of
the claim. The original also stated `f(p) = o(p^0.7)` separately; it follows and is left out.

## Encoding

* `f(p) ≤ B` is written as: some Fibonacci number `fib i ≤ B` is not a square modulo `p`. This says
  that `f(p)` exists and is at most `B`. Multiples of `p` are squares modulo `p`, so they are not
  counted.
* The constant `C` depends on `c` but not on `p`, and the bound is asked for all large primes `p`.
  The finitely many other `p` for which `f(p)` exists only change `C`.
* The negation of `main` gives a `c > log_2((1 + sqrt 5) / 2)` for which no `C` works.

## Not covered

The claim `f(p) = o(p^0.7)` on its own. It follows from `main`, since the constant is less than
`0.7`; proving it alone would not prove `main`.
-/

namespace OMA.S_oeis_a241605_c2

/-- For every `c > log_2((1 + sqrt 5) / 2)`, some Fibonacci number of size `O(p^c)` is a quadratic
nonresidue modulo `p`, for all large primes `p`. -/
theorem main : ∀ c : ℝ, Real.logb 2 Real.goldenRatio < c →
    ∃ C : ℝ, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
      ∃ i : ℕ, ¬ IsSquare ((Nat.fib i : ℕ) : ZMod p) ∧ (Nat.fib i : ℝ) ≤ C * (p : ℝ) ^ c := by
  sorry

end OMA.S_oeis_a241605_c2
