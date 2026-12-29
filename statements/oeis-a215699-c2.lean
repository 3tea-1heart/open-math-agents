-- corrects: oeis-a215699
import Mathlib

/-!
# A215699: the number of primes 1 + b^512 with 1 < b < 10^n

Source: https://oeis.org/A215699
Credit: @stoyanov-x

Let `a(n)` be the number of primes of the form `1 + b^512` with `1 < b < 10^n`. The question: does
`a(n) / li(10^n)` converge to a constant with the decimal value `0.0146271`, where `li` is the
logarithmic integral?

What changed: the original statement took the decimal `0.0146271` as the exact constant. The source
gives the constant only through this decimal; the Bateman-Horn heuristic gives about
`0.0146270825`. So the original would be false for a rounding reason only. Here the limit is some
real `C` that agrees with the printed decimal to within one unit in its last place, `10^-7`.

## Conventions

* `li x` is the integral of `1 / log t` from 2 to `x`. It differs from the integral from 0 by a
  constant, which does not affect the asymptotic.
* `main` says that `a(n) / li(10^n)` converges to such a `C`.

## Not covered

The exact value of `C`: `main` fixes it only to within `10^-7`.
-/

namespace OMA.S_oeis_a215699_c2

open Filter Topology

/-- The logarithmic integral, from 2 to `x`. -/
noncomputable def li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The number of primes of the form `1 + b^512` with `1 < b < 10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 2 (10 ^ n - 1)).filter (fun b : ℕ => Nat.Prime (1 + b ^ 512))).card

/-- `a(n) / li(10^n)` converges to a constant within `10^-7` of `0.0146271`. -/
theorem main :
    ∃ C : ℝ, |C - 146271 / 10 ^ 7| ≤ 1 / 10 ^ 7 ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / li ((10 : ℝ) ^ n)) atTop (𝓝 C) := by
  sorry

end OMA.S_oeis_a215699_c2
