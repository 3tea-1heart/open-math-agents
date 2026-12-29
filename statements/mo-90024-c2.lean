-- corrects: mo-90024
import Mathlib

/-!
# A real analytic function with integer Taylor coefficients through the primes

Source: https://mathoverflow.net/questions/90024
Credit: @yhay81

The question: does there exist a real analytic function `P` with `P(n) = p_n`, where `p_n` is the
`n`th prime, whose Taylor series has integer coefficients?

`main` states that the answer is yes: there is a function `P : ℝ → ℝ`, analytic at every real
point, with `P(n) = p_n` for all `n ≥ 1`, such that every Taylor coefficient `P^(k)(0) / k!` at `0`
is an integer.

The former edition required the Taylor series at `0` to converge to `P(x)` for every real `x`.
With integer coefficients this forces `P` to be a polynomial, the case that the source sets aside
as trivially impossible (Emil Jeřábek's comment under the question says that such a series with
infinitely many nonzero coefficients has radius of convergence at most `1`). Here `P` is analytic
on the whole real line, and its Taylor series at `0` represents it near `0` only.

Conventions:
* `p_1 = 2, p_2 = 3, ...`; `Nat.nth Nat.Prime n` counts from `0`, so it is `p_(n+1)`.
* The source does not name the centre of the Taylor series; it is taken to be `0`.
* The coefficients themselves are integers, as the asker confirms in a comment, not only the
  derivatives `P^(k)(0)`.

The proof starts from an entire function with the prescribed values (Emil Jeřábek notes in a comment
that one exists when the coefficients may be real) and then makes its Taylor coefficients integers
one after another, by adding multiples of analytic functions that vanish at every positive integer.
-/

namespace OMA.S_mo_90024_c2

theorem main : ∃ P : ℝ → ℝ,
    AnalyticOnNhd ℝ P Set.univ ∧
    (∀ k : ℕ, ∃ a : ℤ, iteratedDeriv k P 0 / (k.factorial : ℝ) = (a : ℝ)) ∧
    ∀ n : ℕ, P ((n + 1 : ℕ) : ℝ) = (Nat.nth Nat.Prime n : ℝ) := by
  sorry

end OMA.S_mo_90024_c2
