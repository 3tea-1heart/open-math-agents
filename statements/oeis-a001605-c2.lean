-- corrects: oeis-a001605
import Mathlib

/-!
# A001605: the fitted coefficient of the prime Fibonacci numbers tends to exp(-gamma)

Source: https://oeis.org/A001605
Credit: @gaudinfrederic

A001605 lists the indices `k` for which the Fibonacci number `F(k)` is prime. The source compares
the prime Fibonacci numbers with the Generalized Repunit Conjecture, in base `1.618`, the limit of
the ratio of successive Fibonacci numbers: the best-fit coefficient for the first 56 terms is
`0.60324`, close to `exp(-γ) = 0.56145948...`. The question: show that the fitted coefficient tends
to `exp(-γ)`.

What changed: the original statement said only that infinitely many Fibonacci numbers are prime. It
did not mention the fitted coefficient. The infinitude is kept, because without it there is no
limit to speak of.

## Conventions

* The source gives no formula for the fit. The reading used here is the one of the statement on
  A004061 (the repunits in base 5), where it reproduces the published coefficients: `G N` is the
  least-squares slope of the points `(n, log_b (log_b x_n))`, `n = 1, ..., N`, where `x_n` is the
  `n`-th prime of the family. Here `x_n` is the `n`-th prime Fibonacci number and the base is the
  golden ratio `phi = (1 + √5)/2`.
* The values `G 0` and `G 1` come from divisions by zero. They do not affect the limit.
-/

namespace OMA.S_oeis_a001605_c2

open Filter Topology

/-- The golden ratio, the limit of `F(k+1) / F(k)`. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The `n`-th term (0-indexed) of A001605: the `n`-th `k` such that `F(k)` is prime. -/
noncomputable def A001605 (n : ℕ) : ℕ := Nat.nth (fun k => (Nat.fib k).Prime) n

/-- `Y n = log_phi (log_phi x)`, where `x` is the `(n+1)`-st prime Fibonacci number. -/
noncomputable def Y (n : ℕ) : ℝ :=
  Real.logb phi (Real.logb phi ((Nat.fib (A001605 n) : ℕ) : ℝ))

/-- `G N`: the least-squares slope of the `N` points `(n + 1, Y n)`, `n < N`. -/
noncomputable def G (N : ℕ) : ℝ :=
  ((N : ℝ) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * Y n -
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) * ∑ n ∈ Finset.range N, Y n) /
    ((N : ℝ) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 -
      (∑ n ∈ Finset.range N, ((n : ℝ) + 1)) ^ 2)

/-- Infinitely many Fibonacci numbers are prime, and the fitted slope tends to `exp(-γ)`. -/
theorem main :
    {k : ℕ | (Nat.fib k).Prime}.Infinite ∧
      Tendsto G atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  sorry

end OMA.S_oeis_a001605_c2
