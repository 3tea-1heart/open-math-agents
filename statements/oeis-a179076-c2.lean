-- corrects: oeis-a179076
import Mathlib

/-!
# A179076: Hardy and Littlewood's asymptotic for the primes k^2 + 1 less than n

Source: https://oeis.org/A179076
Credit: @ComblocMarket

Let `a(n)` be the number of primes `k^2 + 1` less than `n`. The question: is
`a(n) ~ c * sqrt(n) / log n`, where `c ≈ 1.3728` is the product over the odd primes `p`, taken in
increasing order, of `1 - (-1)^((p-1)/2) / (p - 1)`?

What changed: the original statement wrote `c` with `∏'`. That product converges only in the
order of the primes, not absolutely, and Mathlib gives an infinite product that does not converge
in every order the value `1`. So the original asked for the asymptotic with the constant `1`.
Here `c` is the limit of the partial products over the odd primes `p ≤ N`.

## Encoding

* `main` says that the partial products converge to some `c`, and that `a(n) / (sqrt(n) / log n)`
  tends to the same `c`. The first part is known; the limit is unique, so `c` is that constant.
* For an odd prime `p`, `(p - 1) / 2 = p / 2` in the natural numbers, so the exponent is `p / 2`.
* The quotient is not meaningful for `n ≤ 1`, which does not affect the limit.
-/

namespace OMA.S_oeis_a179076_c2

open Filter Topology

/-- The number of primes of the form `k^2 + 1` that are less than `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {p : ℕ | p < n ∧ p.Prime ∧ ∃ k : ℕ, p = k ^ 2 + 1}.ncard

/-- The product of `1 - (-1)^((p-1)/2) / (p - 1)` over the odd primes `p ≤ N`. -/
noncomputable def partialConst (N : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ≠ 2),
    (1 - (-1 : ℝ) ^ (p / 2) / ((p : ℝ) - 1))

/-- `a(n) ~ c * sqrt(n) / log n`, where `c` is the limit of the partial products. -/
theorem main :
    ∃ c : ℝ, Tendsto partialConst atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (Real.sqrt n / Real.log n)) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a179076_c2
