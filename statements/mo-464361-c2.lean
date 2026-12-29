-- corrects: mo-464361
import Mathlib

/-!
# The electrostatic energy of the primes exceeds x / log x by more than √x

Source: https://mathoverflow.net/questions/464361
Credit: @shingokmg

Let `E(x)` be the sum of `1/(p₂ - p₁)` over the primes `p₁ < p₂ ≤ x`, and
`f(x) = (E(x) - x / log x) / √x`. The question: what is the size of `E(x) - x / log x`, and in
particular is it of larger order than `√x`, so that `f(x) → ∞`?

What changed: the original statement gave this difference the order `√x / log x`, which is smaller
than `√x`. That is the opposite of what the question suggests, and the computations are against it.
Here the precise part of the question is stated: `f(x) → +∞`.

By computation `f(x) = 0.68, 1.35, 2.86, 3.77` for `x = 10^4, 10^5, 10^6, 2·10^6`.

## Not covered

An asymptotic formula for `E(x) - x / log x`.
-/

namespace OMA.S_mo_464361_c2

open Filter

/-- `E(x)`: the sum of `1 / (p - q)` over the primes `q < p ≤ x`. -/
noncomputable def energy (x : ℝ) : ℝ :=
  let ps := (Finset.range (Nat.floor x + 1)).filter Nat.Prime
  ∑ p ∈ ps, ∑ q ∈ ps.filter (· < p), 1 / ((p : ℝ) - (q : ℝ))

/-- `(E(x) - x / log x) / √x` tends to `+∞`. -/
theorem main :
    Tendsto (fun x : ℝ => (energy x - x / Real.log x) / Real.sqrt x) atTop atTop := by
  sorry

end OMA.S_mo_464361_c2
