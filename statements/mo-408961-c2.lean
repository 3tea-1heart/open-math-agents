-- corrects: mo-408961
import Mathlib

/-!
# Positive moments of the clipped divisor function on dense sets

Source: https://mathoverflow.net/questions/408961
Credit: @yhay81

The source recalls the bound (1), `∑ n ∈ A, d(n) ^ a ≥ |A| (ln x) ^ (a (ln 2 - δ))` for any `δ > 0`,
for sets `A ⊆ {1, …, x}` of positive density. It then clips the divisor function at the level
`m = (ln n) ^ (2 ln 2)`. The asker expects that this makes no difference to the lower bound in (1) and
is not sure how to make this rigorous. The theorem below states that expectation.

What is corrected: the source displays the clipped summand as `max(d(n), m)`, but clipping at a level
caps the values above it, which is `min(d(n), m)`. The former edition used only the maximum and
assumed (1) as a hypothesis, so its conclusion followed at once from `max(d(n), m) ≥ d(n)`.
Here (1) is not assumed, and the bound is stated for the minimum. The bound for the maximum, as
displayed in the source, is included as the second part.

Conventions:
* `d(n)` is `n.divisors.card`, and `x` is a natural number.
* Positive density means `c * x ≤ |A|` with a fixed `c > 0`.
* `a > 0` and `δ > 0` are arbitrary reals. The bound is claimed for all `x ≥ X`, where `X` depends
  only on `c`, `a` and `δ`, not on the set `A`.
* The level `m` depends on `n`, as in the source.

Idea of the proof: a second moment bound in the style of Turán for the number of distinct prime
factors `ω(n)`, together with `d(n) ≥ 2 ^ ω(n)`.
-/

namespace OMA.S_mo_408961_c2

theorem main : ∀ c a δ : ℝ, 0 < c → 0 < a → 0 < δ →
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 x → c * (x : ℝ) ≤ (A.card : ℝ) →
      (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
          ∑ n ∈ A, (min (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a ∧
      (A.card : ℝ) * (Real.log x) ^ (a * (Real.log 2 - δ)) ≤
          ∑ n ∈ A, (max (n.divisors.card : ℝ) ((Real.log n) ^ (2 * Real.log 2))) ^ a := by
  sorry

end OMA.S_mo_408961_c2
