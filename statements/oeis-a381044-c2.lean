-- corrects: oeis-a381044
import Mathlib

/-!
# A381044: mean logarithm of the gaps between consecutive primes

Source: https://oeis.org/A381044

Let `p_j` be the `j`-th prime. The question: is the mean of `log (p_(j+1) - p_j)` over `1 ≤ j ≤ k`
equal to `log (log p_k) - γ + o(1)` as `k` tends to infinity, where `γ` is Euler's constant?
Equivalently, is the geometric mean of the first `k` gaps asymptotic to `exp (-γ) * log p_k`?

What changed: the original statement was about the proportion of primes followed by a small gap,
which is another question.

`primeAt i` is the prime with index `i` counted from 0, so `p_j = primeAt (j - 1)`. The case
`k = 0` does not matter for the limit.
-/

namespace OMA.S_oeis_a381044_c2

/-- The zero-based list of primes. -/
noncomputable def primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- The mean logarithm of the first `k` prime gaps is `log (log p_k) - γ + o(1)`. -/
theorem main :
    Filter.Tendsto (fun k : ℕ =>
        (∑ i ∈ Finset.range k, Real.log ((primeAt (i + 1) : ℝ) - (primeAt i : ℝ))) / (k : ℝ) -
          Real.log (Real.log (primeAt (k - 1) : ℝ)))
      Filter.atTop (nhds (-Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a381044_c2
