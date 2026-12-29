-- corrects: oeis-a337332
import Mathlib

/-!
# A337332: a series for `1 / π` of Zhi-Wei Sun

Source: https://oeis.org/A337332
Credit: Sudharsan Rajendiran

Let `a n = ∑ k ≤ n, C(n,k) C(n+k,k) C(2k,k) C(2n-2k,n-k) (-8)^(n-k)`. The question: does the
series of `(4 k + 1) a k / (-48)^k` have the sum `√(72 + 42 √3) / π`?

What changed: the original statement joined three more conjectures, two that the page lists as
further ones and one that the page does not have. They are left out.

The sum of the series is the limit of its partial sums.
-/

namespace OMA.S_oeis_a337332_c2

/-- A337332(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n + k).choose k * (2 * k).choose k *
    (2 * n - 2 * k).choose (n - k) : ℕ) : ℤ) * (-8) ^ (n - k)

/-- The value of the series. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (4 * (k : ℝ) + 1) * (a k : ℝ) / (-48 : ℝ) ^ k)
      Filter.atTop (nhds (Real.sqrt (72 + 42 * Real.sqrt 3) / Real.pi)) := by
  sorry

end OMA.S_oeis_a337332_c2
