-- corrects: oeis-a092937
import Mathlib

/-!
# A092937: the most common gap between the primes around an even number

Source: https://oeis.org/A092937
Credit: @retiredrats

For `n ≥ 1` let `a(n)` be the most common value of `nextprime(2k) - prevprime(2k)` over the even
numbers `2k` with `4 ≤ 2k ≤ 10^n`. The question: is `a(n)` a multiple of 6 for all large `n`, and is
it eventually non-decreasing with limit infinity?

What changed: the original statement left out that `a(n)` is eventually non-decreasing, which does
not follow from the rest. It is added here.

## Conventions

* If several values are equally common, `a(n)` is the smallest of them. The source does not state a
  rule. For `n = 1` the values 2 and 4 are tied.
* For `2k ≥ 4` both primes exist, so `sInf` and `sSup` are the next and the previous prime and the
  subtraction is exact.

## Not covered

The prediction `a(10) ≥ 30`, a side question.
-/

namespace OMA.S_oeis_a092937_c2

open Filter

/-- The gap between the strictly preceding and strictly following primes. -/
noncomputable def surroundingPrimeGap (m : ℕ) : ℕ :=
  sInf {q : ℕ | m < q ∧ q.Prime} - sSup {p : ℕ | p < m ∧ p.Prime}

/-- Count the even integers in the prescribed range with the given gap. -/
noncomputable def gapFrequency (n d : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 2 (10 ^ n / 2)).filter fun k => surroundingPrimeGap (2 * k) = d).card

/-- A maximizing gap, choosing the smallest gap when the counts are tied. -/
def IsMostFrequent (n d : ℕ) : Prop :=
  (∀ e : ℕ, gapFrequency n e ≤ gapFrequency n d) ∧
    ∀ e : ℕ, gapFrequency n e = gapFrequency n d → d ≤ e

/-- The selected gaps are eventually multiples of six, eventually non-decreasing, and tend to
infinity. -/
theorem main :
    ∃ a : ℕ → ℕ, (∀ n : ℕ, 0 < n → IsMostFrequent n (a n)) ∧
      (∀ᶠ n in atTop, 6 ∣ a n) ∧ (∀ᶠ n in atTop, a n ≤ a (n + 1)) ∧ Tendsto a atTop atTop := by
  sorry

end OMA.S_oeis_a092937_c2
