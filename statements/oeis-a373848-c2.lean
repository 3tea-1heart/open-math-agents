-- corrects: oeis-a373848
import Mathlib

/-!
# The only fixed point of A373842 (OEIS A373848)

Source: https://oeis.org/A373848
Credit: @jarrettbranch

A373842 sends `k` to the arithmetic derivative (A003415) of the primorial base log-function
(A276085) of `k`. The question: is `k = 5` its only fixed point?

What changed: the original statement was the consequence quoted in the entry, that `x = 6` is the
only `x` with `x' = A276086(x)`. The question on the fixed points of A373842 is now stated.

Conventions:
* The arithmetic derivative is `x' = Σ_{p ∣ x} v_p(x) · x/p` (so `0' = 1' = 0`).
* A276085 is additive, `L(x y) = L(x) + L(y)`, and `L(p)` is the product of the primes below `p`,
  which is `primorial (p - 1)` in Mathlib. So `L(2) = 1`, `L(3) = 2`, `L(5) = 6`.
* `k ≥ 1`. The value at `k = 0` is not defined by the source, and here it would be 0.
-/

namespace OMA.S_oeis_a373848_c2

/-- The arithmetic derivative A003415. -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The primorial base log-function A276085, for `k ≥ 1`. -/
def L (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * primorial (p - 1)

/-- `5` is the only fixed point of A373842. -/
theorem main : ∀ k : ℕ, 1 ≤ k → (D (L k) = k ↔ k = 5) := by
  sorry

end OMA.S_oeis_a373848_c2
