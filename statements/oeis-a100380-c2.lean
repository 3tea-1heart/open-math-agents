-- corrects: oeis-a100380
import Mathlib

/-!
# A100380: every prime is a difference, in one order or the other, of a prime and a primorial

Source: https://oeis.org/A100380
Credit: @stoyanov-x

For `k`, `primePrimorial k` is the product of the first `k` primes, with `primePrimorial 0 = 1`.
The question: can every prime `q` be written as `q = p - primePrimorial k` or as
`q = primePrimorial k - p`, with `p` a prime? The source writes the form as "±p(n) ∓ p(k)#": the
prime and the primorial have opposite signs.

What changed: the original statement allowed all four choices of signs, in particular
`q = primePrimorial k + p`, so it was weaker than the question. Only opposite signs are left. The
two equations are written as sums, so no subtraction occurs.
-/

namespace OMA.S_oeis_a100380_c2

/-- The product of the first `k` primes (`Nat.nth Nat.Prime 0 = 2`). -/
noncomputable def primePrimorial (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Every prime `q` is `p - P` or `P - p` for some prime `p` and some primorial `P`. -/
theorem main :
    ∀ q : ℕ, q.Prime → ∃ k p : ℕ, p.Prime ∧
      (q + primePrimorial k = p ∨ q + p = primePrimorial k) := by
  sorry

end OMA.S_oeis_a100380_c2
