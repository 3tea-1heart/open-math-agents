-- corrects: oeis-a260951
import Mathlib

/-!
# A260951: a primorial P_k with 2 P_k - prime(n) prime, for every n > 2

Source: https://oeis.org/A260951
Credit: @max-otc

Let `prime(n)` be the `n`-th prime and `P_k` the product of the first `k` primes, with `P_0 = 1`.
The question: is there, for every `n > 2`, an index `k ≥ 0` such that `2 P_k - prime(n)` is a
positive prime?

What changed: the original statement had Goldbach's conjecture as a hypothesis. The question has no
such hypothesis; the page mentions Goldbach's conjecture only as context. It is removed.

## Encoding

* `prime(n) = Nat.nth Nat.Prime (n - 1)`. The condition `prime(n) < 2 P_k` makes the natural
  subtraction exact.
* In terms of A260951, `main` says that `a(n) > 0` for every `n > 2`. The index `k = 0` never works
  there, since `2 P_0 = 2` is less than `prime(n)`.
* The negation of `main` gives an `n > 2` for which no `k` works. Only the `k < n` have to be
  checked, because `prime(n)` divides `2 P_k - prime(n)` for `k ≥ n`.

## Not covered

The claim of the source that Goldbach's conjecture implies this.
-/

namespace OMA.S_oeis_a260951_c2

/-- The `k`-th primorial: the product of the first `k` primes, with `primorial 0 = 1`. -/
noncomputable def primorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- For every `n > 2` some `k` makes `2 P_k - prime(n)` a positive prime. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ k : ℕ,
    Nat.nth Nat.Prime (n - 1) < 2 * primorial k ∧
      (2 * primorial k - Nat.nth Nat.Prime (n - 1)).Prime := by
  sorry

end OMA.S_oeis_a260951_c2
