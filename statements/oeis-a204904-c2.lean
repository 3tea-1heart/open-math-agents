-- corrects: oeis-a204904
import Mathlib

/-!
# A204904: the first pair of odd primes whose difference is divisible by n

Source: https://oeis.org/A204904
Credit: @holoiii

Let `(p, q)` be the least pair of odd primes `q < p` such that `n` divides `p - q`, and let
`a(n) = p - q`. The question: is `a(n) = lcm(2, n)` for every `n ≥ 1`?

What changed: the original statement assumed Polignac's conjecture. The question has no such
assumption; the source gives the conditional claim as known. The assumption is removed.

## Conventions

* "Least pair" means the least `p` first, then the least `q` for that `p`. This is the order of
  the original file, which took it from the program in the entry.
* A least pair exists for every `n ≥ 1`, so the negation of `main` gives an `n ≥ 1` whose least
  pair has a difference other than `lcm(2, n)`.
-/

namespace OMA.S_oeis_a204904_c2

/-- `q < p` are odd primes and `n` divides `p - q`. -/
def eligible (n p q : ℕ) : Prop :=
  2 < q ∧ q < p ∧ q.Prime ∧ p.Prime ∧ n ∣ (p - q)

/-- For every `n ≥ 1`, the least eligible pair has difference `lcm(2, n)`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ p q : ℕ,
    eligible n p q ∧
    (∀ p' q' : ℕ, eligible n p' q' → p < p' ∨ (p = p' ∧ q ≤ q')) ∧
    p - q = Nat.lcm 2 n := by
  sorry

end OMA.S_oeis_a204904_c2
