-- corrects: oeis-a300984
import Mathlib

/-!
# A300984: the terms have the form 2^i * p^j

Source: https://oeis.org/A300984
Credit: @dwilfand-sys

The question: if the sum of the squarefree divisors of a positive integer `n` and the sum of its
nonsquarefree divisors are both squarefree, does `n` have the form `2^i * p^j` with `p` prime and
`i, j ≥ 0`?

What changed: the original statement also contained the related conjecture on the majority of the
primes `p` that belong to A082539. The page separates it from the question. It is left out.

A squarefree `n` has no nonsquarefree divisor. The second sum is then 0, which is not squarefree.
-/

namespace OMA.S_oeis_a300984_c2

def squarefreeSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors with Squarefree d, d

def nonsquarefreeSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors with ¬ Squarefree d, d

def PrimeShape : Prop := ∀ n : ℕ, 0 < n → Squarefree (squarefreeSum n) →
    Squarefree (nonsquarefreeSum n) →
    ∃ p i j : ℕ, p.Prime ∧ n = 2^i * p^j

/-- Every term has the form `2^i * p^j`. -/
theorem main : PrimeShape := by
  sorry

end OMA.S_oeis_a300984_c2
