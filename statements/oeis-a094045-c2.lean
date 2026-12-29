-- corrects: oeis-a094045
import Mathlib

/-!
# A094045: a sequence of alternate nonprimes and primes whose pairs concatenate to primes

Source: https://oeis.org/A094045

The sequence starts with 1 and alternates nonprime and prime numbers. Each term is the least
positive integer not used before that satisfies the conditions, and in each pair (nonprime, prime)
the digits of the first followed by the digits of the second form a prime. It begins 1, 3, 4, 7, 6,
13, 8, 11, 9, 19. The question: are 2 and 5 the only positive integers that do not occur?

What changed: the original statement also asked for a prime when a prime term is followed by the
next nonprime. This gives another sequence, whose third term is 49 instead of 4. It then claimed
that the values are the integers coprime to 10. Here only the pairs (nonprime, prime) are
concatenated, and the claim is the one of the question.

## Conventions

* Positions are counted from 0: `a 0 = 1`, the terms with an even index are nonprime and the terms
  with an odd index are prime.
* `Eligible a n x` says that `x` may follow `a 0, ..., a n`. For `n` even, `x` must be prime and is
  concatenated to `a n`. For `n` odd, `x` must be nonprime, without a condition on concatenation.
* `main` includes that the sequence never stops, that is, a suitable unused prime always exists.
-/

namespace OMA.S_oeis_a094045_c2

/-- The digits of `x` followed by the digits of `y`. -/
def concatenate (x y : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 y).length + y

/-- `x` is an unused positive integer that may follow `a 0, ..., a n`. -/
def Eligible (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i ≤ n, a i ≠ x) ∧ (x.Prime ↔ Even n) ∧
    (Even n → (concatenate (a n) x).Prime)

/-- The sequence exists, and it takes every positive value except 2 and 5. -/
theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n, IsLeast {x | Eligible a n x} (a (n + 1))) ∧
      ∀ x : ℕ, 0 < x → (x ∈ Set.range a ↔ x ≠ 2 ∧ x ≠ 5) := by
  sorry

end OMA.S_oeis_a094045_c2
