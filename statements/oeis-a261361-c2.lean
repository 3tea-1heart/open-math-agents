-- corrects: oeis-a261361
import Mathlib

/-!
# A261361: Primes p such that 2*prime(p) + 1 = prime(q) for some prime q.

Source: https://oeis.org/A261361
Credit: @divmxnd0x

The question (conjecture of Zhi-Wei Sun): does the sequence contain infinitely many terms?

What changed: the original statement also contained the general conjecture of the entry, on
`a prime(p) - b prime(q) = c`. The main question of the page is the case
`prime(q) - 2 prime(p) = 1` alone. The general form is left out.

Formalization notes:
* `prime(k)` is the `k`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (k - 1)`.
* With this definition the terms below 600 are 3, 13, 173, 463, 523, matching the data of A261361.
-/

namespace OMA.S_oeis_a261361_c2

/-- The `k`-th prime, `prime 1 = 2`. -/
noncomputable def prime (k : ℕ) : ℕ :=
  Nat.nth Nat.Prime (k - 1)

/-- The sequence is infinite. -/
theorem main :
    {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ 2 * prime p + 1 = prime q}.Infinite := by
  sorry

end OMA.S_oeis_a261361_c2
