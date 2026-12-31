-- corrects: oeis-a397259
import Mathlib

/-!
# A397259: Buss's conjecture

Source: https://oeis.org/A397259
Credit: @trnorga

Buss's sequence `B` (OEIS A067836) starts `B 0 = 2`; writing `prod n` for the product
`B 0 * B 1 * ... * B (n - 1)` of the first `n` terms, the entry defines
`B n = nextprime (prod n + 1) - prod n` for `n >= 1`, where `nextprime x` is the least prime
greater than `x`.

The question, Buss's conjecture: do all primes, and only primes, appear in `B`?

What changed: the original statement was the related question of the page, that the late birds are
the terms smaller than all later ones. It does not say that every term is prime. Buss's conjecture
itself is now stated.

The recursion below was checked against the entry: it produces
`B 0, ..., B 11 = 2, 3, 5, 7, 13, 11, 17, 19, 23, 37, 73, 29`.
-/

namespace OMA.S_oeis_a397259_c2

/-- `nextprime x`: the least prime greater than `x` (the set is nonempty, so `sInf` is that least
prime). -/
noncomputable def nextPrimeAbove (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ x < p}

/-- One step of the recursion of A067836: from the pair (product of the terms so far, last term),
the next product of the terms so far and the next term. -/
noncomputable def step (s : ℕ × ℕ) : ℕ × ℕ :=
  let q := s.1 * s.2
  (q, nextPrimeAbove (q + 1) - q)

/-- `st n = (prod n, B n)`, where `prod n = B 0 * ... * B (n - 1)`. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | n + 1 => step (st n)

/-- Buss's sequence (OEIS A067836): `B n` is the last coordinate of `st n`. -/
noncomputable def B (n : ℕ) : ℕ := (st n).2

/-- The values of `B` are exactly the primes. -/
theorem main : Set.range B = {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a397259_c2
