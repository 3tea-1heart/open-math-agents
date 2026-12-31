-- corrects: oeis-a338567
import Mathlib

/-!
# A338567: finitely many primes p with (q r) mod p prime, for p < q < r consecutive primes

Source: https://oeis.org/A338567
Credit: @jarrettbranch

The question: are there only finitely many primes `p` such that `(q r) mod p` is prime, where `q`
and `r` are the two primes following `p`?

What changed: the original statement said that the nine known terms 3, 5, 7, 13, 19, 23, 31, 89, 199
are the only ones. That is stronger than finiteness, and a tenth term would refute it without
answering the question.

`nextPrime p` is the least prime greater than `p`; there is always one, so the `sInf` is not taken
over an empty set.
-/

namespace OMA.S_oeis_a338567_c2

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- Only finitely many primes `p` have `(q r) mod p` prime. -/
theorem main :
    {p : ℕ | p.Prime ∧ ((nextPrime p * nextPrime (nextPrime p)) % p).Prime}.Finite := by
  sorry

end OMA.S_oeis_a338567_c2
