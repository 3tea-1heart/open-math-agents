-- corrects: oeis-a338566
import Mathlib

/-!
# A338566: primes `p` with `p * q mod r` prime, for consecutive primes `p < q < r`

Source: https://oeis.org/A338566
Credit: @jarrettbranch

The question: are there only finitely many primes `p` such that `(p * q) mod r` is prime, where
`q` and `r` are the two primes that follow `p`?

What changed: the original statement said that the terms are exactly the seven known ones. An
eighth term would refute it without answering the question. Here the finiteness is stated.

`nextPrime p` is the least prime greater than `p`.
-/

namespace OMA.S_oeis_a338566_c2

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q | p < q ∧ q.Prime}

/-- There are finitely many such primes. -/
theorem main :
    {p : ℕ | p.Prime ∧ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime}.Finite := by
  sorry

end OMA.S_oeis_a338566_c2
