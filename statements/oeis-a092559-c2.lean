-- corrects: oeis-a092559
import Mathlib

/-!
# A092559: exponents k for which 2^k + 1 is a semiprime

Source: https://oeis.org/A092559

The question: is `2^k + 1` really a semiprime for the large listed terms, which so far rest on
probabilistic primality tests? They are the last terms up to `a(57)` and the six exponents 267017,
269987, 374321, 986191, 4031399 and 4101572 reported after `a(57)`.

What changed: the original statement joined this with five facts that the source gives as known, and
with two more exponents, 13347311 and 13372531, that the source only mentions. They are left out.

## Conventions

* A semiprime is a product of two primes, not necessarily distinct.
* The first 57 terms are not named: `main` says that at least 57 exponents below 267017 are terms.
* The negation of `main` says that one of the six exponents is not a term, or that there are fewer
  than 57 terms below 267017.

## Not covered

Whether there are further terms in the gaps between the listed ones.
-/

namespace OMA.S_oeis_a092559_c2

/-- Exponents for which `2^k + 1` is a product of two primes, counted with multiplicity. -/
def IsTerm (k : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 ^ k + 1 = p * q

/-- The six exponents reported after `a(57)` are terms, and at least 57 terms are smaller. -/
theorem main :
    (∀ k ∈ ([267017, 269987, 374321, 986191, 4031399, 4101572] : List ℕ), IsTerm k) ∧
    (∃ earlier : Finset ℕ, 57 ≤ earlier.card ∧ ∀ k ∈ earlier, k < 267017 ∧ IsTerm k) := by
  sorry

end OMA.S_oeis_a092559_c2
