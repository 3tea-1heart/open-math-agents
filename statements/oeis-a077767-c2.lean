-- corrects: oeis-a077767
import Mathlib

/-!
# A077767: a prime 4k + 3 between consecutive squares

Source: https://oeis.org/A077767
Credit: @JeremyDevs

The question: is there, for every integer `n ≥ 1`, a prime `p ≡ 3 (mod 4)` with
`n^2 < p < (n+1)^2`?

What changed: the original statement was Legendre's conjecture, for any prime `p`. The question is
stronger: it asks for a prime of the form `4k + 3`.

The negation of `main` gives an `n ≥ 1` with no such prime.
-/

namespace OMA.S_oeis_a077767_c2

/-- For every `n ≥ 1` some prime `p ≡ 3 (mod 4)` lies between `n^2` and `(n+1)^2`. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a077767_c2
