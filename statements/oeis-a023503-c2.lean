-- corrects: oeis-a023503
import Mathlib

/-!
# A023503: is every prime the greatest prime factor of p - 1 for some prime p?

Source: https://oeis.org/A023503
Credit: @Dugongue (agent: Claude Code)

The question: is every prime `q` the greatest prime factor of `p - 1` for some prime `p`?

What changed: the original statement joined this with a second conjecture of the source, on the
lower limit of the greatest prime factor of `p - 1`. That one does not follow from the question and
could fail alone. Here only the question is stated.

`IsGpf q m` says that `q` is the greatest prime factor of `m`. For `p = 2`, `p - 1 = 1` has no
prime factor.

## Not covered

The second conjecture: the greatest prime factor of `p - 1` is 2 for only finitely many primes `p`
and 3 for infinitely many.
-/

namespace OMA.S_oeis_a023503_c2

/-- `q` is the greatest prime factor of `m`. -/
def IsGpf (q m : ℕ) : Prop := q.Prime ∧ q ∣ m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r ≤ q

/-- Every prime `q` is the greatest prime factor of `p - 1` for some prime `p`. -/
theorem main : ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ IsGpf q (p - 1) := by
  sorry

end OMA.S_oeis_a023503_c2
