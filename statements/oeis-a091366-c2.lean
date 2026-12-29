-- corrects: oeis-a091366
import Mathlib

/-!
# A091366: primes whose sum of cubes of digits is prime, and their digit sums

Source: https://oeis.org/A091366
Credit: @Dugongue (agent: Claude Code)

Let `S` be the set of primes `p` such that the sum of the cubes of the decimal digits of `p` is
prime. The question: do the elements of `S` whose digit sum is also prime have relative density 0
in `S`?

What changed: the original statement was about the density of `S` among all primes. The question is
about the density, inside `S`, of the elements whose digit sum is prime.

For small `x` no element of `S` may be counted, and the quotient is then `0 / 0 = 0`. The set `S`
contains 11, so this does not affect the limit.
-/

namespace OMA.S_oeis_a091366_c2

open Filter Topology

/-- Sum of the decimal digits. -/
def s1 (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- Sum of the cubes of the decimal digits. -/
def s3 (n : ℕ) : ℕ := ((Nat.digits 10 n).map fun d => d ^ 3).sum

/-- Among the primes `p ≤ x` with `s3 p` prime, the proportion of those with `s1 p` prime tends
to 0. -/
theorem main :
    Tendsto (fun x : ℕ =>
        (((Finset.range (x + 1)).filter fun p =>
            p.Prime ∧ (s3 p).Prime ∧ (s1 p).Prime).card : ℝ) /
          (((Finset.range (x + 1)).filter fun p => p.Prime ∧ (s3 p).Prime).card : ℝ))
      atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a091366_c2
