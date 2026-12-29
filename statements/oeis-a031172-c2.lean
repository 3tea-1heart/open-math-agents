-- corrects: oeis-a031172
import Mathlib

/-!
# A031172: the two densest patterns of 11 primes

Source: https://oeis.org/A031172
Credit: @Dugongue (agent: Claude Code)

Let `H₁ = {0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36}` and
`H₂ = {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36}`. The question: for each of the two sets, are there
infinitely many integers `x` such that all 11 numbers `x + h` are prime?

What changed: the original statement said only that `p_{n+10} - p_n = 36` for infinitely many `n`,
which follows as soon as one of the two patterns recurs. Here both patterns are asked for.

A prime is positive and 0 is in both sets, so `x` can be taken to be a natural number.
-/

namespace OMA.S_oeis_a031172_c2

/-- The first admissible set of 11 numbers with diameter 36. -/
def H₁ : Finset ℕ := {0, 4, 6, 10, 16, 18, 24, 28, 30, 34, 36}

/-- The second admissible set of 11 numbers with diameter 36. -/
def H₂ : Finset ℕ := {0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36}

/-- Each of the two patterns consists of primes for infinitely many `x`. -/
theorem main :
    {x : ℕ | ∀ h ∈ H₁, (x + h).Prime}.Infinite ∧ {x : ℕ | ∀ h ∈ H₂, (x + h).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a031172_c2
