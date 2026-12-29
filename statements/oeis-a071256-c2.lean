-- corrects: oeis-a071256
import Mathlib

/-!
# A071256: the least multiple of n between twin primes

Source: https://oeis.org/A071256
Credit: @Dugongue (agent: Claude Code)

Let `a(n)` be the least positive multiple `m` of `n` such that `m - 1` and `m + 1` are both prime.
The question: does `a(n)` exist for every `n ≥ 1`, and is the upper limit of `a(n) / n^2` a constant
`C` with `0 < C < 1`?

What changed: the original statement did not ask that `a(n)` exists. An `n` without any such
multiple counted as `a(n) = 0`. Here the existence is part of the claim, as in the question.

## Conventions

* The quotient is also required to be bounded above, because Lean gives the upper limit of an
  unbounded sequence a value without meaning.
* The existence for every `n` implies that there are infinitely many twin primes.
-/

namespace OMA.S_oeis_a071256_c2

open Filter

/-- The positive multiples of `n` between twin primes. -/
def candidates (n : ℕ) : Set ℕ := {m : ℕ | 1 ≤ m ∧ n ∣ m ∧ (m - 1).Prime ∧ (m + 1).Prime}

/-- The least of them. -/
noncomputable def a (n : ℕ) : ℕ := sInf (candidates n)

/-- `a(n)` exists for every `n ≥ 1`, and the upper limit of `a(n) / n^2` is finite and in
`(0, 1)`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (candidates n).Nonempty) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) ∧
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧ limsup (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) atTop = C := by
  sorry

end OMA.S_oeis_a071256_c2
