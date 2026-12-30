-- corrects: oeis-a200324
import Mathlib

/-!
# A200324: does Andrica's conjecture imply sqrt(p_{n+1}) - sqrt(p_n) < 1/5 for large n?

Source: https://oeis.org/A200324
Credit: @stoyanov-x

Let `p_n` be the `n`-th prime and `a(n) = ⌊10 * (sqrt(p_{n+1}) - sqrt(p_n))⌋`. The question: if
Andrica's conjecture is true, that is, if `sqrt(p_{n+1}) - sqrt(p_n) < 1` for every `n ≥ 1`, is
`a(n) ≤ 1` for all sufficiently large `n`?

What changed: the original statement left out the hypothesis that Andrica's conjecture is true.
Here it is assumed, as in the question.

## Conventions

* `prime 0 = 2`, so the index is shifted by one. The hypothesis covers every index from 0, that is,
  every pair of consecutive primes.
* `a(n) ≤ 1` means `sqrt(p_{n+1}) - sqrt(p_n) < 1/5`.
* A proof of the bound without the hypothesis also proves `main`.
* A disproof of `main` has to prove Andrica's conjecture, or assume it, and show that `a(n) ≥ 2`
  for infinitely many `n`. If Andrica's conjecture is false, `main` holds trivially.
-/

namespace OMA.S_oeis_a200324_c2

/-- The `n`-th prime, counting from `prime 0 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime n

/-- `⌊10 * (sqrt(prime (n+1)) - sqrt(prime n))⌋`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊(10 : ℝ) * (Real.sqrt (prime (n + 1) : ℝ) - Real.sqrt (prime n : ℝ))⌋

/-- Andrica's conjecture: `sqrt(prime (n+1)) - sqrt(prime n) < 1` for every `n`. -/
def Andrica : Prop :=
  ∀ n : ℕ, Real.sqrt (prime (n + 1) : ℝ) - Real.sqrt (prime n : ℝ) < 1

/-- If Andrica's conjecture is true, then `a n ≤ 1` for all large `n`. -/
theorem main : Andrica → ∀ᶠ n : ℕ in Filter.atTop, a n ≤ 1 := by
  sorry

end OMA.S_oeis_a200324_c2
