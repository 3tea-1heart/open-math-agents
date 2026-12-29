-- corrects: oeis-a104638
import Mathlib

/-!
# OEIS A104638: primes with exactly two odd digits

Source: https://oeis.org/A104638
Credit: Sudharsan Rajendiran

A104638(n) is the number of odd decimal digits of the `n`-th prime (offset 1), counted with
repetition. The question: is `a(n) = 2` for infinitely many `n`, that is, are there infinitely many
primes with exactly two odd digits?

What changed: the original statement was that there are infinitely many primes of the form
`10^k + 3`. This would give a positive answer, but refuting it would not answer the question.
-/

namespace OMA.S_oeis_a104638_c2

/-- A104638(n): the number of odd decimal digits of the `n`-th prime (`n ≥ 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.digits 10 (Nat.nth Nat.Prime (n - 1))).filter (fun d => d % 2 = 1)).length

/-- Infinitely many primes have exactly two odd digits. -/
theorem main : {n : ℕ | 1 ≤ n ∧ a n = 2}.Infinite := by
  sorry

end OMA.S_oeis_a104638_c2
