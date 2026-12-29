-- corrects: oeis-a057812
import Mathlib

/-!
# A057812: an unconditional bound a(n) < (8 + o(1)) n for the n-th k with pi(k) odd

Source: https://oeis.org/A057812

Let `a(n)` be the `n`-th positive integer `k` such that `π(k)`, the number of primes up to `k`, is
odd. The question: prove, without any hypothesis, the bound `a(n) < 8n + o(1)`, which is known only
under the Hardy-Littlewood prime tuples conjecture.

What changed: the original statement contained only the two known results, the bound with 64 and the
bound with 8 under the prime tuples conjecture. Here the bound with 8 is stated without hypothesis.

## Conventions

* The error term is copied in the question from the source, with the remark that `o(n)` is probably
  meant. `main` uses this reading: for every `ε > 0`, `a(n) ≤ (8 + ε) n` for all large `n`.
* `a n` is indexed from 1, and `a 0 = a 1`. The set of these `k` is infinite.

## Not covered

An unconditional bound with a constant between 8 and 64, which the question also accepts.
-/

namespace OMA.S_oeis_a057812_c2

open Filter

/-- The `n`-th positive integer whose `pi` is odd. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ Odd (Nat.primeCounting k)) (n - 1)

/-- For every `ε > 0`, `a(n) ≤ (8 + ε) n` for all large `n`. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (8 + ε) * n := by
  sorry

end OMA.S_oeis_a057812_c2
