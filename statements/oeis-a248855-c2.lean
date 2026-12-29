-- corrects: oeis-a248855
import Mathlib

/-!
# A248855: Firoozbakht's inequality for the primes p with p + 2d prime, d = 0, 1, 2, 3

Source: https://oeis.org/A248855

For `d ≥ 0` let `b_d(k)` be the `k`-th prime `p` (`k ≥ 1`) such that `p + 2d` is also prime. The
question: for `d = 0, 1, 2, 3`, is `b_d(k+1)^(1/(k+1)) ≤ b_d(k)^(1/k)` for every `k ≥ 1`? It
includes that each of the four sequences is infinite.

What changed: the original statement took every `d` and asked only that the inequality holds from
some index on. The question is about `d = 0, 1, 2, 3` and about every `k ≥ 1`.

## Encoding

* Raising both sides to the power `k * (k + 1)` gives `b_d(k+1)^k ≤ b_d(k)^(k+1)`, an inequality
  between natural numbers.
* The case `d = 0` is Firoozbakht's conjecture; its infinitude part is known.
* The negation of `main` gives a `d ≤ 3` for which the sequence is finite or the inequality fails
  for some `k`. It does not say anything about the other values of `d`.

## Not covered

Differences `2d` with `d ≥ 4`.
-/

namespace OMA.S_oeis_a248855_c2

/-- The primes `p` such that `p + 2d` is also prime. -/
def pairStarts (d : ℕ) : Set ℕ := {p : ℕ | p.Prime ∧ (p + 2 * d).Prime}

/-- The `k`-th element of `pairStarts d`, counting from 1. -/
noncomputable def pairPrime (d k : ℕ) : ℕ :=
  Nat.nth (fun p : ℕ => p ∈ pairStarts d) (k - 1)

/-- For `d = 0, 1, 2, 3` the sequence is infinite and `b_d(k)^(1/k)` never increases. -/
theorem main : ∀ d : ℕ, d ≤ 3 → (pairStarts d).Infinite ∧
    ∀ k : ℕ, 1 ≤ k → pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1) := by
  sorry

end OMA.S_oeis_a248855_c2
