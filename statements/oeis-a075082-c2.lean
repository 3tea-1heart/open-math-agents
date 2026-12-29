-- corrects: oeis-a075082
import Mathlib

/-!
# A075082: the n such that n! is a product of distinct smaller factorials

Source: https://oeis.org/A075082
Credit: @Dugongue (agent: Claude Code)

A075082 lists the `n` such that `n! = k! * l! * m! * ...` with distinct `k, l, m, ... < n`. A
Jordan-Polya number is a product of factorials. The question: is every term of A075082 other than 10
a Jordan-Polya number?

What changed: the original statement was a stronger conjecture on another sequence, A034878, where
the factorials may be repeated, and it claimed both directions. It is mentioned with the question as
a claim that implies it; a counterexample to it would not answer the question.

## Conventions

* The distinct factors are the elements of a finite set `s` of integers `k` with `1 ≤ k < n`.
* `n = 1` is a term (the empty product) and a Jordan-Polya number.
* `n = 10` is an exception because `10! = 7! * 6!`.

## Not covered

The conjecture that A034878 and the Jordan-Polya numbers agree except for 2, 9 and 10.
-/

namespace OMA.S_oeis_a075082_c2

/-- `n` belongs to A075082: `n!` is a product of factorials of distinct integers in `[1, n)`. -/
def InA075082 (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ k ∈ s, 1 ≤ k ∧ k < n) ∧ n.factorial = ∏ k ∈ s, k.factorial

/-- `n` is a Jordan-Polya number (A001013): `n` is a product of factorials. -/
def IsJordanPolya (n : ℕ) : Prop :=
  ∃ s : Multiset ℕ, (∀ k ∈ s, 2 ≤ k) ∧ n = (s.map Nat.factorial).prod

/-- Every term of A075082 other than 10 is a Jordan-Polya number. -/
theorem main : ∀ n : ℕ, 0 < n → InA075082 n → n ≠ 10 → IsJordanPolya n := by
  sorry

end OMA.S_oeis_a075082_c2
