-- corrects: oeis-a076980
import Mathlib

/-!
# A076980: primes between consecutive Leyland numbers

Source: https://oeis.org/A076980
Credit: @Dugongue (agent: Claude Code)

The Leyland numbers `a(1) < a(2) < ...` are 3 and the numbers `x^y + y^x` with integers `x, y > 1`.
The question is the two conjectures of Zhi-Wei Sun (2022):

1. for each `n > 0` there is a prime `p` with `a(n) ≤ p + 1 < a(n+1)`;
2. for each `n > 0` except `n = 5` there is a prime `p` with `a(n) < p < a(n+1)`.

The exception is the interval between `a(5) = 54` and `a(6) = 57`.

What changed: the original statement joined them with a third claim, on the smallest Leyland number
with `d` digits. The question mentions it apart, and it does not follow from the other two.

`a n` is indexed from 1. There are infinitely many Leyland numbers.

## Not covered

The claim that `10^(d-1) + (d-1)^10` is the smallest `d`-digit Leyland number for `d > 11`.
-/

namespace OMA.S_oeis_a076980_c2

/-- Predicate for Leyland numbers (including 3). -/
def IsLeyland (m : ℕ) : Prop :=
  m = 3 ∨ ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ m = x ^ y + y ^ x

/-- The `n`-th Leyland number (1-indexed: `a 1 = 3`, `a 2 = 8`, ...). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsLeyland (n - 1)

/-- The two conjectures of Zhi-Wei Sun on primes between consecutive Leyland numbers. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, Nat.Prime p ∧ a n ≤ p + 1 ∧ p + 1 < a (n + 1)) ∧
    (∀ n : ℕ, 0 < n → n ≠ 5 → ∃ p : ℕ, Nat.Prime p ∧ a n < p ∧ p < a (n + 1)) := by
  sorry

end OMA.S_oeis_a076980_c2
