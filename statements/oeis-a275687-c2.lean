-- corrects: oeis-a275687
import Mathlib

/-!
# OEIS A275687: First sexy-prime quadruple members at decimal length 10^n

Source: https://oeis.org/A275687

A sexy prime quadruple is a 4-tuple of primes (q, q+6, q+12, q+18). A275687(n) is the difference
between the smallest number with 10^n digits that is a member of such a quadruple and
10^(10^n - 1), or 0 if there is no such number. A133449 instead requires four consecutive primes
separated by 6, and records the first of them. The question: do the two searches give the same value
for every n ≥ 1?

What changed: the original statement also required that such a number exists for every n, which the
page does not ask. The value is now 0 when there is none. Both numbers are required to have 10^n
digits.

Conventions: `sInf` of the empty set is 0, and the subtraction in ℕ then gives 0. A least member is
never equal to 10^(10^n - 1), which is not prime, so the value 0 means that there is none. The page
writes the second value as A133449(10^(n-1)); it is taken here at the same number of digits, 10^n.
Control (computed): for n = 1 both values are 9561.
-/

namespace OMA.S_oeis_a275687_c2

def IsQuadrupleStart (p : ℕ) : Prop :=
  ∀ i < 4, (p + 6 * i).Prime

def IsQuadrupleMember (p : ℕ) : Prop :=
  ∃ first i : ℕ, i < 4 ∧ IsQuadrupleStart first ∧ p = first + 6 * i

def IsConsecutiveQuadrupleStart (p : ℕ) : Prop :=
  IsQuadrupleStart p ∧
    ∀ q : ℕ, p < q → q < p + 18 → q.Prime → q = p + 6 ∨ q = p + 12

/-- A275687(n): the least 10^n-digit member of a sexy prime quadruple, minus 10^(10^n - 1). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsQuadrupleMember p} -
    10 ^ (10 ^ n - 1)

/-- The same difference for the least 10^n-digit start of four consecutive primes separated
by 6. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {p : ℕ | 10 ^ (10 ^ n - 1) ≤ p ∧ p < 10 ^ (10 ^ n) ∧ IsConsecutiveQuadrupleStart p} -
    10 ^ (10 ^ n - 1)

theorem main : ∀ n : ℕ, 0 < n → a n = b n := by
  sorry

end OMA.S_oeis_a275687_c2
