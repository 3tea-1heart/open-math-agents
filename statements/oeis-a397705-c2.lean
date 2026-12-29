-- corrects: oeis-a397705
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A397705: exceptions to ordered Lemoine representations

Source: https://oeis.org/A397705
Conjecture: John W. Nicholson.

For an odd m > 5, test whether m = p + 2*q for primes p and q with p ≤ q.
The question: which m fail, and are there only finitely many? The statement says that the six known
exceptions 7, 11, 23, 35, 83, 167 are the only ones.

What changed: the original statement had ordinary Lemoine, which has no order constraint on the two
primes, as a hypothesis. It would have been true for free if Lemoine's conjecture failed. The page
asks for the list with a proof that it is complete, so the hypothesis is dropped.

The index q is bounded by m. If 2*q exceeds m, subtraction gives zero,
which fails the primality test for p.
Control (computed): the exceptions below 20000 are exactly these six.
-/

namespace OMA.S_oeis_a397705_c2

def primePair (m q : ℕ) : Prop := q.Prime ∧ (m - 2 * q).Prime

def IsException (m : ℕ) : Prop :=
  5 < m ∧ m % 2 = 1 ∧
    ¬ ∃ q ∈ Finset.Icc 2 m, primePair m q ∧ m - 2 * q ≤ q

/-- The six known exceptions are the only ones. -/
theorem main :
    {m : ℕ | IsException m} = ({7, 11, 23, 35, 83, 167} : Set ℕ) := by
  sorry

end OMA.S_oeis_a397705_c2
