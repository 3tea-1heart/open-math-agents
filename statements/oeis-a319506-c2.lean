-- corrects: oeis-a319506
import Mathlib

/-!
# A319506: numbers `2p` or `3p` between consecutive triangular numbers

Source: https://oeis.org/A319506
Credit: Sudharsan Rajendiran

Let `T k = k * (k + 1) / 2`. The three questions, with intervals open on the left and closed on
the right:

1. for `k ≥ 1`, does each of the intervals from `T (2k - 1)` to `T (2k + 1)` and from `T (2k)` to
   `T (2k + 2)` contain a number `2p` and a number `3q` with `p ≠ q` prime?
2. for `k ≥ 3`, does the interval from `T (k - 1)` to `T k` contain a number `2p` or `3p` with `p`
   prime?
3. for `k ≥ 2`, does the interval from `T (2k - 1)` to `T (2k)` contain a number `3p` with `p`
   prime?

What changed: the original statement contained a fourth claim, on numbers `2p` between `T (2k)`
and `T (2k + 1)`, which the page does not ask. It is left out.

The page treats the three conjectures separately: the conjuncts are in this order.
-/

namespace OMA.S_oeis_a319506_c2

/-- The triangular number `T(m)`. -/
def T (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Some number `c * p` with `p` prime lies in `(u, v]`. -/
def HasMul (c u v : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ u < c * p ∧ c * p ≤ v

/-- `(u, v]` contains `2 p` and `3 q` for some primes `p ≠ q`. -/
def HasPair (u v : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u < 2 * p ∧ 2 * p ≤ v ∧ u < 3 * q ∧ 3 * q ≤ v

/-- The three conjectures of the page. -/
theorem main :
    (∀ k : ℕ, 1 ≤ k →
      HasPair (T (2 * k - 1)) (T (2 * k + 1)) ∧ HasPair (T (2 * k)) (T (2 * (k + 1)))) ∧
    (∀ k : ℕ, 3 ≤ k → HasMul 2 (T (k - 1)) (T k) ∨ HasMul 3 (T (k - 1)) (T k)) ∧
    (∀ k : ℕ, 2 ≤ k → HasMul 3 (T (2 * k - 1)) (T (2 * k))) := by
  sorry

end OMA.S_oeis_a319506_c2
