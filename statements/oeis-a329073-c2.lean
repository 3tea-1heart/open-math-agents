-- corrects: oeis-a329073
import Mathlib

/-!
# A329073: Sun's sums with `T_k(4,1) T_k(1,-1)^2`

Source: https://oeis.org/A329073
Credit: Sudharsan Rajendiran

Let `T_k(b,c)` be the coefficient of `x^k` in `(x^2 + b x + c)^k`, and `a n = (1 / n) * ∑ k < n,
(40 k + 13) (-1)^k 50^(n-1-k) T_k(4,1) T_k(1,-1)^2`. The question has three claims (Conjecture 1
of the page):

1. `a n` is a positive integer for every `n > 0`;
2. `a n` is odd if and only if `n` is a power of two;
3. the series of `(40 k + 13) / (-50)^k * T_k(4,1) T_k(1,-1)^2` has the sum `55 √15 / (9 π)`.

What changed: the original statement also contained congruences modulo `p^2` for all primes `p`,
which the page does not ask, and the related Conjecture 2 on another sequence. They are left out.

Each claim can be answered separately: the three conjuncts are the three claims, in this order.

`T k b c` is computed as a coefficient of a polynomial over `ℤ`, and `a n` in `ℚ`.
-/

namespace OMA.S_oeis_a329073_c2

open Polynomial in
/-- `T_k(b,c)`: the coefficient of `x^k` in `(x^2 + b x + c)^k`. -/
noncomputable def T (k : ℕ) (b c : ℤ) : ℤ := ((X ^ 2 + C b * X + C c) ^ k).coeff k

/-- The common factor `T_k(4,1) T_k(1,-1)^2`. -/
noncomputable def U (k : ℕ) : ℤ := T k 4 1 * T k 1 (-1) ^ 2

/-- A329073(n), computed in `ℚ`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ k ∈ Finset.range n,
    (40 * (k : ℚ) + 13) * (-1) ^ k * 50 ^ (n - 1 - k) * (U k : ℚ)

/-- The three claims of Conjecture 1. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ a n = m) ∧
    (∀ n : ℕ, 0 < n → ∀ m : ℤ, a n = m → (Odd m ↔ ∃ j : ℕ, n = 2 ^ j)) ∧
    HasSum (fun k : ℕ => (40 * (k : ℝ) + 13) / (-50 : ℝ) ^ k * (U k : ℝ))
      (55 * Real.sqrt 15 / (9 * Real.pi)) := by
  sorry

end OMA.S_oeis_a329073_c2
