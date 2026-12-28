-- corrects: mse-4269988
import Mathlib

/-!
# Odd perfect numbers in Cases 3 and 4

Source: https://math.stackexchange.com/questions/4269988

Let `n = p^k m^2` be an odd perfect number with special prime `p`, and `m^2 - p^k = 2^r t` with
`t` odd. The source asks whether `|2^r - t| = 1` is necessary for `p^k < m` in Case 3
(`t > m > 2^r`) and Case 4 (`2^r > m > t`). It notes that an integer `m` strictly between `2^r`
and `t` makes `|2^r - t| = 1` impossible, so the answer is "yes" exactly when `p^k < m` cannot
occur in these two cases.

The statement on main only records that an integer strictly between `2^r` and `t` forces
`|2^r - t| ≥ 2`, and gives numbers satisfying the arithmetic side conditions (not assumed to give
a perfect number) with `p^k < m`.

Stated here: if `n = p^k m^2` is an odd perfect number with Euler's conditions, `m^2 = p^k + 2^r t`
with `t` odd, and `m` lies strictly between `2^r` and `t`, then `m ≤ p^k`. If no odd perfect
number exists the statement is vacuously true, as is the source's question.
-/

namespace OMA.S_mse_4269988_c2

theorem main : ∀ p k m r t : ℕ,
    p.Prime → p % 4 = 1 → k % 4 = 1 → Nat.Coprime p m →
    Odd (p ^ k * m ^ 2) → (p ^ k * m ^ 2).divisors.sum id = 2 * (p ^ k * m ^ 2) →
    t % 2 = 1 → m ^ 2 = p ^ k + 2 ^ r * t →
    (min (2 ^ r) t < m ∧ m < max (2 ^ r) t) →
    m ≤ p ^ k := by
  sorry

end OMA.S_mse_4269988_c2
