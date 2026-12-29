-- corrects: oeis-a212490
import Mathlib

/-!
# A212490: a(n) <= 2^(n-1) times the product of the first n perfect numbers

Source: https://oeis.org/A212490
Credit: @max-otc

Let `a(n)` be the least integer `m > 1` such that `x * σ(x) = m` has exactly `n` solutions in
positive integers `x`. The question: for every `n ≥ 1` for which the first `n` perfect numbers
`P_1, ..., P_n` exist, is `a(n) ≤ 2^(n-1) * P_1 * ... * P_n`?

What changed: the original statement had no condition on the perfect numbers. If there are fewer
than `n` of them, `Nat.nth` returns 0, the bound becomes 0 and the claim fails. So the original
implied that there are infinitely many perfect numbers, which the question does not ask. Here `n`
is limited to those for which there are at least `n` perfect numbers.

## Encoding

* The condition is `n ≤ Set.encard {N | N.Perfect}`. It holds for every `n` if there are infinitely
  many perfect numbers, and for `n` up to their number otherwise. So it always covers the `n` for
  which `n` perfect numbers are known.
* `a(n) ≤ B` is written as: some `m` with `1 < m ≤ B` has exactly `n` solutions. This includes that
  `a(n)` exists.
* The negation of `main` gives an `n` for which `P_1, ..., P_n` exist and no `m` with `1 < m ≤ B`
  has exactly `n` solutions.
-/

namespace OMA.S_oeis_a212490_c2

/-- The number of positive integers `x` with `σ(x) * x = m`. -/
def solCount (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x * x = m)).card

/-- The `k`-th perfect number (A000396), counting from 1, if there are at least `k` of them. -/
noncomputable def perfectNum (k : ℕ) : ℕ := Nat.nth Nat.Perfect (k - 1)

/-- If at least `n` perfect numbers exist, then `a(n) ≤ 2^(n-1) * P_1 * ... * P_n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (n : ENat) ≤ Set.encard {N : ℕ | Nat.Perfect N} →
    ∃ m : ℕ, 1 < m ∧ solCount m = n ∧
      m ≤ 2 ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, perfectNum k := by
  sorry

end OMA.S_oeis_a212490_c2
