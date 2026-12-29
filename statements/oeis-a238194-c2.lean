-- corrects: oeis-a238194
import Mathlib

/-!
# A238194: the n ≤ 1000 for which n^n + (-1)^n (n-1)^(n-1) is not squarefree

Source: https://oeis.org/A238194
Credit: Sudharsan Rajendiran

Let `D(n) = n^n + (-1)^n (n-1)^(n-1)` for `n ≥ 2`. The question: for exactly which `n ≤ 1000` is
`D(n)` not squarefree? The conjectured answer is 130, 257, 487, 528, 815 and 897.

What changed: the original statement gave the list up to 7101. A missed value between 1001 and 7101
would have refuted it without answering the question, which stops at 1000.

## Conventions

* `D(n)` is an integer, denoted `v n`. The statement starts at `n = 2`.
* `83^2` divides `D(130)`, and `59^2` divides `D(n)` for the five other values. The open part is
  that `D(n)` is squarefree for the 993 other values.

## Not covered

The other question of the source: whether the proportion of the `n ≤ x` with `D(n)` squarefree tends
to 0.9934466...
-/

namespace OMA.S_oeis_a238194_c2

/-- The number n^n + (-1)^n (n-1)^(n-1), as an integer. -/
def v (n : ℕ) : ℤ := (n : ℤ) ^ n + (-1) ^ n * ((n : ℤ) - 1) ^ (n - 1)

/-- The six conjectured values up to 1000. -/
def listed : Finset ℕ := {130, 257, 487, 528, 815, 897}

/-- For `2 ≤ n ≤ 1000`, `D(n)` is not squarefree exactly for the six listed values. -/
theorem main : ∀ n : ℕ, 2 ≤ n → n ≤ 1000 → (¬ Squarefree (v n) ↔ n ∈ listed) := by
  sorry

end OMA.S_oeis_a238194_c2
