-- corrects: oeis-a390117
import Mathlib

/-!
# A390117: least `m > 1` such that `m * n + 1` is prime

Source: https://oeis.org/A390117
Credit: @azmiozgen

Let `a n` be the least integer `m > 1` such that `m * n + 1` is prime. The question: is
`a n ≤ 2 * √(n + 6)` for every `n ≥ 1`?

What changed: the original statement also contained a second conjecture, on `m * n - 1`, which the
page does not ask. It is left out.

For `n ≥ 1` such an `m` exists by Dirichlet's theorem, so `sInf` is not taken over the empty set.
-/

namespace OMA.S_oeis_a390117_c2

/-- A390117(n): the least `m > 1` with `m * n + 1` prime. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 1 < m ∧ (m * n + 1).Prime}

/-- The bound of the page holds for every `n ≥ 1`. -/
theorem main :
    ∀ n : ℕ, 0 < n → (a n : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) + 6) := by
  sorry

end OMA.S_oeis_a390117_c2
