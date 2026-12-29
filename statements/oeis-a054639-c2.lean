-- corrects: oeis-a054639
import Mathlib

/-!
# A054639: Asymptotic growth of Queneau numbers

Source: https://oeis.org/A054639
Credit: @Dugongue

A Queneau number is a positive integer `n` such that the Queneau-Daniel permutation
`{1, 2, 3, ..., n} -> {n, 1, n-1, 2, n-2, 3, ...}` has order `n`. Let `a n` be the `n`-th one. The
question: are there constants `0 < c < C` with `c n log n ≤ a n ≤ C n log n` for all large `n`?

What changed: the original statement was the further question of the page, that
`a n / (n log n)` has a positive limit. That claim is stronger, and refuting it would not answer
the main question.

Conventions:
- On `Fin n` (0-indexed), the Queneau-Daniel permutation sends even `i` to `n - 1 - i / 2`
  and odd `i` to `i / 2`.
- `n` is a Queneau number iff this map has exact order `n` under iteration.
- The sequence starts at index 1: `a 1 = 1`, `a 2 = 2`, `a 3 = 3`, `a 4 = 5`.
-/

namespace OMA.S_oeis_a054639_c2

/-- The Queneau-Daniel map on `Fin n`. -/
def queneauStep (n : ℕ) (i : Fin n) : Fin n :=
  if i.val % 2 = 0 then ⟨n - 1 - i.val / 2, by omega⟩
  else ⟨i.val / 2, by omega⟩

/-- `n` is a Queneau number: the Queneau-Daniel permutation on `Fin n` has exact order `n`. -/
def IsQueneau (n : ℕ) : Prop :=
  0 < n ∧
  (∀ k : ℕ, 0 < k → k < n → ∃ i : Fin n, Nat.iterate (queneauStep n) k i ≠ i) ∧
  (∀ i : Fin n, Nat.iterate (queneauStep n) n i = i)

/-- The `n`-th Queneau number, for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth IsQueneau (n - 1)

/-- `a n` has the order of magnitude of `n log n`. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * ((n : ℝ) * Real.log n) ≤ (a n : ℝ) ∧ (a n : ℝ) ≤ C * ((n : ℝ) * Real.log n) := by
  sorry

end OMA.S_oeis_a054639_c2
