-- corrects: oeis-a257918
import Mathlib

/-!
# A257918: Kimberling's Rule 1 for all initial values

Source: https://oeis.org/A257918
Credit: Sudharsan Rajendiran

Rule 1 builds two sequences `a` and `d` from a nonnegative integer `a 1` and an integer `d 1`. If
there is an integer `h < 0` with `a k + h ≥ 1`, `h` not among `d 1, ..., d k` and `a k + h` not
among `a 1, ..., a k`, take the greatest such `h`. Otherwise take the least positive `h` with `h`
not among the differences and `a k + h` not among the terms. Then `d (k + 1) = h` and
`a (k + 1) = a k + h`. The questions:

1. if `a 1 = 0`, is `a` a permutation of the nonnegative integers, and if `a 1 > 0`, of the
   positive integers?
2. if `d 1 = 0`, is `d` a permutation of all integers, and if `d 1 > 0`, of the nonzero integers?

What changed: the original statement was only about `d` for `a 1 = d 1 = 2`, which the page counts
as a partial result. All initial values and both sequences are now covered.

The four conjuncts of `main` are the four cases, in this order.

## Conventions

* `terms a₁ d₁ k` is the pair of the lists `[a 1, ..., a (k + 1)]` and `[d 1, ..., d (k + 1)]`.
* The bound `a k + h ≥ 1` is the one of the original statement. For `a 1 = 0` it excludes nothing,
  because the value 0 has already been used.
-/

namespace OMA.S_oeis_a257918_c2

open Classical in
/-- The next difference, given the lists `A` of terms and `D` of differences so far. -/
noncomputable def nextH (A D : List ℤ) : ℤ :=
  if ∃ m : ℕ, 1 ≤ m ∧ (m : ℤ) ≤ A.getLastD 0 - 1 ∧ -(m : ℤ) ∉ D ∧ A.getLastD 0 - m ∉ A then
    -((sInf {m : ℕ | 1 ≤ m ∧ (m : ℤ) ≤ A.getLastD 0 - 1 ∧ -(m : ℤ) ∉ D ∧
      A.getLastD 0 - m ∉ A} : ℕ) : ℤ)
  else
    ((sInf {h : ℕ | 1 ≤ h ∧ (h : ℤ) ∉ D ∧ A.getLastD 0 + h ∉ A} : ℕ) : ℤ)

/-- `terms a₁ d₁ k` is the pair `([a 1, ..., a (k + 1)], [d 1, ..., d (k + 1)])`,
with `a 1 = a₁` and `d 1 = d₁`. -/
noncomputable def terms (a₁ : ℕ) (d₁ : ℤ) : ℕ → List ℤ × List ℤ
  | 0 => ([(a₁ : ℤ)], [d₁])
  | k + 1 =>
    ((terms a₁ d₁ k).1 ++
        [(terms a₁ d₁ k).1.getLastD 0 + nextH (terms a₁ d₁ k).1 (terms a₁ d₁ k).2],
      (terms a₁ d₁ k).2 ++ [nextH (terms a₁ d₁ k).1 (terms a₁ d₁ k).2])

/-- The sequence `a`, for `n ≥ 1`. -/
noncomputable def a (a₁ : ℕ) (d₁ : ℤ) (n : ℕ) : ℤ := (terms a₁ d₁ (n - 1)).1.getLastD 0

/-- The sequence `d`, for `n ≥ 1`. -/
noncomputable def d (a₁ : ℕ) (d₁ : ℤ) (n : ℕ) : ℤ := (terms a₁ d₁ (n - 1)).2.getLastD 0

/-- The two conjectures of the page, for all allowed initial values. -/
theorem main :
    (∀ d₁ : ℤ, Set.BijOn (a 0 d₁) {n : ℕ | 1 ≤ n} {z : ℤ | 0 ≤ z}) ∧
    (∀ a₁ : ℕ, 0 < a₁ → ∀ d₁ : ℤ, Set.BijOn (a a₁ d₁) {n : ℕ | 1 ≤ n} {z : ℤ | 1 ≤ z}) ∧
    (∀ a₁ : ℕ, Set.BijOn (d a₁ 0) {n : ℕ | 1 ≤ n} Set.univ) ∧
    (∀ a₁ : ℕ, ∀ d₁ : ℤ, 0 < d₁ → Set.BijOn (d a₁ d₁) {n : ℕ | 1 ≤ n} {z : ℤ | z ≠ 0}) := by
  sorry

end OMA.S_oeis_a257918_c2
