-- corrects: mo-447673
import Mathlib

/-!
# The number of roots of a sum of real square roots

Source: https://mathoverflow.net/questions/447673
Credit: @yhay81

The source takes a_1 < b_1 < a_2 < b_2 < ... < a_n < b_n and real k_1, ..., k_n, and asks how many
roots the function f(x) = ∑ k_i √(x - a_i) on x ≥ a_n, or the function
g(x) = ∑ k_i (√(x - a_i) - √(x - b_i)) on x ≥ b_n, can have. Both functions are treated here, for
every n ≥ 1 and every admissible choice of the points.

* f with n = 1: exactly one root.
* f with n ≥ 2: at most n - 1 roots, and each of the numbers 0, 1, ..., n - 1 occurs.
* g with n ≥ 1: at most n - 1 roots, and each of the numbers 0, 1, ..., n - 1 occurs.

In both cases the maximum n - 1 also occurs with all k_i different from zero.

Conventions: roots are counted as distinct real points of the stated half-line, without multiplicity.
The coefficients are not all zero, since otherwise the function vanishes identically. As the points
increase, `∀ i, a i ≤ x` says x ≥ a_n, and `∀ i, b i ≤ x` says x ≥ b_n.

The former edition states only the case n = 1 of f. Not treated: the variant with complex a_i, k_i
and complex roots, which the asker raises in the comments.

In the source, Richard Stanley's comment and the asker's answer bound the number of roots of f by
eliminating the radicals. The proof here uses Rolle's theorem instead.
-/

namespace OMA.S_mo_447673_c2

/-- The roots of f(x) = ∑ k_i √(x - a_i) on the half-line x ≥ a_n. -/
def rootsF {n : ℕ} (a k : Fin n → ℝ) : Set ℝ :=
  {x | (∀ i, a i ≤ x) ∧ ∑ i, k i * √(x - a i) = 0}

/-- The roots of g(x) = ∑ k_i (√(x - a_i) - √(x - b_i)) on the half-line x ≥ b_n. -/
def rootsG {n : ℕ} (a b k : Fin n → ℝ) : Set ℝ :=
  {x | (∀ i, b i ≤ x) ∧ ∑ i, k i * (√(x - a i) - √(x - b i)) = 0}

theorem main :
    ∀ (n : ℕ) (a b : Fin n → ℝ), 1 ≤ n → (∀ i, a i < b i) → (∀ i j, i < j → b i < a j) →
      (n = 1 → ∀ k : Fin n → ℝ, k ≠ 0 → (rootsF a k).encard = 1) ∧
      (2 ≤ n →
        (∀ k : Fin n → ℝ, k ≠ 0 → (rootsF a k).encard ≤ (n - 1 : ℕ)) ∧
        (∀ m : ℕ, m ≤ n - 1 → ∃ k : Fin n → ℝ, k ≠ 0 ∧ (rootsF a k).encard = m) ∧
        (∃ k : Fin n → ℝ, (∀ i, k i ≠ 0) ∧ (rootsF a k).encard = (n - 1 : ℕ))) ∧
      ((∀ k : Fin n → ℝ, k ≠ 0 → (rootsG a b k).encard ≤ (n - 1 : ℕ)) ∧
        (∀ m : ℕ, m ≤ n - 1 → ∃ k : Fin n → ℝ, k ≠ 0 ∧ (rootsG a b k).encard = m) ∧
        (∃ k : Fin n → ℝ, (∀ i, k i ≠ 0) ∧ (rootsG a b k).encard = (n - 1 : ℕ))) := by
  sorry

end OMA.S_mo_447673_c2
