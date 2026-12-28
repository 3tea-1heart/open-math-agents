-- corrects: mo-315834
import Mathlib

/-!
# An explicit family of nonconvex functions with nonglobal local minima

Source: https://mathoverflow.net/questions/315834
Credit: @yhay81

The source asks for examples, hopefully parametric families, of nonconvex functions that are at least
twice differentiable, have a unique global minimum at the origin, have a few local minima which are
not global (preferably placed symmetrically around the origin), and have a bounded and Lipschitz
gradient.

The former edition asserts only that some function of one real variable has these properties. It names
no example and no family, and it does not treat functions of several variables.

This edition states that an explicit family has all the properties at once. The family is the one that
Karl Fabian proposes in an answer for two variables, with `c` sufficiently large, written here for
`n` variables: `-1 / (1 + ‖x‖ ^ 2) - (∏ i, cos (a i * x i)) * exp (-‖x‖ ^ 2 / c ^ 2)`.

Conventions
* The dimension `n` is any positive integer and the frequencies `a i` are any positive reals.
* For every `N ≥ 1` and all `c` beyond a bound depending on `n`, `a` and `N`, every nonzero integer
  vector `k` with entries of absolute value at most `N` gives a nonglobal local minimum in the open box
  with centre `2 * π * k i / a i` and half-widths `π / (2 * a i)`. These boxes are pairwise disjoint.
* The function is even, so its local minima are placed symmetrically around the origin.
-/

namespace OMA.S_mo_315834_c2

/-- The family, with frequencies `a` and width `c`. -/
noncomputable def f {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -1 / (1 + ‖x‖ ^ 2) - (∏ i, Real.cos (a i * x i)) * Real.exp (-‖x‖ ^ 2 / c ^ 2)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ a : Fin n → ℝ, (∀ i, 0 < a i) → ∀ N : ℕ, 1 ≤ N →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ContDiff ℝ 2 (f a c) ∧
      ¬ ConvexOn ℝ Set.univ (f a c) ∧
      (∀ x, x ≠ 0 → f a c 0 < f a c x) ∧
      (∀ x, f a c (-x) = f a c x) ∧
      (∀ k : Fin n → ℤ, k ≠ 0 → (∀ i, |k i| ≤ (N : ℤ)) →
        ∃ x : EuclideanSpace ℝ (Fin n),
          (∀ i, |x i - 2 * Real.pi * (k i : ℝ) / a i| < Real.pi / (2 * a i)) ∧
          IsLocalMin (f a c) x ∧ f a c 0 < f a c x) ∧
      (∃ M : ℝ, ∀ x, ‖gradient (f a c) x‖ ≤ M) ∧
      (∃ L : NNReal, LipschitzWith L (gradient (f a c))) := by
  sorry

end OMA.S_mo_315834_c2
