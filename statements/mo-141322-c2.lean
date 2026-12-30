-- corrects: mo-141322
import Mathlib

/-!
# Eigenvalues of the zero-diagonal tridiagonal matrix with off-diagonal a, a^2, ..., a^2

Source: https://mathoverflow.net/questions/141322
Credit: @yhay81

The source looks for a formula for the eigenvalues, as a function of `n`, of the `n x n` symmetric
tridiagonal matrix with zero diagonal and off-diagonal entries `a, a^2, ..., a^2`, or at least for a
simplification. The former edition states only the characteristic polynomials for `n = 3` and `n = 4`.

This edition treats every `n ≥ 2` and every real `a ≠ 0`. It describes all eigenvalues
`lam 1 > ... > lam n`. This is a simplification, not a closed expression in `n`, `k` and `a`: each
eigenvalue is found from one scalar equation, as follows.

* for `1 < k < n`, `lam k = 2 a^2 cos θ`, where `θ` is the only solution of
  `a^2 sin((n+1)θ) = (1 - a^2) sin((n-1)θ)` with `(k-1)π/n < θ < kπ/n`;
* `lam n = - lam 1`, and `lam 1` is given by the same rule (with `k = 1`) if `2 n a^2 > n - 1`,
  equals `2 a^2` if `2 n a^2 = n - 1`, and equals `2 a^2 cosh t` if `2 n a^2 < n - 1`, where `t` is the
  only positive solution of `a^2 sinh((n+1)t) = (1 - a^2) sinh((n-1)t)`.

The excluded cases are `n = 1`, where the matrix has no off-diagonal entry, and `a = 0`, the zero matrix.
In a comment to the source, loup blanc gives the approximation `2 a^2 cos(kπ/(n+1))` for large `n`;
this edition does not treat it.
-/

namespace OMA.S_mo_141322_c2

/-- The `n x n` symmetric tridiagonal matrix with zero diagonal, whose off-diagonal entries are
`a` in the first place and `a ^ 2` in all the others (rows and columns are numbered from `0`). -/
def A (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) + 1 = j then (if (i : ℕ) = 0 then a else a ^ 2)
    else if (j : ℕ) + 1 = i then (if (j : ℕ) = 0 then a else a ^ 2)
    else 0

/-- The trigonometric equation for the angle `θ`. -/
def TrigEq (n : ℕ) (a θ : ℝ) : Prop :=
  a ^ 2 * Real.sin ((n + 1) * θ) = (1 - a ^ 2) * Real.sin ((n - 1) * θ)

/-- The hyperbolic equation for `t`. -/
def HypEq (n : ℕ) (a t : ℝ) : Prop :=
  a ^ 2 * Real.sinh ((n + 1) * t) = (1 - a ^ 2) * Real.sinh ((n - 1) * t)

/-- `x = 2 a ^ 2 cos θ`, where `θ` is the only solution of the trigonometric equation strictly
between `(k - 1) π / n` and `k π / n`. -/
def IsTrigValue (n : ℕ) (a : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  ∃ θ ∈ Set.Ioo (((k : ℝ) - 1) * Real.pi / n) ((k : ℝ) * Real.pi / n),
    (∀ φ ∈ Set.Ioo (((k : ℝ) - 1) * Real.pi / n) ((k : ℝ) * Real.pi / n),
      TrigEq n a φ ↔ φ = θ) ∧
    x = 2 * a ^ 2 * Real.cos θ

theorem main : ∀ (n : ℕ) (a : ℝ), 2 ≤ n → a ≠ 0 →
    ∃ lam : ℕ → ℝ,
      StrictAntiOn lam (Set.Icc 1 n) ∧
      {x : ℝ | Module.End.HasEigenvalue (Matrix.toLin' (A n a)) x} = lam '' Set.Icc 1 n ∧
      (∀ k : ℕ, 1 < k → k < n → IsTrigValue n a k (lam k)) ∧
      lam n = -lam 1 ∧
      ((n : ℝ) - 1 < 2 * n * a ^ 2 → IsTrigValue n a 1 (lam 1)) ∧
      (2 * n * a ^ 2 = (n : ℝ) - 1 → lam 1 = 2 * a ^ 2) ∧
      (2 * n * a ^ 2 < (n : ℝ) - 1 →
        ∃ t : ℝ, 0 < t ∧ (∀ s : ℝ, 0 < s → (HypEq n a s ↔ s = t)) ∧
          lam 1 = 2 * a ^ 2 * Real.cosh t) := by
  sorry

end OMA.S_mo_141322_c2
