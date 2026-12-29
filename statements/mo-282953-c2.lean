-- corrects: mo-282953
import Mathlib

/-!
# Is every univariate P-recurrence the diagonal of a constant coefficient recurrence?

Source: https://mathoverflow.net/questions/282953
Credit: @yhay81

The question: is every univariate P-recurrence the diagonal of a constant coefficient multivariate
recurrence? The former edition stated only the recurrence of the Delannoy numbers, the example in
the question, for `2 ≤ n ≤ 40`. This edition states an answer to the question itself.

A constant coefficient recurrence in `d` variables is
`D n = ∑ h ∈ H, c h * D (n - h)` for all `n ≥ s` (coordinatewise), with `H` a finite set of integer
shifts (negative coordinates allowed) such that unfolding the recurrence always stops. The values
of `D` at the points `n` with `¬ s ≤ n` are the boundary data (points with a negative coordinate
are included; a function given only on `ℕ^d` is extended by `0`). In the example, `d = 2`,
`s = (1, 1)`, `H = {(1, 0), (1, 1), (0, 1)}`, and `D = 1` at the points with `m = 0` or `n = 0`.

The question does not say which boundary data are allowed, and the answer depends on it:
* with arbitrary boundary data, every sequence is the diagonal of a solution of the recurrence of
  the example (first part of `main`);
* with boundary data of at most exponential growth, which includes constant data as in the example,
  the answer is no, for every number of variables (second part of `main`).

The factorials as a counterexample were named by Ira Gessel in a comment, for diagonals of rational
functions. Bruno Salvy pointed out in a comment that a single constant coefficient recurrence can
have solutions that are not D-finite (the knight walk); such recurrences are included here.
The request for pointers or references is not treated.
-/

namespace OMA.S_mo_282953_c2

/-- `u` satisfies a P-recurrence: `p 0 (n) u(n) + ... + p r (n) u(n + r) = 0` for all `n`, with
polynomial coefficients and `p r ≠ 0`. -/
def IsPRecursive (u : ℕ → ℂ) : Prop :=
  ∃ (r : ℕ) (p : ℕ → Polynomial ℂ), p r ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (r + 1), (p i).eval (n : ℂ) * u (n + i) = 0

/-- `D` satisfies the constant coefficient recurrence `D n = ∑ h ∈ H, c h * D (n - h)` at all
points `n ≥ s`, and computing a value by unfolding the recurrence always ends at boundary points
(points `n` with `¬ s ≤ n`) after finitely many steps. -/
def IsConstCoeffRec {d : ℕ} (H : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (s : Fin d → ℤ)
    (D : (Fin d → ℤ) → ℂ) : Prop :=
  WellFounded (fun m n : Fin d → ℤ => s ≤ n ∧ ∃ h ∈ H, m = n - h) ∧
    ∀ n, s ≤ n → D n = ∑ h ∈ H, c h * D (n - h)

/-- The boundary data (values at points `n` with `¬ s ≤ n`) grow at most exponentially. -/
def ExpBoundary {d : ℕ} (s : Fin d → ℤ) (D : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ C K : ℝ, ∀ n, ¬ s ≤ n → ‖D n‖ ≤ C * K ^ (∑ i, (n i).natAbs)

/-- `u` is the diagonal `u n = D (n, ..., n)` of a constant coefficient recurrence in some number
`d` of variables, with boundary data of at most exponential growth. -/
def IsDiagonal (u : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (H : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (s : Fin d → ℤ)
    (D : (Fin d → ℤ) → ℂ),
    IsConstCoeffRec H c s D ∧ ExpBoundary s D ∧ ∀ n : ℕ, u n = D (fun _ => (n : ℤ))

theorem main :
    (∀ u : ℕ → ℂ, ∃ D : ℕ → ℕ → ℂ,
      (∀ m n, D (m + 1) (n + 1) = D m (n + 1) + D m n + D (m + 1) n) ∧ ∀ n, u n = D n n) ∧
    ¬ ∀ u : ℕ → ℂ, IsPRecursive u → IsDiagonal u := by sorry

end OMA.S_mo_282953_c2
