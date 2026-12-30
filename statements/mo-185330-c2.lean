-- corrects: mo-185330
import Mathlib

/-!
# Behavior of elementary symmetric polynomials near zero sets

Source: https://mathoverflow.net/questions/185330
Credit: @yhay81

Write sigma_k(x) for the k-th elementary symmetric function of the coordinates of x in R^n. The
source recalls that sigma_k(x) = sigma_{k+1}(x) = 0 exactly when some n-k+1 coordinates of x vanish,
and asks for a quantitative form: can one explicitly find a function f(e1, e2) such that for every
point x of the unit sphere of R^n with |sigma_k(x)| < e1 and |sigma_{k+1}(x)| < e2, some n-k+1
coordinates of x are bounded in absolute value by f(e1, e2)? How close is x to the common zero set?

The former edition stated only the recalled fact about exact zeros, for n at most 4.

This edition states, for all n and k with 1 <= k < n, that the explicit function `bound n k` below
has the requested property. Since the constant 1 would also bound every coordinate, two further
clauses are included: `bound n k` tends to 0 as (e1, e2) tends to (0, 0), and for k >= 2 it is
optimal up to a constant factor c > 0 depending on n and k only, for all e1, e2 in (0, 1]: there is
a point satisfying the hypotheses for which no n-k+1 coordinates are all smaller in absolute value
than c * bound n k e1 e2. For k = 1 no optimality is stated: there the sum of the squares of the
coordinates is sigma_1^2 - 2 sigma_2, so no point of the sphere satisfies the hypotheses when e1
and e2 are small.

Not treated: the growth estimate for sigma_{k+l} which the source gives as its motivation, and its
closing remark on zero sets of general polynomials.

The source page has no answer. The proof writes (k+1) (sigma_k^2 - sigma_{k-1} sigma_{k+1}) as a sum
of squares which contains the square of every product of k distinct coordinates.
-/

namespace OMA.S_mo_185330_c2

/-- The `k`-th elementary symmetric function of the coordinates of `x`. -/
def sigma {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Finset.univ.val.map x).esymm k

/-- The explicit bound. For `k ≥ 2` it is the larger one of
`(2 n ε₁) ^ (1 / (k - 1))` and `(2 n ^ 2 * (n choose (k - 1)) * ε₂) ^ (1 / k)`. -/
noncomputable def bound (n k : ℕ) (ε₁ ε₂ : ℝ) : ℝ :=
  if k = 1 then √(2 * (ε₁ ^ 2 + ε₂))
  else max ((2 * n * ε₁) ^ (1 / ((k : ℝ) - 1)))
    ((2 * n ^ 2 * (n.choose (k - 1)) * ε₂) ^ (1 / (k : ℝ)))

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    (∀ ε₁ ε₂ : ℝ, ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 →
      |sigma k x| < ε₁ → |sigma (k + 1) x| < ε₂ →
      ∃ I : Finset (Fin n), I.card = n - k + 1 ∧ ∀ i ∈ I, |x i| ≤ bound n k ε₁ ε₂) ∧
    Filter.Tendsto (fun p : ℝ × ℝ => bound n k p.1 p.2) (nhds (0, 0)) (nhds 0) ∧
    (2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ ≤ 1 → 0 < ε₂ → ε₂ ≤ 1 →
      ∃ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 ∧ |sigma k x| < ε₁ ∧ |sigma (k + 1) x| < ε₂ ∧
        ∀ I : Finset (Fin n), I.card = n - k + 1 → ∃ i ∈ I, c * bound n k ε₁ ε₂ ≤ |x i|) := by
  sorry

end OMA.S_mo_185330_c2
