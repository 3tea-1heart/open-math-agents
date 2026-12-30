-- corrects: mo-458204
import Mathlib

/-!
# Explicit bounds on the largest entry of a positive vector from its power sums, improving with m

Source: https://mathoverflow.net/questions/458204
Credit: @yhay81

For a vector `x = (x_1, ..., x_n)` with positive entries put `a_k = x_1^k + ... + x_n^k`. The source
quotes bounds on `max_i x_i` in terms of `n, a_1, ..., a_m` for `m = 1` and `m = 2` (sharp, except
that by its own footnote the `m = 2` lower bound is derived without using positivity and can be
improved in some cases), and lists two questions about general `m`. The second one is: are there
closed-form expressions for not necessarily sharp bounds that improve with higher values of `m`?
This edition states an answer to that second question. The former edition only stated the bounds for `m = 1` and `m = 2` which the
source itself quotes as known.

The bounds. For `k ≥ 1` (that is, `m = 2k`) and `n ≥ 2` put

* `upper = ((a_k + √((n - 1) (n a_{2k} - a_k^2))) / n) ^ (1/k)`,
* `lower = ((a_k + √((n a_{2k} - a_k^2) / (n - 1))) / n) ^ (1/k)`.

They are computed from `n, a_k, a_{2k}` alone, so they use only the given data `n, a_1, ..., a_m`
with `m = 2k`; for `k = 1` they are literally the two `m = 2` bounds quoted in the source. (For an
odd `m ≥ 3` one can use them with `k = (m - 1) / 2`.) The theorem says, for every positive vector
with largest entry `M`:

1. they are bounds: `lower ≤ M ≤ upper` for every `k ≥ 1`;
2. they improve each time `k` grows by one (`m` grows by two): the lower bound strictly increases
   and the upper bound strictly decreases, unless the bound is already equal to `M`, in which case
   it stays equal to `M`;
3. both converge to `M` as `k → ∞`.

Conventions. The entries are positive real numbers, as in the source; `M` is the largest entry
(`IsGreatest (Set.range x) M`). The case `n = 1`, where the maximum is `a_1` and the formula of the
source divides by `n - 1 = 0`, is left out.

Not covered: the first listed question (a closed form for the sharp bounds for general `m`). No
sharpness is claimed for any of the bounds above.

Origin of the argument: our own. The bounds are the inequality of the case `m = 2` (called
Samuelson's inequality in a comment under the source) applied to the vector of `k`-th powers; the
strict improvement in `k` is proved by a direct comparison of the sums of `1 - (x_i / T)^k` and of
`1 - (x_i / T)^(k+1)`, where `T` is the `k`-th bound.
An exact lower bound means that at most one entry differs from `M`, an exact upper bound that all
entries other than one largest entry are equal; both patterns do not depend on `k`.
-/

namespace OMA.S_mo_458204_c2

open Filter Topology

/-- The `k`-th power sum `a_k` of the vector `x`. -/
def psum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i, x i ^ k

/-- The upper bound computed from `n`, `a k` and `a (2 * k)` only. -/
noncomputable def upper (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((a k + √(((n : ℝ) - 1) * (n * a (2 * k) - a k ^ 2))) / n) ^ (1 / (k : ℝ))

/-- The lower bound computed from `n`, `a k` and `a (2 * k)` only. -/
noncomputable def lower (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((a k + √((n * a (2 * k) - a k ^ 2) / ((n : ℝ) - 1))) / n) ^ (1 / (k : ℝ))

/-- For a positive vector with largest entry `M`, the explicit quantities `lower` and `upper` are
bounds for `M`, they strictly improve with `k` unless already exact (then they
stay exact), and they converge to `M`. -/
theorem main :
    ∀ (n : ℕ) (x : Fin n → ℝ) (M : ℝ), 2 ≤ n → (∀ i, 0 < x i) → IsGreatest (Set.range x) M →
      (∀ k, 1 ≤ k → lower n (psum x) k ≤ M ∧ M ≤ upper n (psum x) k) ∧
      (∀ k, 1 ≤ k →
        lower n (psum x) k < lower n (psum x) (k + 1) ∨
          (lower n (psum x) k = M ∧ lower n (psum x) (k + 1) = M)) ∧
      (∀ k, 1 ≤ k →
        upper n (psum x) (k + 1) < upper n (psum x) k ∨
          (upper n (psum x) k = M ∧ upper n (psum x) (k + 1) = M)) ∧
      Tendsto (lower n (psum x)) atTop (𝓝 M) ∧
      Tendsto (upper n (psum x)) atTop (𝓝 M) := by
  sorry

end OMA.S_mo_458204_c2
