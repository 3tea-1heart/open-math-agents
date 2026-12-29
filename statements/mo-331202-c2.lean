-- corrects: mo-331202
import Mathlib

/-!
# When the maximal root has unit modulus: the inverse linear relation, exactly and in the limit

Source: https://mathoverflow.net/questions/331202 (Daniel Soudry)
Credit: @yhay81

For `x ^ (τ + 1) - (1 + m) x ^ τ + m x ^ (τ - 1) + (1 - m) α` with `τ > 1`, the source reports the
numerical observation that the maximal modulus of a root is `1` if and only if
`1 / α = a(m) (τ - 1) + 1`, where `a(m)` is positive and increases with `m`. It asks whether this
linear relationship can be proved, at least in some limit, and perhaps whether `a(m)` has a simple form.

The former edition stated only the exact equivalence, for all `τ`, and did not treat the limit version.

This edition answers both the exact and the limit version. For every integer `τ ≥ 2` and every
`0 ≤ m < 1` there is exactly one critical value `αc τ m > 0` of `α`, and:
* the slope `(1 / αc τ m - 1) / (τ - 1)`, which is the `a` that the relation would need at `τ` and `m`,
  is positive and strictly increases with `m`;
* the exact relation is false: for no `m` is this slope the same for all `τ ≥ 2`;
* as `τ → ∞` with `m` fixed, `1 / αc τ m` is asymptotically affine in `τ - 1` with error tending
  to `0`; its slope is `2 / π` for every `m`, and only the constant term `(3 - m) / (π (1 - m))`
  depends on `m`;
* as `m → 1` from below with `τ` fixed, the slope tends to `1`.

Conventions: `τ` is an integer, so that the expression is a polynomial; `m = 0` is included;
negative `m` is not treated. The source does not say which limit it
means; this edition treats `τ → ∞` and `m → 1`. No closed form of the slope at finite `τ` is stated.
-/

namespace OMA.S_mo_331202_c2

open Filter Topology

/-- The polynomial of the source, as a function of the complex variable `x`. -/
def p (τ : ℕ) (m α : ℝ) (x : ℂ) : ℂ :=
  x ^ (τ + 1) - (1 + (m : ℂ)) * x ^ τ + (m : ℂ) * x ^ (τ - 1) + (1 - (m : ℂ)) * (α : ℂ)

/-- The maximal modulus of a root of `p τ m α` is `r`. -/
def MaxRootModulus (τ : ℕ) (m α r : ℝ) : Prop :=
  IsGreatest {s : ℝ | ∃ x : ℂ, p τ m α x = 0 ∧ ‖x‖ = s} r

theorem main : ∃ αc : ℕ → ℝ → ℝ,
    -- `αc τ m` is the unique critical value of `α`
    (∀ (τ : ℕ) (m : ℝ), 2 ≤ τ → 0 ≤ m → m < 1 →
      0 < αc τ m ∧ ∀ α : ℝ, 0 < α → (MaxRootModulus τ m α 1 ↔ α = αc τ m)) ∧
    -- for each `τ` the slope is positive and increases with `m`
    (∀ τ : ℕ, 2 ≤ τ →
      (∀ m ∈ Set.Ico (0 : ℝ) 1, 0 < (1 / αc τ m - 1) / ((τ : ℝ) - 1)) ∧
      StrictMonoOn (fun m : ℝ => (1 / αc τ m - 1) / ((τ : ℝ) - 1)) (Set.Ico 0 1)) ∧
    -- the exact linear relation fails for every `m`
    (∀ m ∈ Set.Ico (0 : ℝ) 1,
      ¬ ∃ a : ℝ, ∀ τ : ℕ, 2 ≤ τ → 1 / αc τ m = a * ((τ : ℝ) - 1) + 1) ∧
    -- the limit `τ → ∞`
    (∀ m ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun τ : ℕ => 1 / αc τ m -
        (2 / Real.pi * ((τ : ℝ) - 1) + (3 - m) / (Real.pi * (1 - m)))) atTop (𝓝 0)) ∧
    -- the limit `m → 1`
    (∀ τ : ℕ, 2 ≤ τ →
      Tendsto (fun m : ℝ => (1 / αc τ m - 1) / ((τ : ℝ) - 1)) (𝓝[<] 1) (𝓝 1)) := by
  sorry

end OMA.S_mo_331202_c2
