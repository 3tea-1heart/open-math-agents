-- corrects: mo-421032
import Mathlib

/-!
# Mixed Poisson distributions and power laws

Source: https://mathoverflow.net/questions/421032
Credit: @yhay81

The source takes a Poisson variable `Y` with random mean `λ` and asks whether there is a pdf `f(λ)` on `(0, ∞)`
such that `P(Y = k) = ∫ e^(-λ) λ^k / k! f(λ) dλ` is the pmf of a power law.

The source does not fix the form of the power law. `Y` takes the values `0, 1, 2, ...`, and `k^(-s)` has no
finite value at `k = 0`. The statement therefore answers the question for two readings.

1. For all `s > 1` and `q > 0`, the power law `(k + q)^(-s) / ∑ j, (j + q)^(-s)` on `k = 0, 1, 2, ...` is
   of the form asked for (`q = 1` is the law proportional to `(k + 1)^(-s)`).
2. For no `s > 1` is there a pdf `f` with `P(Y = k) = c k^(-s)` for all `k ≥ 1` with a constant `c > 0`,
   whatever the value of `P(Y = 0)` is. This is the form `P(Y = k) ∝ k^(-s)` in the comment of stopro.
   The condition `s > 1` is the one under which `k^(-s)` is summable.

The former edition asked for the law `k^(-s) / ζ(s)` with the additional requirement `P(Y = 0) = 0`. That
requirement alone excludes every pdf `f`, so its refutation did not use the power law.

The answer of Carlo Beenakker treats `k^(-s) / ζ(s)` with `s > 3` by comparing variance and mean; the proof here
does not use that comparison.

Not treated: the second question of the source, whether this manipulation has a name.
-/

namespace OMA.S_mo_421032_c2

open MeasureTheory

/-- `f` is a probability density function on `(0, ∞)`. -/
def IsPdf (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x in Set.Ioi (0 : ℝ), f x = 1

/-- `P(Y = k)` for a Poisson variable `Y` whose mean is random with density `f`. -/
noncomputable def mixedPoisson (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ k / (k.factorial : ℝ) * f x

theorem main :
    (∀ s q : ℝ, 1 < s → 0 < q → ∃ f : ℝ → ℝ, IsPdf f ∧
      ∀ k : ℕ, mixedPoisson f k = ((k : ℝ) + q) ^ (-s) / ∑' j : ℕ, ((j : ℝ) + q) ^ (-s)) ∧
    (∀ s : ℝ, 1 < s → ¬ ∃ f : ℝ → ℝ, IsPdf f ∧
      ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → mixedPoisson f k = c * (k : ℝ) ^ (-s)) := by
  sorry

end OMA.S_mo_421032_c2
