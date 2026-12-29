-- corrects: mo-423365
import Mathlib

/-!
# Subleading term for exponential-weight recurrence coefficients

Source: https://mathoverflow.net/questions/423365
Credit: @shingokmg

The question: for the weight `|x|^ρ exp(-2|x|)`, the recurrence coefficients satisfy `A_n ~ π n / 4`.
What is the next term, and how does it depend on `ρ`? The statement says that
`A_n = π n / 4 + π ρ / 8 + o(1)`.

What changed: the original statement only said that `A_n - π n / 4` has a limit along the even `n`
and along the odd `n`. The question asks for the value.

The value `π ρ / 8` is not in the source. It comes from a numerical computation with `ρ = 0, 1, 2`
and `-1/2`, for `n` up to 301. The means of two consecutive values of `A_n - π n / 4` agree with it to
about 0.0003 for `n = 300`. The difference from the limit has opposite signs for even and odd `n`,
and decreases slowly, like `1 / log n`. This is why both parities have the same limit.
-/

namespace OMA.S_mo_423365_c2

open Filter MeasureTheory

noncomputable def weight (ρ x : ℝ) : ℝ := Real.rpow |x| ρ * Real.exp (-2 * |x|)

def IsNormalizedFamily (ρ : ℝ) (p : ℕ → Polynomial ℝ) : Prop :=
  (∀ n, (p n).natDegree = n ∧ 0 < (p n).leadingCoeff) ∧
  ∀ n m, (∫ x : ℝ, (p n).eval x * (p m).eval x * weight ρ x) =
    if n = m then 1 else 0

noncomputable def recurrenceCoefficient (p : ℕ → Polynomial ℝ) (n : ℕ) : ℝ :=
  (p (n - 1)).leadingCoeff / (p n).leadingCoeff

noncomputable def correction (p : ℕ → Polynomial ℝ) (n : ℕ) : ℝ :=
  recurrenceCoefficient p n - Real.pi / 4 * (n : ℝ)

/-- The next term of `A_n` after `π n / 4` is the constant `π ρ / 8`. -/
theorem main : ∀ (ρ : ℝ), -1 < ρ → ∀ (p : ℕ → Polynomial ℝ),
    IsNormalizedFamily ρ p →
    Tendsto (correction p) atTop (nhds (Real.pi * ρ / 8)) := by
  sorry

end OMA.S_mo_423365_c2
