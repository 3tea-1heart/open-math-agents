-- corrects: mo-25052
import Mathlib

/-!
# How many atoms are needed to match the expectations of m continuous functions?

Source: https://mathoverflow.net/questions/25052
Credit: @yhay81

Setting of the source: `X` is a real random variable, `f 1, ..., f m` are continuous real functions
with finite expectations `E[f k (X)]`, and `Z` is a discrete random variable with
`E[f k (X)] = E[f k (Z)]` for all `k`. Carathéodory's theorem gives such a `Z` with at most `m + 1`
atoms. Question 2 of the source ends: for non-polynomial functions, is `m + 1` really necessary?

The answer stated here is no, and the best number that holds for all continuous functions is `m`:
* for every `m ≥ 1`, every law and every `m` continuous integrable functions, at most `m` atoms
  suffice (this includes the functions `exp (-x^2) * x^k` of question 1);
* for every `m ≥ 1` there are `m` continuous functions for which, with `X` standard normal, every
  such `Z` has at least `m` atoms.

Conventions: the law of `X` is a probability measure `μ` on `ℝ`; finite expectation means
integrable; `Z` takes the values in the finite set `s` with probabilities `w`. The case `m = 0` is
left out, since a random variable always has at least one atom.

The former edition states Carathéodory's theorem itself, which the source quotes as known, and not
the question whether its number `m + 1` can be lowered.

The first part is a case of the Fenchel-Bunt improvement of Carathéodory's theorem for connected
sets, here the image of the curve `(f 1, ..., f m)`.

Not treated: question 1 (an efficient algorithm for `Z`), and the smallest number of atoms for the
particular functions `exp (-x^2) * x^k`, for which the first part gives the upper bound `m`.
-/

namespace OMA.S_mo_25052_c2

open MeasureTheory ProbabilityTheory

/-- The discrete random variable with values in `s` and probabilities `w` has the same expectations
of `f 1, ..., f m` as a random variable with law `μ`. -/
def Matches {m : ℕ} (μ : Measure ℝ) (f : Fin m → ℝ → ℝ) (s : Finset ℝ) (w : ℝ → ℝ) : Prop :=
  (∀ z ∈ s, 0 ≤ w z) ∧ ∑ z ∈ s, w z = 1 ∧ ∀ k, ∫ x, f k x ∂μ = ∑ z ∈ s, w z * f k z

theorem main : ∀ m : ℕ, 1 ≤ m →
    (∀ (μ : Measure ℝ) (f : Fin m → ℝ → ℝ), IsProbabilityMeasure μ →
      (∀ k, Continuous (f k)) → (∀ k, Integrable (f k) μ) →
      ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card ≤ m ∧ Matches μ f s w) ∧
    (∃ f : Fin m → ℝ → ℝ, (∀ k, Continuous (f k)) ∧ (∀ k, Integrable (f k) (gaussianReal 0 1)) ∧
      ∀ (s : Finset ℝ) (w : ℝ → ℝ), Matches (gaussianReal 0 1) f s w → m ≤ s.card) := by
  sorry

end OMA.S_mo_25052_c2
