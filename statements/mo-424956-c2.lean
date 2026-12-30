-- corrects: mo-424956
import Mathlib

/-!
# Sup-norm bracketing and covering numbers of smooth distribution functions on the real line

Source: https://mathoverflow.net/questions/424956
Credit: @yhay81

The question. Let `𝓕` be the set of all distribution functions on `ℝ`, and let `𝓕_s` be the set of
those `F ∈ 𝓕` whose density `f` is `m` times continuously differentiable with
`‖f‖_{C^m} = ∑_{j=0}^m ‖f^{(j)}‖_∞ ≤ 1`. What are the bracketing number and the covering number of
`𝓕_s` for the norm `‖·‖_∞`? Are they finite, and if so, how large are they?

The answer stated here gives all these numbers exactly, for every `m` and every radius `ε ≥ 0`:

* the bracketing number is infinite for `ε < 1` and equal to `1` for `ε ≥ 1`;
* the covering number with arbitrary functions as centres is infinite for `ε < 1/2` and equal to `1`
  for `ε ≥ 1/2`;
* the covering number with centres in `𝓕_s` is infinite for `ε < 1` and equal to `1` for `ε ≥ 1`.

So the smoothness condition does not make these numbers finite at any radius at which they are not
trivially `1`: no nontrivial upper bound exists on the unbounded domain `ℝ`.

What was wrong with the former edition: it stated only the background remark of the source, that the
sup-norm bracketing number of the class of all distribution functions, without any smoothness
condition, is infinite for `ε < 1/2`. The question about `𝓕_s` was not stated.

Conventions.

* A distribution function is a nondecreasing `F : ℝ → ℝ` with limits `0` at `-∞` and `1` at `+∞`.
  Right continuity is not listed because members of `𝓕_s` are differentiable. The density `f` is
  the derivative of `F` at every point; as `f` is continuous, this is the same as `F` being the
  integral of `f` from `-∞`.
* The sup norms of `f` and its derivatives are suprema in `[0, ∞]`, so an unbounded derivative has
  norm `∞` and is excluded by the condition `≤ 1`.
* An `ε`-bracket is a pair of functions `l, u` with `‖u - l‖_∞ ≤ ε`; it contains `F` if `l ≤ F ≤ u`
  pointwise. The functions `l, u` need not be distribution functions. The bracketing number is the
  least number of `ε`-brackets such that every member of the class lies in one of them, and it is
  `⊤` if no finite number suffices.
* The covering numbers are those of Mathlib, with closed balls (distance `≤ ε`), on the space
  `ℝ →ᵤ ℝ` of functions with the uniform distance `sup_x |F x - G x|`.
* If brackets and balls are defined with `< ε` instead, only the values at the thresholds
  `ε = 1` and `ε = 1/2` can change.

The argument is our own. The class is invariant under translation and contains a function that rises
from `0` to `1` inside a bounded interval; far translates of it are at distance `1` from each other.
-/

namespace OMA.S_mo_424956_c2

open Filter Topology NNReal ENNReal
open scoped UniformConvergence

/-- The class `𝓕_s`: distribution functions `F` on `ℝ` with a density `f` that is `m` times
continuously differentiable and satisfies `∑_{j ≤ m} sup_x |f^{(j)} x| ≤ 1`. -/
def smoothCDF (m : ℕ) : Set (ℝ → ℝ) :=
  {F | Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
    ∃ f : ℝ → ℝ, (∀ x, HasDerivAt F (f x) x) ∧ ContDiff ℝ m f ∧
      ∑ j ∈ Finset.range (m + 1), ⨆ x, ‖iteratedDeriv j f x‖ₑ ≤ 1}

/-- The sup-norm bracketing number: the least number of brackets `[l, u]` with
`sup_x |u x - l x| ≤ ε` such that every `F ∈ S` lies in one of them (`⊤` if no finite number
suffices). -/
noncomputable def bracketingNumber (ε : ℝ) (S : Set (ℝ → ℝ)) : ℕ∞ :=
  sInf {N : ℕ∞ | ∃ n : ℕ, N = n ∧ ∃ l u : Fin n → ℝ → ℝ, (∀ k x, |u k x - l k x| ≤ ε) ∧
    ∀ F ∈ S, ∃ k, ∀ x, l k x ≤ F x ∧ F x ≤ u k x}

/-- For every `m` and every `ε ≥ 0`: the bracketing number, the covering number with arbitrary
centres and the covering number with centres in the class, all for the sup norm, of the class of
distribution functions whose density has `C^m` norm at most `1`. -/
theorem main : ∀ (m : ℕ) (ε : ℝ≥0),
    bracketingNumber ε (smoothCDF m) = (if ε < 1 then ⊤ else 1) ∧
    Metric.externalCoveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) =
      (if ε < 1 / 2 then ⊤ else 1) ∧
    Metric.coveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) =
      (if ε < 1 then ⊤ else 1) := by
  sorry

end OMA.S_mo_424956_c2
