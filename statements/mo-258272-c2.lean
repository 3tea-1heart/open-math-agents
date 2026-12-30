-- corrects: mo-258272
import Mathlib

/-!
# Comparison of tail behaviour of two (bounded) random variables given their moments

Source: https://mathoverflow.net/questions/258272
Credit: @yhay81

Question: let `X`, `Y` be positive (bounded) random variables with `E X = E Y` and
`E (X ^ k) ≥ E (Y ^ k)` for all `k > 1`. Is there an `a₀` with `F_X a ≤ F_Y a` for all `a > a₀`,
where `F_X`, `F_Y` are the distribution functions?

The question was first asked without the word bounded. Douglas Zare's answer
(https://mathoverflow.net/a/258319) gives a counterexample for that version, which is part 1. The
asker then added the word bounded, and Zare noted in a comment that the bounded version is trivial.
Indeed, beyond an upper bound `a₀` of both variables both distribution functions equal `1`.
The former edition stated only this trivial version.

For bounded variables the question as literally written therefore has the trivial answer yes. This
edition states the answer no for
1. the question without the word bounded: for positive variables with all moments finite, the
   comparison can fail for arbitrarily large `a`;
2. a non-trivial reading of the bounded question, in which `a₀` must lie below the common upper
   bound, here `1`: the comparison can fail at points `a < 1` arbitrarily close to `1`. The
   restriction `a₀ < 1` is our reading and is not in the source. (The hypotheses and this failure
   together force both essential suprema to be `1`.)

The proof uses the idea of Zare's answer for both parts: each atom of `Y` is split into two atoms
of `X` with the same mean.

Conventions: `k` ranges over all real numbers `> 1`, which includes the integers; `F_X a` is
`μ {ω | X ω ≤ a}`. No densities are assumed; the source mentions them only for a reformulation.

Not treated here: the source's further question, which additional assumptions would make the
comparison true.
-/

namespace OMA.S_mo_258272_c2

open MeasureTheory

/-- The hypotheses of the question: `X` and `Y` are positive random variables with finite moments,
equal means, and `E (Y ^ k) ≤ E (X ^ k)` for every real `k > 1`. -/
def Hyp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : Prop :=
  Measurable X ∧ Measurable Y ∧ (∀ ω, 0 < X ω) ∧ (∀ ω, 0 < Y ω) ∧
  (∀ k : ℝ, 1 ≤ k → Integrable (fun ω => X ω ^ k) μ ∧ Integrable (fun ω => Y ω ^ k) μ) ∧
  ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ ∧
  ∀ k : ℝ, 1 < k → ∫ ω, Y ω ^ k ∂μ ≤ ∫ ω, X ω ^ k ∂μ

theorem main :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ X Y : Ω → ℝ, Hyp μ X Y ∧
        ∀ a₀ : ℝ, ∃ a, a₀ < a ∧ μ {ω | Y ω ≤ a} < μ {ω | X ω ≤ a}) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ X Y : Ω → ℝ, Hyp μ X Y ∧ (∀ ω, X ω < 1) ∧ (∀ ω, Y ω < 1) ∧
        ∀ a₀ : ℝ, a₀ < 1 → ∃ a, a₀ < a ∧ a < 1 ∧ μ {ω | Y ω ≤ a} < μ {ω | X ω ≤ a}) := by
  sorry

end OMA.S_mo_258272_c2
