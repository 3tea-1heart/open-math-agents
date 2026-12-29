-- corrects: mo-188049
import Mathlib

/-!
# The distribution of the rotation angle of a Haar distributed 2 by 2 unitary matrix

Source: https://mathoverflow.net/questions/188049
Credit: @yhay81

The source writes a 2 by 2 unitary matrix as
`diag(1, e^{i β₁}) * (rotation by α) * diag(e^{i β₂}, e^{i β₃})`
and asks for the distribution of `α` when the matrix is Haar distributed. The answer by
Carlo Beenakker gives the density `sin (2 α)` on `[0, π / 2]`. This edition states that answer.

The former edition only stated that the rotation matrix is orthogonal; no distribution appeared.

Conventions. The angle is taken in `[0, π / 2]`, the range used in that answer (the question
names no range, and without one `α` is not determined by the matrix). The first part of the theorem
says that every unitary matrix has exactly one such `α`. The second part says that if `U` is a random
unitary matrix whose law is the Haar probability measure of the unitary group (with its Borel sets), and `α` is its angle, then
the law of `α` has density `sin (2 a)` on `[0, π / 2]` with respect to Lebesgue measure.
-/

namespace OMA.S_mo_188049_c2

open MeasureTheory

/-- The parametrization in the source: a diagonal phase matrix, a rotation, a diagonal phase
matrix. -/
noncomputable def param (α β₁ β₂ β₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * β₁)] *
    !![(Real.cos α : ℂ), -(Real.sin α : ℂ); (Real.sin α : ℂ), (Real.cos α : ℂ)] *
    !![Complex.exp (Complex.I * β₂), 0; 0, Complex.exp (Complex.I * β₃)]

/-- `α` is the angle of `U`: it lies in `[0, π / 2]` and occurs in a parametrization of `U`. -/
def IsAngle (U : Matrix.unitaryGroup (Fin 2) ℂ) (α : ℝ) : Prop :=
  α ∈ Set.Icc 0 (Real.pi / 2) ∧
    ∃ β₁ β₂ β₃ : ℝ, (U : Matrix (Fin 2) (Fin 2) ℂ) = param α β₁ β₂ β₃

theorem main :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, ∃! α : ℝ, IsAngle U α) ∧
    ∀ [MeasurableSpace (Matrix.unitaryGroup (Fin 2) ℂ)] [BorelSpace (Matrix.unitaryGroup (Fin 2) ℂ)]
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Ω → Matrix.unitaryGroup (Fin 2) ℂ) (α : Ω → ℝ),
      Measurable U → (P.map U).IsHaarMeasure → (∀ ω, IsAngle (U ω) (α ω)) →
      P.map α = (volume.restrict (Set.Icc 0 (Real.pi / 2))).withDensity
        (fun a => ENNReal.ofReal (Real.sin (2 * a))) := by
  sorry

end OMA.S_mo_188049_c2
