-- corrects: mo-248612
import Mathlib

/-!
# Does the mean value property at one fixed radius imply harmonicity?

Source: https://mathoverflow.net/questions/248612
Credit: @yhay81

The source recalls that a continuous real function on R^n is harmonic if and only if it has the ball
mean value property for all centres and all radii, and if and only if it has the sphere mean value
property for all centres and all radii. It then asks whether this still holds when the mean value
property is only required, at each point x, for some specific radius r, which may depend on x.

The answer stated here is no, in every dimension n ≥ 1, for the ball and for the sphere property, and
even when the radius is one and the same number ρ at all points: for every ρ > 0 the implication
from the mean value property at radius ρ to harmonicity fails. A constant radius is a particular
choice of a radius depending on x, so the answer is also no for radii that may depend on x.

The former edition stated that a harmonic function on a disc equals its circle average, which is the
converse direction and not the question.

Conventions. R^n is `EuclideanSpace ℝ (Fin n)`; n = 0 is excluded. The ball average is the average for
Lebesgue measure on the open ball. The sphere average is the average of f (x + ρ u) over the unit
vectors u for Mathlib's surface measure `volume.toSphere` on the unit sphere. Harmonic is Mathlib's
`InnerProductSpace.HarmonicOnNhd` on the whole space (twice continuously differentiable with
vanishing Laplacian).

Dimensions n ≥ 3, which the source mentions separately, are included. For n = 1 and, with complex
values, for n = 2 the source links counterexamples; for the sphere property in R^2 a comment by
Gerald Edgar also says that one fixed radius is not enough. The proof uses the real or the imaginary
part of exp (z x_1) for a complex number z ≠ 0 at which the average of exp (z y_1) over the ball or
sphere of radius ρ about the origin equals 1.

Not treated: the same question for bounded functions, to which the results of Hansen and
Nadirashvili quoted in the source refer, and the question about other settings such as Lie groups.
-/

namespace OMA.S_mo_248612_c2

open MeasureTheory

/-- `f` equals its average over the ball of radius `r` about `x`. -/
def BallMeanValueAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : Prop :=
  f x = ⨍ y in Metric.ball x r, f y

/-- `f` equals its average over the sphere of radius `r` about `x`. -/
def SphereMeanValueAt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : Prop :=
  f x = ⨍ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    f (x + r • (u : EuclideanSpace ℝ (Fin n)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- In every dimension and for every fixed radius, neither the ball nor the sphere mean value
property at that radius forces a continuous function to be harmonic. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ρ : ℝ, 0 < ρ →
    (¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        (∀ x, BallMeanValueAt f x ρ) → InnerProductSpace.HarmonicOnNhd f Set.univ) ∧
    (¬ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f →
        (∀ x, SphereMeanValueAt f x ρ) → InnerProductSpace.HarmonicOnNhd f Set.univ) := by
  sorry

end OMA.S_mo_248612_c2
