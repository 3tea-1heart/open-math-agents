-- corrects: mo-184588
import Mathlib

/-!
# Regularity of the Minkowski functional of a planar convex body

Source: https://mathoverflow.net/questions/184588
Credit: @yhay81

Question. Let `K` be a compact convex set in the plane with `0` in its interior. How is the
regularity of its Minkowski functional linked to the regularity of the boundary of `K`? For
example, if the boundary is `C^2`, is the functional `C^2`?

Answer stated here. The functional is never differentiable at `0`. Away from `0` the two
regularities agree: for every `n` with `1 ≤ n ≤ ∞`, the boundary is of class `C^n` if and only if
the functional is of class `C^n` on the plane without the origin. The case `n = 2` contains the
example of the question.

Conventions.
* The Minkowski functional is Mathlib's `gauge K x`, the infimum of the `t > 0` with `x ∈ t • K`.
  The source displays the infimum of the `t > 0` with `t x ∈ K`. That infimum is `0` for every `x`,
  because `0` is interior to `K`, so we read it as a slip for the usual definition.
* The boundary is of class `C^n` if near each of its points it is the zero set of a `C^n` function
  whose derivative at that point is not zero.

The former edition states only that, for a unit ball, the `t` of the displayed infimum can be
arbitrarily small, so that this infimum is `0`; it does not treat regularity. The request of the source for references is not treated. Deane Yang suggests
polar coordinates in a comment; the proof of this edition uses the implicit function theorem.
-/

namespace OMA.S_mo_184588_c2

/-- The boundary of `K` is of class `C^n`: near each boundary point it is the zero set of a `C^n`
function whose derivative at the point does not vanish. -/
def HasBoundaryOfClass (n : ℕ∞) (K : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ frontier K, ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ p ∈ U ∧
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ n f U ∧ fderiv ℝ f p ≠ 0 ∧ frontier K ∩ U = {x | x ∈ U ∧ f x = 0}

theorem main : ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
    Convex ℝ K → IsCompact K → 0 ∈ interior K →
      ¬ DifferentiableAt ℝ (gauge K) 0 ∧
      ∀ n : ℕ∞, 1 ≤ n →
        (HasBoundaryOfClass n K ↔ ContDiffOn ℝ n (gauge K) {0}ᶜ) := by
  sorry

end OMA.S_mo_184588_c2
