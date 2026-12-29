-- corrects: mo-431828
import Mathlib

/-!
# Hessian of the signed distance to an ε-convex hypersurface of Euclidean space

Source: https://mathoverflow.net/questions/431828
Credit: @yhay81

The question. Section 6.1 of a paper by Eschenburg says: let `S` be a connected
hypersurface of `ℝⁿ` which is `ε`-convex with respect to the unit normal field `N`,
and let `d` be the distance function of `S`. Then
`D²d(X, X) ≥ (d + 1/ε)⁻¹ ‖X‖²` for any `X ⊥ ∇d`, at any point where `d` is smooth.
The asker wants to know why this holds where `d > 0` and `d` is smooth.

The former edition only treated the scalar function `κ / (1 + tκ)`; it had no
hypersurface, no distance function and no Hessian. The theorem below is the
inequality itself, at every point where `d` is smooth, whatever the sign of `d`.

Conventions.
* `IsHypersurface S N`: near each of its points, `S` is the regular zero set of a smooth
  function, so `S` is embedded, and `N` is the normalized gradient of that function along `S`.
* `IsConvexWith ε S N`: the derivative of `N` along `S` satisfies `⟪dN(X), X⟫ ≥ ε ‖X‖²`
  for all tangent vectors `X`. This is the sign for which `D²d(X, X) ≥ ε ‖X‖²` on `S`,
  as in the answer of Anton Petrunin, who reads `d` as the signed distance; a round
  sphere with outer normal is an example.
* `IsSignedDistance S N U d`: each `x ∈ U` has a nearest point `p` in `S`, the distance
  is `|d x|`, and `x = p + d x • N p`, so `d` is positive on the side to which `N` points.
  The set `U` is any open set; `S` need not be closed.
-/

open scoped ContDiff

namespace OMA.S_mo_431828_c2

/-- `S` is a smooth embedded hypersurface of `ℝⁿ` with smooth unit normal field `N`
(only the values of `N` on `S` matter). -/
def IsHypersurface {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p ∈ S, ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
    (∀ x ∈ W, x ∈ S ↔ f x = 0) ∧
    ∀ x ∈ W, x ∈ S → gradient f x ≠ 0 ∧ N x = ‖gradient f x‖⁻¹ • gradient f x

/-- All principal curvatures of `S` with respect to `N` are at least `ε`: the derivative `A`
of `N` along `S` at `p` satisfies `⟪A X, X⟫ ≥ ε ‖X‖²` for every `X` tangent to `S` at `p`. -/
def IsConvexWith {n : ℕ} (ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p ∈ S, ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
    HasFDerivWithinAt N A S p →
    ∀ X : EuclideanSpace ℝ (Fin n), inner ℝ X (N p) = 0 → ε * ‖X‖ ^ 2 ≤ inner ℝ (A X) X

/-- On `U`, the function `d` is the signed distance to `S`, positive on the side of `N`. -/
def IsSignedDistance {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (d : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, |d x| = Metric.infDist x S ∧ ∃ p ∈ S, x = p + d x • N p

theorem main : ∀ (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ε : ℝ),
    0 < ε → IsConnected S → IsHypersurface S N → IsConvexWith ε S N →
    ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (d : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U → IsSignedDistance S N U d →
      ∀ x ∈ U, ContDiffAt ℝ ∞ d x →
        ∀ X : EuclideanSpace ℝ (Fin n), inner ℝ X (gradient d x) = 0 →
          (d x + 1 / ε)⁻¹ * ‖X‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ d) x X X := by
  sorry

end OMA.S_mo_431828_c2
