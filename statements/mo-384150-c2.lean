-- corrects: mo-384150
import Mathlib

/-!
# Second order Taylor remainder of the exponential map of an embedded manifold

Source: https://mathoverflow.net/questions/384150
Credit: @yhay81

For an embedded Riemannian manifold `M ⊆ ℝ^m`, a point `x` and a unit tangent vector `v`, the source
asks: is the following or a variant of it true? For some constant `C`, whenever `0 < t < C` there is
`w ∈ T_x M` with `‖w‖ ≤ 1` and `exp_x(tv) = x + t J_x(v) + (t²/2) Q_x(w)`. The goal stated there is the
bound `‖exp_x(tv) - (x + t J_x(v))‖ ≤ (A/2) t²`, where `A` is the supremum of `‖Q_y(w)‖` over all
`w ∈ T_y M`, `y ∈ M`, `‖w‖ ≤ 1` (the source writes this supremum without the norm bars).

The theorem answers both: the displayed formula is false in general, even if `C` may depend on
`M`, `x` and `v`, and the bound is true for every embedded manifold and every `t ≥ 0` for which
`exp_x(tv)` is defined. The formula already fails for the unit circle: there the tangential component
of `exp_x(tv) - x - t J_x(v)` is `sin t - t ≠ 0`, while `Q_x(w)` is normal. In a comment the asker,
Uzu Lim, sketches a bound by Taylor's theorem in each coordinate, with the ambient dimension as an
extra factor.

The former edition stated the one-variable Taylor theorem with Lagrange remainder; it contained no
manifold and no exponential map.

Conventions. `ι : M → ℝ^m` is a smooth embedding (Mathlib's `IsSmoothEmbedding`) and `M` carries the
induced metric, so the norm of `w ∈ T_x M` is `‖J_x(w)‖`. A geodesic is a smooth curve in `M` whose
acceleration in `ℝ^m` is normal to `M`, and `exp_x(tv)` is the value at time `t` of a geodesic that
starts at `x` with velocity `v`. `A` is a supremum in `[0, ∞]`; if it is infinite the bound says nothing.

Not treated: the higher order analogue, for which the source gives no formula, and the request for a
reference.
-/

namespace OMA.S_mo_384150_c2

open scoped Manifold ContDiff ENNReal

section Definitions

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `J_x : T_x M → ℝ^m`, the linear embedding of the tangent space: the derivative of `ι` at `x`. -/
noncomputable def J (ι : M → EuclideanSpace ℝ (Fin m)) (x : M) :
    TangentSpace (𝓡 n) x →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  mvfderiv (𝓡 n) ι x

/-- The curve in `M` through `x` that is the straight line with direction `v` in the chart at `x`.
For small `s` it is an integral curve of the vector field with constant coordinates `v` in this chart. -/
noncomputable def coordLine (x : M) (v : TangentSpace (𝓡 n) x) (s : ℝ) : M :=
  (chartAt (EuclideanSpace ℝ (Fin n)) x).symm
    (chartAt (EuclideanSpace ℝ (Fin n)) x x + s • (show EuclideanSpace ℝ (Fin n) from v))

/-- `Q_x(v) = (∇_v v)^⊥`: extend `v` to the vector field with constant coordinates in the chart at `x`,
differentiate this field in `ℝ^m` in the direction `v` (this is the second derivative of `coordLine`
at `0`), and take the component normal to `T_x M`. -/
noncomputable def Q (ι : M → EuclideanSpace ℝ (Fin m)) (x : M) (v : TangentSpace (𝓡 n) x) :
    EuclideanSpace ℝ (Fin m) :=
  (J (n := n) ι x).rangeᗮ.starProjection (iteratedDeriv 2 (fun s : ℝ => ι (coordLine x v s)) 0)

/-- `γ` is a geodesic of `M` on the open interval `(a, b)`: it is smooth there and its acceleration
in `ℝ^m` is normal to `M`. -/
def IsGeodesic (ι : M → EuclideanSpace ℝ (Fin m)) (γ : ℝ → M) (a b : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Set.Ioo a b) ∧
    ∀ t ∈ Set.Ioo a b, iteratedDeriv 2 (fun s : ℝ => ι (γ s)) t ∈ (J (n := n) ι (γ t)).rangeᗮ

/-- `y = exp_x(tv)`: some geodesic on an open interval containing `0` and `t` starts at `x` with
velocity `v` and is at `y` at time `t`. -/
def IsExp (ι : M → EuclideanSpace ℝ (Fin m)) (x : M) (v : TangentSpace (𝓡 n) x) (t : ℝ) (y : M) :
    Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M), 0 ∈ Set.Ioo a b ∧ t ∈ Set.Ioo a b ∧ IsGeodesic (n := n) ι γ a b ∧
    γ 0 = x ∧ deriv (fun s : ℝ => ι (γ s)) 0 = J ι x v ∧ γ t = y

/-- The supremum `A` of `‖Q_y(w)‖` over all tangent vectors `w` of `M` with `‖w‖ ≤ 1`. -/
noncomputable def A (ι : M → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ⨆ (y : M) (w : TangentSpace (𝓡 n) y) (_ : ‖J ι y w‖ ≤ 1), ENNReal.ofReal ‖Q ι y w‖

end Definitions

/-- The formula asked about, for all embedded manifolds, with `C` depending on `M`, `x` and `v`. -/
def RemainderFormula : Prop :=
  ∀ (m n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (ι : M → EuclideanSpace ℝ (Fin m)),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ ι →
    ∀ (x : M) (v : TangentSpace (𝓡 n) x), ‖J ι x v‖ = 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < C → ∀ y : M, IsExp ι x v t y →
        ∃ w : TangentSpace (𝓡 n) x, ‖J ι x w‖ ≤ 1 ∧
          ι y = ι x + t • J ι x v + (t ^ 2 / 2) • Q ι x w

/-- The bound that the source wants to obtain, for all embedded manifolds. -/
def RemainderBound : Prop :=
  ∀ (m n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (ι : M → EuclideanSpace ℝ (Fin m)),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ ι →
    ∀ (x : M) (v : TangentSpace (𝓡 n) x), ‖J ι x v‖ = 1 →
      ∀ t : ℝ, 0 ≤ t → ∀ y : M, IsExp ι x v t y →
        ENNReal.ofReal ‖ι y - (ι x + t • J ι x v)‖ ≤ A (n := n) ι / 2 * ENNReal.ofReal (t ^ 2)

/-- The formula fails in general; the bound always holds. -/
theorem main : ¬ RemainderFormula ∧ RemainderBound := by
  sorry

end OMA.S_mo_384150_c2
