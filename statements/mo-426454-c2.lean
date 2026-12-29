-- corrects: mo-426454
import Mathlib

/-!
# Plurisubharmonic functions bounded below by 1 are locally in the Sobolev space W^(1,2)

Source: https://mathoverflow.net/questions/426454
Credit: @yhay81

The first displayed question of the source: let `u` be a plurisubharmonic function on the unit ball
of `ℂᵏ` with `u ≥ 1`. Why do the partial derivatives of `u`, taken in the weak sense of
distributions, belong to `L²_loc`?

Stated here: for every `k`, every such `u` and every coordinate `z_i = x_i + i y_i`, the weak
derivatives `∂u/∂x_i` and `∂u/∂y_i` on the unit ball are given by functions that are square
integrable on every compact subset of the ball.
(The question displays only `∂u/∂x_i`; the source also uses `∂u/∂y_i`, so both are stated.)

The former edition stated only the remark of a commenter that `1/z`, the derivative of `log |z|²`,
is not in `L²_loc` near `0`. Its Lean statement did not involve plurisubharmonicity.

Conventions.
* `ℂᵏ` is `EuclideanSpace ℂ (Fin k)` with its Euclidean norm and Lebesgue measure. The function `u`
  is given on the whole space, but only its values on the unit ball are used.
* Plurisubharmonic means upper semicontinuous with the sub-mean value inequality on the boundary
  circle of every closed complex disc contained in the open set. The value `-∞` is excluded by
  `u ≥ 1`, so `u` is real valued. As `u` is bounded on compact subsets of the ball, the circle
  averages are averages of bounded measurable functions.
* `g` is the weak derivative of `u` in the real direction `e` if `∫ u ∂_e φ = - ∫ g φ` for all smooth
  `φ` with compact support in the open set. The direction of `x_i` is the unit vector `e_i`, that
  of `y_i` is `i e_i`.

Not stated here: the second question of the source, whether for plurisubharmonic `u_j` decreasing to
a `u` with first derivatives in `L²_loc` the derivatives of `u_j` are in `L²_loc` for large `j` and
converge in `L²_loc` to those of `u`. It is a separate question.

The question itself sketches an argument for this statement (using that `u²` is plurisubharmonic,
and the Chern-Levine-Nirenberg inequalities), and a comment under the question confirms it. The
proof given with this edition uses a discrete Caccioppoli inequality for the difference quotients
of `u`, followed by the Riesz representation theorem.
-/

namespace OMA.S_mo_426454_c2

open MeasureTheory

/-- `u` is plurisubharmonic on `U`: it is upper semicontinuous on `U`, and `u z` is at most the
average of `u` over the boundary circle of every closed complex disc with centre `z` in `U`. -/
def IsPSHOn {k : ℕ} (u : EuclideanSpace ℂ (Fin k) → ℝ) (U : Set (EuclideanSpace ℂ (Fin k))) :
    Prop :=
  UpperSemicontinuousOn u U ∧
    ∀ z w : EuclideanSpace ℂ (Fin k), (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → z + ζ • w ∈ U) →
      u z ≤ Real.circleAverage (fun ζ : ℂ => u (z + ζ • w)) 0 1

/-- `g` is the weak (distributional) derivative of `u` on `U` in the real direction `e`. -/
def IsWeakDerivOn {k : ℕ} (u g : EuclideanSpace ℂ (Fin k) → ℝ) (e : EuclideanSpace ℂ (Fin k))
    (U : Set (EuclideanSpace ℂ (Fin k))) : Prop :=
  ∀ φ : EuclideanSpace ℂ (Fin k) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∫ z in U, u z * lineDeriv ℝ φ z e = - ∫ z in U, g z * φ z

/-- `g` belongs to `L²_loc(U)`: it is square integrable on every compact subset of `U`. -/
def LocL2 {k : ℕ} (g : EuclideanSpace ℂ (Fin k) → ℝ) (U : Set (EuclideanSpace ℂ (Fin k))) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp g 2 (volume.restrict K)

/-- If `u ≥ 1` is plurisubharmonic on the unit ball of `ℂᵏ`, then all its weak partial derivatives
`∂u/∂x_i` and `∂u/∂y_i` exist as functions in `L²_loc` of the ball. -/
theorem main : ∀ (k : ℕ) (u : EuclideanSpace ℂ (Fin k) → ℝ), IsPSHOn u (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin k)) 1, 1 ≤ u z) → ∀ i : Fin k,
    (∃ g, LocL2 g (Metric.ball 0 1) ∧
      IsWeakDerivOn u g (EuclideanSpace.single i 1) (Metric.ball 0 1)) ∧
    (∃ g, LocL2 g (Metric.ball 0 1) ∧
      IsWeakDerivOn u g (EuclideanSpace.single i Complex.I) (Metric.ball 0 1)) := by
  sorry

end OMA.S_mo_426454_c2
