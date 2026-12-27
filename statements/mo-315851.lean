import Mathlib.Init

namespace OMA.S_mo_315851

/-- Discrete-time squared-radius evolution for the shrinking sphere under mean curvature flow
in dimension `n`: `rSq(t) = r0Sq - 2 * n * t` (exact in `ℤ` for integer steps). -/
def sphereRadiusSq (n r0Sq t : Int) : Int :=
  r0Sq - 2 * n * t

/-- Parabolic rescaling of a discrete MCF trajectory `(r0Sq, t) ↦ (λ² r0Sq, λ² t)`. -/
def parabolicRescale (n lamSq r0Sq t : Int) : Int :=
  sphereRadiusSq n (lamSq * r0Sq) (lamSq * t)

/-- Statement capturing exact algebraic invariants of shrinking-sphere mean curvature flow:
constant discrete velocity `-2n`, exact extinction step `t = k` when `r0Sq = 2 * n * k`,
strict decrease for `n > 0`, and parabolic rescaling equivariance. -/
theorem main :
    (∀ n r0Sq t : Int, sphereRadiusSq n r0Sq (t + 1) = sphereRadiusSq n r0Sq t - 2 * n) ∧
    (∀ n k : Int, sphereRadiusSq n (2 * n * k) k = 0) ∧
    (∀ n r0Sq t1 t2 : Int, n > 0 → t1 < t2 → sphereRadiusSq n r0Sq t2 < sphereRadiusSq n r0Sq t1) ∧
    (∀ n lamSq r0Sq t : Int, parabolicRescale n lamSq r0Sq t = lamSq * sphereRadiusSq n r0Sq t) := by
  sorry

end OMA.S_mo_315851
