-- corrects: mo-363689
import Mathlib

/-!
# An elliptic curve all of whose torsion points act on its integral points

Source: https://mathoverflow.net/questions/363689
Credit: @yhay81

For an elliptic curve `E` in long Weierstrass form with integer coefficients, let `T` be the
torsion subgroup of `E(ℚ)` and `T^ = {t ∈ T | t + E(ℤ) ⊆ E(ℤ)}`. The source ends with the
question: are there examples of elliptic curves with `1 < T^ = T`? The statement below answers
yes: there is such a curve with `T^` nontrivial and equal to `T`.

The theorem of the former edition only checked, on one curve, that the discriminant is nonzero
and that five given points lie on it and satisfy five addition identities;
it said nothing about the set of all torsion points or of all integral points.

The second answer names curves for this question, among them `274.b2`, which has integral
points. The proof here uses the curve `y² + xy = x³ + 52x² + 29x + 4`.

Two conditions are added, and both make the existence claim stronger.
* `E(ℤ)` is nonempty. If it is empty, `T^ = T` holds trivially; the second answer remarks
  that such examples may not be deemed interesting.
* No twelfth power of a prime divides the discriminant. This implies that the equation is a
  global minimal model, which a comment under the question suggests asking for.

Conventions: the group is Mathlib's `WeierstrassCurve.Affine.Point` over `ℚ`; `0` is the point
at infinity. An integral point is an affine point with integer coordinates, so the point at
infinity is not integral, as in both answers.

Not treated: the other question of the source, what is known in general about the action of
`T^` on `E(ℤ)`.
-/

namespace OMA.S_mo_363689_c2

/-- `E(ℤ)`: the affine points with integer coordinates. -/
def integralPoints (W : WeierstrassCurve ℤ) :
    Set (W.map (Int.castRingHom ℚ)).toAffine.Point :=
  {P | ∃ (x y : ℤ) (h : (W.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y),
    P = .some _ _ h}

/-- `T`: the points of finite order in `E(ℚ)`. -/
def torsionPoints (W : WeierstrassCurve ℤ) :
    Set (W.map (Int.castRingHom ℚ)).toAffine.Point :=
  {P | IsOfFinAddOrder P}

/-- `T^`: the torsion points `t` with `t + E(ℤ) ⊆ E(ℤ)`. -/
def That (W : WeierstrassCurve ℤ) : Set (W.map (Int.castRingHom ℚ)).toAffine.Point :=
  {t | t ∈ torsionPoints W ∧ ∀ P ∈ integralPoints W, t + P ∈ integralPoints W}

theorem main : ∃ W : WeierstrassCurve ℤ, W.Δ ≠ 0 ∧
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 12 ∣ W.Δ) ∧
    (integralPoints W).Nonempty ∧
    (∃ t ∈ That W, t ≠ 0) ∧ That W = torsionPoints W := by
  sorry

end OMA.S_mo_363689_c2
