-- corrects: mo-210278
import Mathlib

/-!
# The rational points of 2y² = x⁶ − x² + 2

Choice: the site accepts "an effective bound with proof, or a provably complete list of the
rational points", so this states the complete list; a proof is that list, a disproof is a further
rational point, and an effective bound settles it either way after a finite search.

Correction (second reading): the previous version counted the ten integer points with
|x| ≤ 3, |y| ≤ 19, a finite check that does not touch the question (rational points of any
height) and misses the non-integral points (±4/7, ±317/343).

Known points, recomputed for this version: for x = p/q in lowest terms the equation reads
2(yq³)² = p⁶ − p²q⁴ + 2q⁶; a search over all 0 ≤ p ≤ 2500, 1 ≤ q ≤ 2500 finds exactly
x ∈ {0, ±1, ±3, ±4/7}, with y = ±1, ±1, ±19, ±317/343, fourteen points. The leading coefficient
1/2 is not a rational square, so the curve has no rational point at infinity and the affine
points are all of them. The curve is not trivial: both elliptic quotients (u = x²:
Y² = U³ − 4U + 16 with U = 2u; v = 1/x²: Y² = X³ − 2X² + 32 with X = 4v) carry a non-integral,
hence non-torsion, point (U = 32/49, X = 49/4), so the Jacobian has rank ≥ 2 and plain Chabauty
does not apply.

Source: https://mathoverflow.net/questions/210278 (question by math110; answers not read)
Original formalization: AI-generated, submitted by @Genbox.
-/

namespace OMA.S_mo_210278_c2

theorem main : {p : ℚ × ℚ | 2 * p.2 ^ 2 = p.1 ^ 6 - p.1 ^ 2 + 2} =
    ({(0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1),
      (3, 19), (3, -19), (-3, 19), (-3, -19),
      (4/7, 317/343), (4/7, -317/343), (-4/7, 317/343), (-4/7, -317/343)} : Set (ℚ × ℚ)) := by
  sorry

end OMA.S_mo_210278_c2
