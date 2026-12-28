-- corrects: mo-448472
import Mathlib

/-!
# The worst hypercube margin is realized only by n linearly independent vertices

Source: https://mathoverflow.net/questions/448472 (Veit Elser)
Credit: @yhay81

For a nonsingular `n × n` matrix `m` with entries `±1` the source puts `dist(m) = 1 / ‖m⁻¹ e‖`, where
`e` is the all-ones vector, and `d_n` is the minimum of `dist(m)` over all such `m`. For a matrix
with `n` or fewer rows, `dist(m)` is the distance (from the origin) to the affine closure of the
rows. The source ends with the question: `It seems reasonable that the minimum of dist(m) is only
realized with no less than n linearly independent points, but what's the proof?`

This edition states that claim. For every `n ≥ 1`:
* `d_n` is the distance from the origin to the affine span of the rows of some `n × n` sign matrix;
* for every sign matrix `m` with `k` rows, `1 ≤ k ≤ n`, whose affine span misses the origin, we have
  `d_n ≤ dist(m)`, and equality forces `k = n` and linearly independent rows.

Convention: matrices whose rows have the origin in their affine span are left out (for example the
two rows `x` and `-x`). They have distance `0`, and the source does not count them, since its `d_n`
is positive. Linearly independent rows always satisfy this condition.

What was changed: the former edition stated the equality of two definitions of `d_n` and one explicit
lower bound, and it left the closing question out. The present edition is about the closing question.

Not treated here: the open-ended questions what is known about the sequence `d_n` and whether it has
a simple nontrivial lower bound, and the equivalence, asserted in the source, of the matrix
definition of `d_n` with the definition by partitions of the cube.
-/

namespace OMA.S_mo_448472_c2

open Matrix

/-- All entries are `1` or `-1`, so that the rows are vertices of the cube `{-1,1}^n`. -/
def IsSignMatrix {k n : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) : Prop :=
  ∀ i j, m i j = 1 ∨ m i j = -1

/-- The `i`-th row of `m` as a point of Euclidean space. -/
def rowPoint {k n : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (m i)

/-- The affine closure of the rows of `m`. -/
noncomputable def rowSpan {k n : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
  affineSpan ℝ (Set.range (rowPoint m))

/-- `dist(m)`: the distance from the origin to the affine closure of the rows of `m`. -/
noncomputable def rowDist {k n : ℕ} (m : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  Metric.infDist 0 (rowSpan m : Set (EuclideanSpace ℝ (Fin n)))

/-- `d_n`: the minimum of `1 / ‖m⁻¹ e‖` over the nonsingular `n × n` sign matrices `m`. -/
noncomputable def d (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ m.det ≠ 0 ∧
    r = 1 / ‖(WithLp.toLp 2 (m⁻¹ *ᵥ fun _ => (1 : ℝ)) : EuclideanSpace ℝ (Fin n))‖}

/-- The minimum `d_n` is realized by `n` vertices, and, among `n` or fewer vertices whose affine span
misses the origin, only by `n` linearly independent ones. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ m : Matrix (Fin n) (Fin n) ℝ, IsSignMatrix m ∧ 0 ∉ rowSpan m ∧ rowDist m = d n) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ m : Matrix (Fin k) (Fin n) ℝ, IsSignMatrix m → 0 ∉ rowSpan m →
      d n ≤ rowDist m ∧
      (rowDist m = d n → k = n ∧ LinearIndependent ℝ (rowPoint m)) := by
  sorry

end OMA.S_mo_448472_c2
