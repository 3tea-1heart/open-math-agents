-- corrects: mo-431214
import Mathlib

/-!
# The error of the trapezoid rule on an n-simplex

Source: https://mathoverflow.net/questions/431214
Credit: @yhay81

The source takes a sufficiently nice real function `f` on a simplex `S` in `ℝ^n` with vertices
`v_0, ..., v_n`, approximates `∫_S f` by `det (v_0 ... v_n; 1 ... 1) / (n+1)! * ∑ f(v_i)`, and asks
for an error estimate that shows with what power of the volume, or what order of derivatives of `f`,
the error scales.

The former edition computes the error for a quadratic polynomial on an interval (`n = 1`), so it
has neither the simplex nor a general `f`.

This edition, for every `n ≥ 1`, every nondegenerate simplex and every `M ≥ 0`:
* Among all `f` that are `C^2` on `S` with second derivative of operator norm at most `M` on `S`,
  the largest absolute error is attained and equals
  `M * vol(S) * ∑_{i<j} |v_i - v_j|^2 / (2 (n+1) (n+2))`.
* For the simplices `p + t S` of a fixed shape (`t > 0`), this largest error is
  `K * M * vol(p + t S)^(1 + 2/n)`, where `K > 0` depends only on the vertices `v_i`.

So second derivatives control the error, and for a fixed shape the power of the volume is `1 + 2/n`.

Conventions: sufficiently nice is read as `C^2` on `S`; the determinant is taken in absolute value,
because its sign depends on the order of the vertices; norms are Euclidean; derivatives are taken
within `S`, so `f` matters only on `S`.
The request of the source for suggestions on strategies is not a mathematical statement and is not
treated.
-/

namespace OMA.S_mo_431214_c2

/-- The simplex with vertices `v 0, ..., v n`. -/
def simplex {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range v)

/-- The matrix of the source: column `j` is the vertex `v j` followed by an entry `1`. -/
def vertexMatrix {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => Fin.snoc (α := fun _ => ℝ) (fun k => v j k) 1 i

/-- The generalized trapezoid rule of the source. -/
noncomputable def trapezoid {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  1 / ((n + 1).factorial : ℝ) * |(vertexMatrix v).det| * ∑ i, f (v i)

/-- The absolute errors of the rule over all `f` that are `C^2` on the simplex with second
derivative bounded by `M` there. -/
def errors {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (M : ℝ) : Set ℝ :=
  {e | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ 2 f (simplex v) ∧
    (∀ x ∈ simplex v, ‖iteratedFDerivWithin ℝ 2 f (simplex v) x‖ ≤ M) ∧
    e = |(∫ x in simplex v, f x) - trapezoid v f|}

theorem main : ∀ n : ℕ, 0 < n → ∀ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
    AffineIndependent ℝ v →
      (∀ M : ℝ, 0 ≤ M → IsGreatest (errors v M)
        (M * MeasureTheory.volume.real (simplex v) *
          (∑ i, ∑ j ∈ Finset.Ioi i, ‖v i - v j‖ ^ 2) / (2 * (n + 1) * (n + 2)))) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ (p : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 < t → ∀ M : ℝ, 0 ≤ M →
        IsGreatest (errors (fun i => p + t • v i) M)
          (K * M * MeasureTheory.volume.real (simplex fun i => p + t • v i) ^
            (1 + 2 / (n : ℝ))) := by
  sorry

end OMA.S_mo_431214_c2
