-- corrects: mo-321017
import Mathlib

/-!
# Prescribing the cofactor of a convex Hessian against the normal on the boundary

Source: https://mathoverflow.net/questions/321017
Credit: @yhay81

Question. D is a convex domain in ℝ^d with smooth boundary, and V is a smooth vector field on ∂D
with ∫ V ds = 0, with ∫ (v_i x_j - v_j x_i) ds = 0 for all i, j, and with V · n ≥ 0, where n is the
outward unit normal. Is there a convex function φ on D such that cof(D²φ) n = V on ∂D?

The theorem below answers this in the negative in every dimension d ≥ 2: there are a bounded D and
a V satisfying all the hypotheses, even with V · n > 0 on the whole boundary, for which no such φ
exists. This includes d = 2, where the source says that the answer is yes because the equation is
linear; a solution of the linear equation need not be convex. The source also wishes to know
whether the problem has been investigated before; that is not treated here.

Idea of the proof. A solution satisfies ∫ v_1 x_1 ds = ∫ cof(D²φ)_11 dx ≥ 0, with the integrals over
∂D and D. On the unit ball, V(x) = (1/8 + x_1²) x - x_1 e_1 satisfies the hypotheses, with
V · n = 1/8, but the integral of v_1 x_1 is negative.

The former edition allowed d = 1 and unbounded D, and it was refuted with a half-line.

Conventions. The source writes φ : D → ℝ^d, but a convex function with a Hessian is real-valued,
so φ : D → ℝ here. The source does not specify the regularity of φ; here φ is C² in D and its
Hessian extends continuously to the closure of D, and the extension H gives the values of D²φ on
∂D. V is the restriction to ∂D of a smooth field on ℝ^d. The cofactor matrix is the transpose of
the adjugate, and ds is the (d-1)-dimensional Hausdorff measure in its Euclidean normalization.
-/

namespace OMA.S_mo_321017_c2

open MeasureTheory Topology Matrix
open scoped ContDiff RealInnerProductSpace

/-- Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The boundary of `D` is smooth with outward unit normal `n`: near each boundary point, `D` is
the set where a smooth function `ρ` is negative, and the gradient of `ρ` at that point is a
positive multiple of the unit vector `n x`. -/
def SmoothBoundaryWithNormal {d : ℕ} (D : Set (Space d)) (n : Space d → Space d) : Prop :=
  ∀ x ∈ frontier D, ‖n x‖ = 1 ∧ ∃ ρ : Space d → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ᶠ y in 𝓝 x, y ∈ D ↔ ρ y < 0) ∧ ∃ c : ℝ, 0 < c ∧ HasGradientAt ρ (c • n x) x

/-- The integral conditions on `V`: its integral over the boundary is zero, and so is the integral
of every `v_i x_j - v_j x_i`. -/
def Balanced {d : ℕ} (D : Set (Space d)) (V : Space d → Space d) : Prop :=
  IntegrableOn V (frontier D) μHE[d - 1] ∧
  ∫ x in frontier D, V x ∂μHE[d - 1] = 0 ∧
  ∀ i j : Fin d, ∫ x in frontier D, (V x i * x j - V x j * x i) ∂μHE[d - 1] = 0

/-- The Hessian matrix of `φ` at `x`. -/
noncomputable def hessian {d : ℕ} (φ : Space d → ℝ) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- `φ` is a convex function on `D`, twice continuously differentiable up to the boundary, with
`cof(D²φ) n = V` on the boundary. -/
def IsSolution {d : ℕ} (D : Set (Space d)) (n V : Space d → Space d) (φ : Space d → ℝ) : Prop :=
  ConvexOn ℝ D φ ∧ ContDiffOn ℝ 2 φ D ∧
  ∃ H : Space d → Matrix (Fin d) (Fin d) ℝ, ContinuousOn H (closure D) ∧
    (∀ x ∈ D, H x = hessian φ x) ∧
    ∀ x ∈ frontier D, ∀ i, ((H x).adjugateᵀ *ᵥ (n x).ofLp) i = V x i

/-- In every dimension `d ≥ 2` the answer to the question is no, even if `V · n > 0`. -/
theorem main : ∀ d : ℕ, 2 ≤ d →
    ∃ (D : Set (Space d)) (n V : Space d → Space d),
      IsOpen D ∧ D.Nonempty ∧ Bornology.IsBounded D ∧ Convex ℝ D ∧
      SmoothBoundaryWithNormal D n ∧ ContDiff ℝ ∞ V ∧ Balanced D V ∧
      (∀ x ∈ frontier D, 0 < ⟪V x, n x⟫) ∧
      ¬ ∃ φ : Space d → ℝ, IsSolution D n V φ := by
  sorry

end OMA.S_mo_321017_c2
