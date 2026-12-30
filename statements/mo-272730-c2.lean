-- corrects: mo-272730
import Mathlib

/-!
# Regularity of weak solutions of div((det ∇f)^(1-2/d) ∇f) = 0

Source: https://mathoverflow.net/questions/272730
Credit: @yhay81

The question: let `Ω ⊂ ℝ^d` be a nice bounded domain and let `f ∈ W^{1,p}(Ω; ℝ^d)`, `p ≥ 1`, be a weak
solution of `div((det ∇f)^(1-2/d) ∇f) = 0`. Is `f` automatically a classical solution?
The asker settles `d = 2` (Laplace equation) and expects a positive answer for `d > 2`.

The theorem below is the negative answer for every `d ≥ 3`, every `p ∈ [1, ∞]` and every nonempty bounded
open `Ω`. The reason is the one given by Michael Renardy in a comment: the equation holds
whenever `det ∇f = 0`, and this does not imply any regularity.
So for `d ≥ 3` regularity cannot be deduced from the structure of the equation, which the source asks at its end.

The former edition states only that `(|x₀|, 0, 0, 0)` is continuous, is not differentiable at `0`, and has
zero Jacobian determinant where `x₀ ≠ 0`; it contains neither the Sobolev space, nor the weak equation,
nor the regularity question.

Conventions.
* The source does not say what the power means when `det ∇f < 0`. The function `P` stands for `t ↦ t^(1-2/d)`;
  it is prescribed for `t ≥ 0` only, so the theorem covers every convention for negative `t`.
* `f` is a function up to equality almost everywhere, so the question is whether some `g` equal to `f`
  almost everywhere in `Ω` is a classical solution.
* `IsClassicalSolution` asks only that the derivatives in the equation exist at every point of `Ω` and that the equation
  holds there. Asking in addition for continuous derivatives would only make the negative answer weaker.

Not treated: the case `d = 2`, and the variant proposed by Asaf Shachar in a comment, about weak solutions
that are immersions almost everywhere.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_272730_c2

/-- The space `ℝ^d` with its Euclidean norm. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Smooth real functions with compact support contained in `Ω`. -/
def IsTest {d : ℕ} (Ω : Set (E d)) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- `G` is the weak gradient of `f` in `Ω`: both are locally integrable in `Ω`, and
`∫ (∂_v φ) f = - ∫ φ G v` for all test functions `φ` and all directions `v`. -/
def HasWeakGradient {d : ℕ} (Ω : Set (E d)) (f : E d → E d) (G : E d → E d →L[ℝ] E d) : Prop :=
  LocallyIntegrableOn f Ω ∧ LocallyIntegrableOn G Ω ∧
    ∀ φ, IsTest Ω φ → ∀ v : E d,
      ∫ x in Ω, fderiv ℝ φ x v • f x = - ∫ x in Ω, φ x • G x v

/-- `f ∈ W^{1,p}(Ω; ℝ^d)`: `f` and its weak gradient are in `L^p(Ω)`. -/
def MemW1p {d : ℕ} (Ω : Set (E d)) (p : ℝ≥0∞) (f : E d → E d) : Prop :=
  MemLp f p (volume.restrict Ω) ∧
    ∃ G, HasWeakGradient Ω f G ∧ MemLp G p (volume.restrict Ω)

/-- The field `(det G)^(1-2/d) G`, where `P` is the power function. -/
noncomputable def flux {d : ℕ} (P : ℝ → ℝ) (G : E d → E d →L[ℝ] E d) (x : E d) : E d →L[ℝ] E d :=
  P (G x).det • G x

/-- `f` is a weak solution in `Ω`: for its weak gradient `G`, the flux is locally integrable in `Ω` and
`∫ ∑ i, (∂_i φ) (flux e_i) = 0` for all test functions `φ`. -/
def IsWeakSolution {d : ℕ} (P : ℝ → ℝ) (Ω : Set (E d)) (f : E d → E d) : Prop :=
  ∃ G, HasWeakGradient Ω f G ∧ LocallyIntegrableOn (flux P G) Ω ∧
    ∀ φ, IsTest Ω φ →
      ∫ x in Ω, ∑ i : Fin d, fderiv ℝ φ x (EuclideanSpace.single i 1) •
        flux P G x (EuclideanSpace.single i 1) = 0

/-- `g` is a classical solution in `Ω`: at every point of `Ω` the function `g` and its flux are differentiable,
and the divergence `∑ i, ∂_i (flux e_i)` is zero. -/
def IsClassicalSolution {d : ℕ} (P : ℝ → ℝ) (Ω : Set (E d)) (g : E d → E d) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (flux P (fderiv ℝ g)) x ∧
    ∑ i : Fin d, fderiv ℝ (fun y => flux P (fderiv ℝ g) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) = 0

/-- For no `d ≥ 3`, no `p ≥ 1` and no nonempty bounded open `Ω` are all weak solutions in `W^{1,p}(Ω; ℝ^d)`
classical solutions. -/
theorem main : ∀ d : ℕ, 3 ≤ d → ∀ p : ℝ≥0∞, 1 ≤ p →
    ∀ P : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → P t = t ^ (1 - 2 / (d : ℝ))) →
    ∀ Ω : Set (E d), IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty →
      ¬ ∀ f : E d → E d, MemW1p Ω p f → IsWeakSolution P Ω f →
        ∃ g : E d → E d, g =ᵐ[volume.restrict Ω] f ∧ IsClassicalSolution P Ω g := by
  sorry

end OMA.S_mo_272730_c2
