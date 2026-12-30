-- corrects: mo-255273
import Mathlib

/-!
# A 24-point integration scheme on the sphere and its second-derivative error term

Source: https://mathoverflow.net/questions/255273
Credit: @yhay81

The source approximates the integral of `f` over the unit sphere by a sum over the 24 points
`(0, ±1, ±2) / √5, ...`, asks whether the error is at most
`C * max over unit ξ of |ξᵀ H(0) ξ|` with `H` the Hessian of `f`, and asks for the best constant `C`.
Later in the post (`Comment #1`) it tries, in place of this error term, the maximum over the
sphere of the absolute values of all second partial derivatives, and suggests polynomials or `C²` functions as
the class of `f`.

The theorem has two parts.
1. For the term with `H(0)` no constant `C` works, even if `f` is restricted to polynomials. So
   there is no best constant for this term.
2. For the term of `Comment #1` the estimate holds for all `C²` functions with a finite constant, and
   there is a best (least) one, which is positive. Its numerical value is not determined here.

Conventions. Every node has weight `4π / 24`, so that constants are integrated exactly; the source
omits the weight, and Robert Israel asks for such a normalization in a comment. The former edition
used weight 1, where already the constant function 1 refutes the estimate, and did not treat the
error term of `Comment #1`. The function `f` is defined on the ambient space, and its derivatives are
the ambient ones, as in the source. The source writes `<`; here it is `≤`, because both sides
vanish for constant `f`.

Part 1 follows the comment of Alex Gavrilov that polynomials of high order can have `H(0) = 0` and
a nonzero error.
-/

namespace OMA.S_mo_255273_c2

open MeasureTheory

/-- Three-dimensional Euclidean space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The integer solutions of `x² + y² + z² = 5`, that is `(0, ±1, ±2)` and its permutations. -/
noncomputable def nodes : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-2) 2).filter fun a => a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 5

/-- The point `a / √5` of the unit sphere. -/
noncomputable def point (a : Fin 3 → ℤ) : E := WithLp.toLp 2 fun i => (a i : ℝ) / √5

/-- The error of the scheme: surface integral minus the sum with weights `4π / 24`. -/
noncomputable def schemeError (f : E → ℝ) : ℝ :=
  |(∫ x : Metric.sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere)
    - 4 * Real.pi / 24 * ∑ a ∈ nodes, f (point a)|

/-- The Hessian matrix of second partial derivatives of `f` at `x`. -/
noncomputable def hessian (f : E → ℝ) (x : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

/-- The first error term of the source: the maximum of `|ξᵀ H(0) ξ|` over unit vectors `ξ`. -/
noncomputable def originTerm (f : E → ℝ) : ℝ :=
  ⨆ ξ : Metric.sphere (0 : E) 1, |∑ i, ∑ j, ξ.1 i * hessian f 0 i j * ξ.1 j|

/-- The error term of Comment #1: the maximum over the sphere of all `|∂ᵢ∂ⱼ f|`. -/
noncomputable def sphereTerm (f : E → ℝ) : ℝ :=
  ⨆ q : Metric.sphere (0 : E) 1 × Fin 3 × Fin 3, |hessian f q.1 q.2.1 q.2.2|

theorem main :
    (¬ ∃ C : ℝ, ∀ p : MvPolynomial (Fin 3) ℝ,
      schemeError (fun x => MvPolynomial.eval x.ofLp p)
        ≤ C * originTerm (fun x => MvPolynomial.eval x.ofLp p)) ∧
    ∃ C : ℝ, 0 < C ∧
      IsLeast {C : ℝ | ∀ f : E → ℝ, ContDiff ℝ 2 f → schemeError f ≤ C * sphereTerm f} C := by
  sorry

end OMA.S_mo_255273_c2
