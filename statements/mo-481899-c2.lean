-- corrects: mo-481899
import Mathlib

/-!
# Is the squared norm of the discrete delta function at most `C n` for ridge functions?

Source: https://mathoverflow.net/questions/481899/representation-of-dirac-delta-distribution-in-subspace-of-functions
Credit: @yhay81

**The question.** Let `Ω ⊂ ℝ^d` be closed and bounded, and let `V` be the span in `L²(Ω)` of `n` linearly
independent functions `φ_i(x) = max(ν_i · x + t_i, 0)`, where the `ν_i` are different unit vectors and the
`t_i` are different scalars. For `x* ∈ Ω` let `w ∈ V` be the function with `∫_Ω φ_i w = φ_i(x*)` for all
`i`, so that `w` acts on `V` like the delta distribution at `x*`. The post says: "I would like to show that
`‖w‖² ≤ C n` for some constant `C`", that is, the squared norm of `w` scales as the number `n` of basis
functions. In the comments the asker adds that `C` can depend on characteristics of the basis functions,
"i.e. the norm or something like that", and that a plot of `‖w‖²` against `n` should be a straight line.

**The formal statement.** To compare different `n`, take one infinite sequence `φ_0, φ_1, φ_2, …` of such
functions and let `V_n` be the span of the first `n` of them. The statement says that there is a constant
`C` with `‖w‖² ≤ C n` for all `n`, where `w ∈ V_n` is the function above.

* `C` may depend on `d`, on `Ω`, on `x*` (called `p` below) and on the whole sequence, but not on `n`. This
  is more freedom than the asker gives to `C`, so a refutation also refutes every version in which `C`
  depends only on `Ω`, `x*` and bounds for the norms.
* The squared norms `∫_Ω φ_i²` lie between two positive constants `m₀` and `m₁`. This is included because the
  asker lets `C` depend on the norms: a failure that is caused by norms tending to `0` or to infinity does not
  count. (Replacing `φ_i` by a positive multiple changes neither `V_n` nor `w`.)
* Linear independence is that of the restrictions to `Ω`, as functions on the points of `Ω`. If `Ω` is the
  closure of its interior, as for the square of the counterexample, this is the same as linear independence
  in `L²(Ω)`; then the Gram matrix of `φ_0, …, φ_{n-1}` is positive definite, so `w` exists and is unique, as
  the post explains. (For other `Ω`, for example a square with an isolated point added, the formal hypothesis
  is weaker than independence in `L²(Ω)`, and the statement speaks about every `w` with the required
  property. The refutation does not use this.) Here `w` is given by its representative in the span of the
  functions `φ_i` on the whole space.

**The answer.** The statement is false, already for a square in the plane and `x*` its centre. The
accompanying file refutes it, with a sequence for which `‖w‖²` grows exponentially in `n`. The idea is that
three functions with almost equal directions and nearby breakpoints combine to a narrow hat function at `x*`.
The question has no answer on the site. A comment under the question doubts the bound in general and suggests
narrow high bumps, without a calculation; the construction with ridge functions is our own.

The post also asks whether anything more must be assumed about the functions `φ_i`. The refutation shows that
something more is needed, even if their norms are bounded above and away from `0`; which additional
assumptions suffice is not treated here.

**What was wrong before.** The former edition refuted only the reading in which `C` is the same for all
functions `φ_i`. It used one function, or `n` functions with the same unit vector, whose norms tend to `0`.
The asker allows `C` to depend on the norms and wants different unit vectors.
-/

namespace OMA.S_mo_481899_c2

open MeasureTheory

/-- The ridge function `x ↦ max(ν · x + t, 0)` on `ℝ^d`. -/
noncomputable def ridge {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (inner ℝ ν x + t) 0

theorem main :
    ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))), IsCompact Ω → ∀ p ∈ Ω,
    ∀ (ν : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ → ℝ),
    (∀ i, ‖ν i‖ = 1) → Function.Injective ν → Function.Injective t →
    LinearIndependent ℝ (fun (i : ℕ) (x : Ω) => ridge (ν i) (t i) x) →
    ∀ m₀ m₁ : ℝ, 0 < m₀ →
    (∀ i, m₀ ≤ ∫ x in Ω, ridge (ν i) (t i) x ^ 2) →
    (∀ i, ∫ x in Ω, ridge (ν i) (t i) x ^ 2 ≤ m₁) →
    ∃ C : ℝ, ∀ n : ℕ, ∀ w ∈ Submodule.span ℝ (Set.range fun i : Fin n => ridge (ν i) (t i)),
      (∀ i : Fin n, ∫ x in Ω, ridge (ν i) (t i) x * w x = ridge (ν i) (t i) p) →
      ∫ x in Ω, w x ^ 2 ≤ C * n := by
  sorry

end OMA.S_mo_481899_c2
