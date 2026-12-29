-- corrects: arxiv-1905.01694
import Mathlib

/-!
# Not every function in the class M is starlike

Source: https://arxiv.org/abs/1905.01694 (R. M. Ali, M. Obradović, S. Ponnusamy, Differential
Inequalities and Univalent Functions)
Credit: @yhay81

The paper closes its section on examples with a conjecture, also announced in the abstract: the
class `M` is not contained in the class `S*` of starlike functions. This edition states that
conjecture. The former edition stated a different result of the paper, the closure of `M` and
related classes under harmonic means.

Conventions.
* `𝔻` is the open unit disk. `A` consists of the functions holomorphic in `𝔻` with `f 0 = 0` and
  `f' 0 = 1`.
* `M` consists of the `f` in `A` with `|z² (z / f(z))'' + f'(z) (z / f(z))² - 1| ≤ 1` in `𝔻`.
  This presupposes that `z / f(z)` is holomorphic in `𝔻`, so `f(z) ≠ 0` for `z ≠ 0` is required
  explicitly. At `z = 0` the quotient has the removable value `1` and the expression is `0`; as
  Lean divides by zero differently, the inequality is imposed for `z ≠ 0`.
* `S*` consists of the `f` in `A` that are univalent in `𝔻` and map `𝔻` onto a domain that is
  starlike with respect to the origin.

The proof uses an explicit `f` for which `z / f(z)` is a polynomial of degree 4.

Not treated here: the two-part conjecture on harmonic means of univalent and of convex functions
that the paper quotes from earlier work, and its remark that it is not clear whether certain
functions `f_n` from an example for the related class `P` are starlike for large `n`.
-/

namespace OMA.S_arxiv_1905_01694_c2

open Metric

/-- The class `A`: holomorphic in the unit disk, with `f 0 = 0` and `f' 0 = 1`. -/
def classA : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1}

/-- The class `M`. -/
def classM : Set (ℂ → ℂ) :=
  {f | f ∈ classA ∧ (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0) ∧
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      ‖z ^ 2 * iteratedDeriv 2 (fun w => w / f w) z + deriv f z * (z / f z) ^ 2 - 1‖ ≤ 1}

/-- The class `S*`: univalent functions of class `A` whose image of the unit disk is starlike with
respect to the origin. -/
def starlikeClass : Set (ℂ → ℂ) :=
  {f | f ∈ classA ∧ Set.InjOn f (ball 0 1) ∧ StarConvex ℝ 0 (f '' ball 0 1)}

/-- The conjecture: the class `M` is not contained in `S*`. -/
theorem main : ¬ (classM ⊆ starlikeClass) := by
  sorry

end OMA.S_arxiv_1905_01694_c2
