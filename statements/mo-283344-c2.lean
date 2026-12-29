-- corrects: mo-283344
import Mathlib

/-!
# Larger inter-class distances and the least-squares training error

Source: https://mathoverflow.net/questions/283344 (asked by le4m)
Credit: @yhay81

The question asks for a proof of a conjecture with parts (a), (b), (c). This edition treats part (a).
Samples `x i`, `x' i` in `ℝ^d` carry the same labels `y i ∈ {a, b}`. Put `β = (XᵀX)⁻¹ Xᵀ y` and
`ε = X β - y`, where the rows of `X` are the `x i`, and define `ε'` from the `x' i` in the same way.
Part (a) says: if all distances inside a class are the same for `x` and `x'`, and all distances between
the classes are smaller for `x` than for `x'`, then `‖ε‖ > ‖ε'‖`.

In a comment, user44143 gave a counterexample without repeated labels, `x' = 2 x`, where `ε = ε'`.
The asker replied that this is a triviality that should not be included, and that one may change
all the `<` to `≤`. Therefore both forms are stated here, the strict one and the one with `≤`, and only
for data in which each of the two classes contains two distinct points. The theorem says that both
forms are false. As they are restricted to such data, the unrestricted forms are false too.

The former edition also allowed an empty sample. Then both residuals are zero, and the strict
conjecture fails without any data. Here this is excluded.

Conventions: the norms are Euclidean, `XᵀX` and `X'ᵀX'` are assumed invertible, as the formula for `β`
requires, and there is no separate intercept, as in the source. In the counterexample of the
proof the first coordinate of every sample is `1`, so it is also one for regression with an intercept.

Not treated: the probabilistic parts (b) and (c), and the general questions about which techniques to
use and whether to change the problem.
-/

namespace OMA.S_mo_283344_c2

open Matrix

/-- The matrix `X` whose rows are the samples. -/
def design {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin d) ℝ :=
  Matrix.of fun i j => x i j

/-- The coefficient vector `β = (XᵀX)⁻¹ Xᵀ y`. -/
noncomputable def coeff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    Fin d → ℝ :=
  ((design x)ᵀ * design x)⁻¹ *ᵥ ((design x)ᵀ *ᵥ y)

/-- The residual vector `ε = X β - y`. -/
noncomputable def residual {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (design x *ᵥ coeff x y - y)

/-- Binary labelled data for which `β` is defined: every label is `a` or `b`, each of the two classes
contains two distinct points, and `XᵀX` is invertible. -/
def Admissible {N d : ℕ} (a b : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) : Prop :=
  a ≠ b ∧ (∀ i, y i = a ∨ y i = b) ∧
    (∃ i j, y i = a ∧ y j = a ∧ x i ≠ x j) ∧ (∃ i j, y i = b ∧ y j = b ∧ x i ≠ x j) ∧
    IsUnit ((design x)ᵀ * design x)

/-- Part (a) as posed, with strict inequalities. -/
def StrictConjecture : Prop :=
  ∀ (N d : ℕ) (a b : ℝ) (x x' : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ),
    Admissible a b x y → Admissible a b x' y →
    (∀ i j k, y i = y j → y j ≠ y k →
      ‖x i - x j‖ = ‖x' i - x' j‖ ∧ ‖x i - x k‖ < ‖x' i - x' k‖) →
    ‖residual x y‖ > ‖residual x' y‖

/-- Part (a) with every strict inequality replaced by a weak one, as the asker proposes in a
comment. -/
def WeakConjecture : Prop :=
  ∀ (N d : ℕ) (a b : ℝ) (x x' : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ),
    Admissible a b x y → Admissible a b x' y →
    (∀ i j k, y i = y j → y j ≠ y k →
      ‖x i - x j‖ = ‖x' i - x' j‖ ∧ ‖x i - x k‖ ≤ ‖x' i - x' k‖) →
    ‖residual x y‖ ≥ ‖residual x' y‖

/-- Both forms of conjecture (a) are false. -/
theorem main : ¬ StrictConjecture ∧ ¬ WeakConjecture := by
  sorry

end OMA.S_mo_283344_c2
