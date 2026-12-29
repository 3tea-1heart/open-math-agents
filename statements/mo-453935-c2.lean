-- corrects: mo-453935
import Mathlib

/-!
# Implicit selections when the Jacobian is not of full rank

Source: https://mathoverflow.net/questions/453935
Credit: @yhay81

The source shows, as an image, a result from the book of Dontchev and Rockafellar and says that it
requires the Jacobian (here `A = ∇_x f(p̄, x̄)`, an `m × n` matrix) to be of full rank `m`. It asks
whether this can be relaxed to: the columns of `∇_p f(p̄, x̄)` lie in the column space of `A`,
with the conclusion `∇s(p̄) = A† ∇_p f(p̄, x̄)`, where `A†` is the Moore-Penrose pseudoinverse.

The former edition also asked the range condition to produce the selection `s`, and was refuted by an
example without any selection. Here the existence of a local selection that is strictly
differentiable at `p̄` is a hypothesis, and only the formula for the derivative is in question: the
statement says that then some such selection has the derivative given by the formula.

Conventions. `f` is strictly differentiable at `(p̄, x̄)`, `f (p̄, x̄) = 0`, and `m ≤ n`
(without which rank `m` is impossible). `B` is the matrix `∇_p f(p̄, x̄)`. A local selection is a function `s` with `s p̄ = x̄` and `f (p, s p) = 0` for all
`p` near `p̄`. `A†` is given by the four Penrose equations. The source writes the formula without a
minus sign, while differentiating `f (p, s p) = 0` gives `A ∇s(p̄) = -B`; the statement accepts either
sign, so that its refutation does not depend on the sign.

The statement is false. The refutation uses `f (p, x) = (x₁ + p, (x₂ - p)²)` at the origin, where
`x = (-p, p)` is the only solution for each `p`.

Not treated: the request for a reference on such a result and its extensions.
-/

namespace OMA.S_mo_453935_c2

open Filter Topology

/-- The continuous linear map `v ↦ M v` given by a real matrix `M`. -/
noncomputable def toMap {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

/-- `P` is the Moore-Penrose pseudoinverse of `A` (the four Penrose equations). -/
def IsPseudoinverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  A * P * A = A ∧ P * A * P = P ∧ (A * P).transpose = A * P ∧ (P * A).transpose = P * A

/-- `s` is a local selection around `p₀` for `x₀` of the solution mapping `p ↦ {x | f (p, x) = 0}`. -/
def IsLocalSelection {d n m : ℕ} (f : (Fin d → ℝ) × (Fin n → ℝ) → (Fin m → ℝ))
    (p₀ : Fin d → ℝ) (x₀ : Fin n → ℝ) (s : (Fin d → ℝ) → (Fin n → ℝ)) : Prop :=
  s p₀ = x₀ ∧ ∀ᶠ p in 𝓝 p₀, f (p, s p) = 0

theorem main : ∀ (d n m : ℕ), m ≤ n →
    ∀ (f : (Fin d → ℝ) × (Fin n → ℝ) → (Fin m → ℝ)) (p₀ : Fin d → ℝ) (x₀ : Fin n → ℝ)
      (B : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin m) ℝ),
      f (p₀, x₀) = 0 →
      HasStrictFDerivAt f ((toMap B).coprod (toMap A)) (p₀, x₀) →
      (∀ j, B.col j ∈ Submodule.span ℝ (Set.range A.col)) →
      IsPseudoinverse A P →
      (∃ s, IsLocalSelection f p₀ x₀ s ∧ ∃ s' : (Fin d → ℝ) →L[ℝ] (Fin n → ℝ),
        HasStrictFDerivAt s s' p₀) →
      ∃ s, IsLocalSelection f p₀ x₀ s ∧
        (HasStrictFDerivAt s (toMap (-(P * B))) p₀ ∨ HasStrictFDerivAt s (toMap (P * B)) p₀) := by
  sorry

end OMA.S_mo_453935_c2
