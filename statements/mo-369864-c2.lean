-- corrects: mo-369864
import Mathlib

/-!
# The sup norm estimate for the penalized transport equation on a finite slab

Source: https://mathoverflow.net/questions/369864
Credit: @yhay81

The source considers, for `η ∈ [0, L]` and `φ` in the circle, the penalized transport equation

  `λ f + sin φ ∂_η f + F(η) cos φ ∂_φ f + f = H(η, φ)`

with data `f(0, φ) = h(φ)` on one half of the directions and the reflection condition
`f(L, φ) = f(L, -φ)`; it writes `F = -∂_η V`. It assumes that everything is as nice as necessary
and wants to justify two things from a paper of Lei Wu and Yan Guo (arXiv 1404.2583):

1. along a characteristic, where `cos φ · e^{-V(η)}` is a constant `E`, the equation simplifies to
   `λ f + sin φ (df/dη) + f = H`;
2. `the ultimate goal`: the bound `‖f‖_∞ ≤ ‖H‖_∞ + ‖h‖_∞`.

The former edition only stated that `cos φ · e^{-V(η)}` is constant along characteristics, which
the source already derives. This edition states both 1 and 2.

Conventions.
* A solution is a classical one: `f` is differentiable on the closed slab `[0, L] × ℝ` as a function
  of two variables, `2π`-periodic in `φ`, and satisfies the equation at every point of the slab
  (with one-sided `η`-derivatives at `η = 0` and `η = L`), including the directions with
  `sin φ = 0`. Existence of such a solution, and the bound for less regular solutions, are not
  treated. No regularity of `F`, `h`, `H` is assumed separately.
* `L > 0` is assumed in 1 and 2, and `λ ≥ 0` is assumed in 2. The source does not state a sign for
  `λ`, which is the penalization parameter. Statement 1 is for every real `λ`.
* In 1, the characteristic is written as a graph `φ = Φ(η)` over an open interval on which
  `sin Φ ≠ 0`. The derivative is the total derivative of `η ↦ f(η, Φ(η))`, as in the paper, which
  prints `df/dη` there; the source prints a partial derivative. The total derivative contains the
  `∂_φ f` term.
* In 2, the norms are expressed by arbitrary upper bounds `A` of `|H|` on the slab and `B` of `|h|`
  on the directions where `h` is prescribed.
* The sign. The source prescribes `h` at `η = 0` for `sin φ < 0`, as does the paper in its slab
  problem. The paper's solution formula and its norm of `h` use `sin φ > 0`, the directions that
  enter the slab at `η = 0`. The bound is stated for `sin φ > 0`. The last clause states that with
  the condition `sin φ < 0`, taken literally, the bound fails.
* Not treated here: the remark at the end of the source that there should be a general theorem on
  `L^∞` bounds for equations `a · ∇f + b f + c = 0` with partial boundary data.
-/

namespace OMA.S_mo_369864_c2

open Set

/-- `f` is a classical solution of the penalized slab problem with coefficient `F`, right-hand side
`H`, reflection at `η = L`, and data `h` at `η = 0` prescribed for the directions in `D`. -/
def IsSolution (L lam : ℝ) (F h : ℝ → ℝ) (H f : ℝ → ℝ → ℝ) (D : Set ℝ) : Prop :=
  DifferentiableOn ℝ (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 L ×ˢ univ) ∧
  (∀ η ∈ Icc 0 L, ∀ φ, f η (φ + 2 * Real.pi) = f η φ) ∧
  (∀ η ∈ Icc 0 L, ∀ φ,
    lam * f η φ + Real.sin φ * derivWithin (fun t => f t φ) (Icc 0 L) η
      + F η * Real.cos φ * deriv (fun t => f η t) φ + f η φ = H η φ) ∧
  (∀ φ ∈ D, f 0 φ = h φ) ∧
  (∀ φ, f L φ = f L (-φ))

/-- The bound `‖f‖_∞ ≤ ‖H‖_∞ + ‖h‖_∞` for all `L > 0`, all `λ ≥ 0` and all solutions with data
prescribed on `D`. -/
def SupBound (D : Set ℝ) : Prop :=
  ∀ (L lam A B : ℝ) (F h : ℝ → ℝ) (H f : ℝ → ℝ → ℝ), 0 < L → 0 ≤ lam →
    IsSolution L lam F h H f D →
    (∀ η ∈ Icc 0 L, ∀ φ, |H η φ| ≤ A) → (∀ φ ∈ D, |h φ| ≤ B) →
      ∀ η ∈ Icc 0 L, ∀ φ, |f η φ| ≤ A + B

/-- The simplified equation along characteristics: if `cos Φ(η) · e^{-V(η)} = E` on `(a, b)` and
`sin Φ ≠ 0` there, then `g(η) = f(η, Φ(η))` satisfies `λ g + sin Φ · g' + g = H(η, Φ(η))`. -/
def SimplifiedAlongCharacteristics (D : Set ℝ) : Prop :=
  ∀ (L lam : ℝ) (F h : ℝ → ℝ) (H f : ℝ → ℝ → ℝ), 0 < L →
    IsSolution L lam F h H f D →
    ∀ (V Φ : ℝ → ℝ) (E a b : ℝ), Ioo a b ⊆ Icc 0 L →
      (∀ η ∈ Ioo a b, HasDerivAt V (-F η) η) → DifferentiableOn ℝ Φ (Ioo a b) →
      (∀ η ∈ Ioo a b, Real.cos (Φ η) * Real.exp (-V η) = E) →
      (∀ η ∈ Ioo a b, Real.sin (Φ η) ≠ 0) →
        ∀ η ∈ Ioo a b, ∃ g' : ℝ, HasDerivAt (fun t => f t (Φ t)) g' η ∧
          lam * f η (Φ η) + Real.sin (Φ η) * g' + f η (Φ η) = H η (Φ η)

/-- The equation simplifies along characteristics, the sup norm bound holds with data on the
incoming directions `sin φ > 0`, and it fails with data prescribed only for `sin φ < 0`. -/
theorem main :
    (∀ D : Set ℝ, SimplifiedAlongCharacteristics D) ∧
    SupBound {φ | 0 < Real.sin φ} ∧
    ¬ SupBound {φ | Real.sin φ < 0} := by
  sorry

end OMA.S_mo_369864_c2
