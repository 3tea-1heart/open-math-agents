-- corrects: mo-128670
import Mathlib

/-!
# An expression with an alternating trilinear form, written in terms of the determinant and a symmetric bilinear form

Source: https://mathoverflow.net/questions/128670
Credit: @yhay81

The question. Let `V` be a vector space over a field `F`, `f : V³ → F` an alternating trilinear form
and `σ : V² → F` a symmetric bilinear form. Must there be a constant `c ∈ F` with
`f(x₁, x₂, x₃) f(y₁, y₂, y₃) = c · det (σ(xᵢ, yⱼ))` for all `xᵢ, yⱼ ∈ V`? If this is
overgeneralized, what is the correct property? The asker met it in a book by MacLachlan and Reid, for
complex `2 × 2` matrices of trace `0` with `f = tr (x₁ x₂ x₃)`, `σ = tr (x₁ x₂)` and `c = -1/2`.

The former edition stated only the general claim, for all symmetric `σ`. It can be refuted by taking
`σ = 0` and `f` a determinant, a degenerate case that says little about the question.

Stated here (items 2 and 3 over every field):
1. the general claim, for all `F`, `V`, `f` and `σ`, is false even if `σ` is required to be
   nondegenerate;
2. for `V` of finite dimension and `σ` nondegenerate, the property holds for every `f` if and only if
   `dim V ≤ 3`;
3. for an arbitrary `V` and a single pair `(f, σ)`, the property holds if and only if `f = 0`, or
   `σ` has rank `3` and `f` vanishes as soon as one argument lies in the radical of `σ`;
4. the identity for complex `2 × 2` matrices of trace `0`, with `c = -1/2`.

Conventions. The rank of `σ` is the dimension of the range of `u ↦ σ(u, ·)`, and its radical is the
kernel of this map. Mathlib's `finrank` is `0` for a space of infinite dimension, so `finrank = 3` in
item 3 means that the dimension is exactly `3`.

Not treated: the request for an elegant way to see the property, which is not a formal statement.
-/

namespace OMA.S_mo_128670_c2

/-- The property in the question: for some constant `c`, the identity
`f(x₁, x₂, x₃) f(y₁, y₂, y₃) = c · det (σ(xᵢ, yⱼ))` holds for all `xᵢ, yⱼ ∈ V`. -/
def HasConstant {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F) : Prop :=
  ∃ c : F, ∀ x y : Fin 3 → V,
    f x * f y = c * Matrix.det (Matrix.of fun i j => σ (x i) (y j))

theorem main :
    -- the general claim is false, even for nondegenerate `σ`
    (¬ ∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
        (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F),
        (∀ u v, σ u v = σ v u) → σ.Nondegenerate → HasConstant f σ) ∧
    -- for nondegenerate `σ` it holds for all `f` exactly when `dim V ≤ 3`
    (∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
        (σ : V →ₗ[F] V →ₗ[F] F), (∀ u v, σ u v = σ v u) → σ.Nondegenerate →
        ((∀ f : V [⋀^Fin 3]→ₗ[F] F, HasConstant f σ) ↔ Module.finrank F V ≤ 3)) ∧
    -- the exact condition on a pair `(f, σ)`
    (∀ (F : Type) [Field F] (V : Type) [AddCommGroup V] [Module F V]
        (f : V [⋀^Fin 3]→ₗ[F] F) (σ : V →ₗ[F] V →ₗ[F] F), (∀ u v, σ u v = σ v u) →
        (HasConstant f σ ↔
          f = 0 ∨ (Module.finrank F (LinearMap.range σ) = 3 ∧
            ∀ x : Fin 3 → V, (∃ i, σ (x i) = 0) → f x = 0))) ∧
    -- the case used in the book, with `c = -1/2`
    (∀ x y : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i, (x i).trace = 0) → (∀ i, (y i).trace = 0) →
        (x 0 * x 1 * x 2).trace * (y 0 * y 1 * y 2).trace =
          -(1 / 2) * Matrix.det (Matrix.of fun i j => (x i * y j).trace)) := by
  sorry

end OMA.S_mo_128670_c2
