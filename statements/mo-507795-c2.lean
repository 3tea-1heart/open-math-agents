-- corrects: mo-507795
import Mathlib

/-!
# Generalized antipode of bialgebras with respect to a given homomorphism

Source: https://mathoverflow.net/questions/507795
Credit: @yhay81

For a homomorphism `φ : A → B` of bialgebras over a field `k`, a `φ`-antipode is a linear map
`S : A → B` with `∑ φ(a₁) S(a₂) = ε(a) 1 = ∑ S(a₁) φ(a₂)` for all `a`, and a `φ`-skew antipode is a
linear map `T : A → B` with `∑ φ(a₂) T(a₁) = ε(a) 1 = ∑ T(a₂) φ(a₁)` for all `a`.

The source asks: if `A` and `B` are finite-dimensional and the `φ`-antipode exists, must the
`φ`-skew antipode also exist, or is there a finite-dimensional counterexample? The statement below is
the positive answer, for every field `k` (the source says: let `k` be a field, say `k = ℂ`), so there
is no counterexample.

Idea of the proof: `A / ker φ` is a finite-dimensional bialgebra which inherits an antipode, and the
antipode of a finite-dimensional Hopf algebra is bijective, a fact that the source itself recalls.

The former edition stated that the monoid bialgebra of `ℕ` over `ℂ`, which is infinite-dimensional,
has no antipode. It did not mention the skew antipode, which is what the source asks about.
-/

namespace OMA.S_mo_507795_c2

open TensorProduct Coalgebra

variable {k A B : Type*} [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]

/-- `S` is a `φ`-antipode: `∑ φ(a₁) S(a₂) = ε(a) 1 = ∑ S(a₁) φ(a₂)`. -/
def IsAntipodeFor (φ : A →ₐc[k] B) (S : A →ₗ[k] B) : Prop :=
  ∀ a : A,
    LinearMap.mul' k B (TensorProduct.map (φ : A →ₗ[k] B) S (comul (R := k) a)) =
      algebraMap k B (counit (R := k) a) ∧
    LinearMap.mul' k B (TensorProduct.map S (φ : A →ₗ[k] B) (comul (R := k) a)) =
      algebraMap k B (counit (R := k) a)

/-- `T` is a `φ`-skew antipode: `∑ φ(a₂) T(a₁) = ε(a) 1 = ∑ T(a₂) φ(a₁)`. Here
`TensorProduct.comm` exchanges the two tensor factors of the comultiplication. -/
def IsSkewAntipodeFor (φ : A →ₐc[k] B) (T : A →ₗ[k] B) : Prop :=
  ∀ a : A,
    LinearMap.mul' k B (TensorProduct.map (φ : A →ₗ[k] B) T
      (TensorProduct.comm k A A (comul (R := k) a))) = algebraMap k B (counit (R := k) a) ∧
    LinearMap.mul' k B (TensorProduct.map T (φ : A →ₗ[k] B)
      (TensorProduct.comm k A A (comul (R := k) a))) = algebraMap k B (counit (R := k) a)

theorem main : ∀ (k A B : Type*) [Field k] [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B] (φ : A →ₐc[k] B),
    (∃ S : A →ₗ[k] B, IsAntipodeFor φ S) → ∃ T : A →ₗ[k] B, IsSkewAntipodeFor φ T := by
  sorry

end OMA.S_mo_507795_c2
