-- corrects: mo-416854
import Mathlib

/-!
# A certain Lie algebra associated to a bialgebra

Source: https://mathoverflow.net/questions/416854
Credit: @yhay81

Let `A` be a bialgebra over a field `k` and let `γ` in `A^*` be idempotent for convolution. The source
considers the `k`-linear `δ : A → A` with `δ(ab) = δ(a) b + γ(a₁) a₂ δ(b)` that satisfy the condition
`(P_γ)`, which reads `γ(a₁) δ(a₂) = γ(δ(a₁)) δ(a₂)`, with the commutator as bracket, and asks: is this
trivial? Its Edit reports that in the examples computed (group algebras of some cyclic groups,
Sweedler's Hopf algebra) the space of these `δ` was always zero.

The theorem gives the answer in two parts.
1. No, not for bialgebras in general. Over every field there are a bialgebra and an idempotent `γ`,
   neither `0` nor the counit, such that the set of all these `δ` is a linear space closed under the
   commutator, and this Lie algebra is not abelian; in particular it is not zero.
2. For a Hopf algebra with bijective antipode and an idempotent `γ` other than `0` and the counit,
   every derivation up to `γ` is zero, even without `(P_γ)`.

The former edition asked only for some idempotent `γ` and some nonzero `δ`. It allowed `γ = 0`, for
which `(P_γ)` is empty and `δ = id` is a solution. Here `γ = 0` is excluded, and so is the counit, for
which the first condition is the ordinary Leibniz rule.

As printed, the right side of `(P_γ)` is quadratic in `δ`. Part 1 therefore also covers the linear
variant `γ(a₁) δ(a₂) = γ(δ(a)₁) δ(a)₂`; in the example both conditions give the same `δ`.

Not treated: the request for a reference, the source's Lemma for general `A` and `γ`, its PS on
central `γ`, and Hopf algebras with `γ` the counit or with an antipode that is not bijective.

Proof idea. Part 1 uses the monoid algebra of `{1, a, b}` with `x y = x` for `x` in `{a, b}`, where `γ`
is the coefficient of `1`. In part 2, associativity and the inverse of the antipode force `γ` to be
multiplicative if `δ` is not zero, and a multiplicative nonzero idempotent `γ` is the counit; Jo Mo's
comment under the question already expects this last fact.
-/

namespace OMA.S_mo_416854_c2

open TensorProduct

universe u v

/-- The map `a ↦ f(a₁) T(a₂)`. -/
noncomputable def contract {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (f : A →ₗ[k] k) (T : A →ₗ[k] A) : A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map f T ∘ₗ Coalgebra.comul

/-- `γ * γ = γ` for the convolution product `(f * g)(a) = f(a₁) g(a₂)` of `A^*`. -/
def IsConvIdempotent {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (γ : A →ₗ[k] k) : Prop :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map γ γ ∘ₗ Coalgebra.comul = γ

/-- A derivation up to `γ`: `δ(ab) = δ(a) b + γ(a₁) a₂ δ(b)`. -/
def IsDerivationUpTo {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (γ : A →ₗ[k] k) (δ : Module.End k A) : Prop :=
  ∀ a b : A, δ (a * b) = δ a * b + contract γ LinearMap.id a * δ b

/-- Condition `(P_γ)` as printed: `γ(a₁) δ(a₂) = γ(δ(a₁)) δ(a₂)`. -/
def CondP {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (γ : A →ₗ[k] k) (δ : Module.End k A) : Prop :=
  ∀ a : A, contract γ δ a = contract (γ ∘ₗ δ) δ a

/-- The linear variant of `(P_γ)`: `γ(a₁) δ(a₂) = γ(δ(a)₁) δ(a)₂`. -/
def CondPLinear {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
    (γ : A →ₗ[k] k) (δ : Module.End k A) : Prop :=
  ∀ a : A, contract γ δ a = contract γ LinearMap.id (δ a)

theorem main :
    (∀ (k : Type u) [Field k], ∃ (A : Type u) (_ : Ring A) (_ : Bialgebra k A)
      (γ : A →ₗ[k] k) (L : Submodule k (Module.End k A)),
        IsConvIdempotent γ ∧ γ ≠ 0 ∧ γ ≠ Coalgebra.counit ∧
        (∀ δ : Module.End k A, δ ∈ L ↔ IsDerivationUpTo γ δ ∧ CondP γ δ) ∧
        (∀ δ : Module.End k A, δ ∈ L ↔ IsDerivationUpTo γ δ ∧ CondPLinear γ δ) ∧
        (∀ δ ∈ L, ∀ δ' ∈ L, δ * δ' - δ' * δ ∈ L) ∧
        (∃ δ ∈ L, ∃ δ' ∈ L, δ * δ' - δ' * δ ≠ 0)) ∧
    (∀ (k : Type u) (A : Type v) [Field k] [Ring A] [HopfAlgebra k A],
      Function.Bijective (HopfAlgebra.antipode k (A := A)) →
      ∀ γ : A →ₗ[k] k, IsConvIdempotent γ → γ ≠ 0 → γ ≠ Coalgebra.counit →
      ∀ δ : Module.End k A, IsDerivationUpTo γ δ → δ = 0) := by
  sorry

end OMA.S_mo_416854_c2
