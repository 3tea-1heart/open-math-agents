-- corrects: mo-405292
import Mathlib

/-!
# Automorphism groups of affine varieties with a nontrivial action of the additive group

Source: https://mathoverflow.net/questions/405292
Credit: @yhay81

The question asks for a simple proof of the following claim, which the asker found in the paper "The
automorphism group of a rigid affine variety" by I. Arzhantsev and S. Gaifullin: if an affine variety `X` with
`dim X ≥ 2` admits a nontrivial action of the additive group `G_a = (K, +)`, then the group
`Aut(X)` is infinite dimensional.

The former edition only stated that the affine plane over `𝔽_p` has infinitely many automorphisms,
which answers a remark in the comments and not the question. This edition states the claim itself.

Conventions.

* The ground field `K` is algebraically closed and varieties are irreducible. A comment under the
  question points out that the paper works over an algebraically closed field of characteristic
  zero; the assumption on the characteristic is not needed, so it is dropped here.
* `X` is given by its coordinate ring `A = K[X]`, a finitely generated `K`-algebra that is an
  integral domain, and `dim X` is the Krull dimension of `A`. Automorphisms of `X` are the
  `K`-algebra automorphisms of `A`. (The passage from `X` to `A` reverses the order of composition,
  which makes no difference for actions of commutative groups.)
* An action of the vector group `K^n` on `X` is algebraic when `K^n × X → X` is a morphism, that
  is, when for each regular function `a` the function `t · a` is a polynomial in the coordinates of
  `t` with coefficients in `A`; see `IsAlgebraicAction`. The group `G_a` is the case `n = 1`.
  Since `K` is algebraically closed, morphisms are determined by their values at `K`-points.
* A comment asks what "infinite dimensional" means, as `Aut(X)` need not be an algebraic group.
  Here it means that `Aut(X)` contains algebraic families of automorphisms, without repetitions, of
  every dimension. The conclusion below is a strong form of this: for every `n` there is a faithful
  algebraic action of the `n`-dimensional vector group `K^n` on `X`, that is, one in which only
  `t = 0` acts as the identity.

The idea of the proof, which is to replace the time `t` of the given action by an invariant function
`f` and to use `x ↦ u(f(x), x)`, is in a comment by YCor. That comment leaves open whether there are
enough invariant functions; the accompanying proof settles this by a dimension count of our own.
-/

namespace OMA.S_mo_405292_c2

/-- An action `ρ` of the vector group `K^n` on the affine variety with coordinate ring `A` is
algebraic when, for each `a` in `A`, the element `ρ(t) a` is given by one polynomial in the
coordinates `t_1, ..., t_n` of `t` with coefficients in `A`. -/
def IsAlgebraicAction {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (ρ : Multiplicative (Fin n → K) →* (A ≃ₐ[K] A)) : Prop :=
  ∀ a : A, ∃ p : MvPolynomial (Fin n) A, ∀ t : Fin n → K,
    ρ (Multiplicative.ofAdd t) a = MvPolynomial.eval (fun i => algebraMap K A (t i)) p

/-- Let `X` be an affine variety of dimension at least `2` over an algebraically closed field `K`,
with coordinate ring `A`. If `X` has a nontrivial algebraic action of `G_a = K^1`, then `Aut(X)` is
infinite dimensional: for every `n` there is a faithful algebraic action of `K^n` on `X`. -/
theorem main :
    ∀ (K A : Type) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
      [Algebra.FiniteType K A],
      2 ≤ ringKrullDim A →
      (∃ ρ : Multiplicative (Fin 1 → K) →* (A ≃ₐ[K] A), IsAlgebraicAction ρ ∧ ρ ≠ 1) →
      ∀ n : ℕ, ∃ ρ : Multiplicative (Fin n → K) →* (A ≃ₐ[K] A),
        IsAlgebraicAction ρ ∧ Function.Injective ρ := by
  sorry

end OMA.S_mo_405292_c2
