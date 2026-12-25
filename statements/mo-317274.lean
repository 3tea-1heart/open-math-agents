import Mathlib

/-!
# A refinement of Faltings' lemma

Source: https://mathoverflow.net/questions/317274
Credit: @SirMacke

Faltings: for a number field `K`, a finite set `S` of primes of `K` and `g ≥ 2`, there are
at most `T(K, S, g)` `K`-isogeny classes of `g`-dimensional abelian varieties over `K` with good
reduction outside `S`.

Question: let `S` be a finite set of rational primes. For all integers `d, g ≥ 2`, is there a
number `T(S, d, g)` such that for every number field `K` with `[K : ℚ] ≤ d`, the number of
`K`-isogeny classes of `g`-dimensional abelian varieties `A / K` with good reduction outside the
set `S_K` of primes of `K` above `S` is at most `T(S, d, g)`?

(The source adds that one may even restrict to abelian varieties with potentially everywhere
good reduction; that is a weaker variant, implied by the statement below, and not stated here.)

Conventions.
* An abelian scheme over `Spec R` is a group object `G` in schemes over `Spec R` whose
  structure morphism is smooth, proper and geometrically connected (all geometric fibres
  connected). Over `Spec K`, `K` a field, this is exactly an abelian variety over `K`
  (a smooth connected group variety is geometrically integral).
* The dimension of an abelian variety `A` is the Krull dimension of its underlying space.
* The ring of `S_K`-integers of `K` is `𝓞 K [1/N]`, `N = ∏_{p ∈ S} p`, i.e. any `R` with
  `IsLocalization.Away N R` together with the compatible map `R → K` (unique up to unique
  isomorphism). `A` has good reduction outside `S_K` iff it extends to an abelian scheme over
  `Spec` of this ring: there is an abelian scheme over `Spec R` whose generic fibre is isomorphic
  to `A` as a group scheme over `K`.
* An isogeny `A → B` is a homomorphism of group schemes over `K` that is surjective and finite
  (equivalently, surjective with finite kernel).
* "At most `T` isogeny classes" is stated as: among any `T + 1` such abelian varieties, two are
  isogenous over `K`.
-/

namespace OMA.S_mo_317274

open CategoryTheory Limits AlgebraicGeometry NumberField

/-- `G` is an abelian scheme over `Spec R`: a smooth, proper group scheme over `Spec R`
with geometrically connected fibres. -/
def IsAbelianScheme {R : Type} [CommRing R] (G : Over (Spec (.of R))) [GrpObj G] : Prop :=
  Smooth G.hom ∧ IsProper G.hom ∧ GeometricallyConnected G.hom

/-- The abelian variety `A` over the number field `K` has good reduction outside the primes of
`K` above the finite set `S` of rational primes: it is the generic fibre of an abelian scheme
over the ring of `S_K`-integers `𝓞 K [1 / ∏_{p ∈ S} p]`. -/
def GoodReductionOutside (S : Finset ℕ) {K : Type} [Field K] [NumberField K]
    (A : Over (Spec (.of K))) [GrpObj A] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra (𝓞 K) R) (_ : Algebra R K)
    (_ : IsScalarTower (𝓞 K) R K) (_ : IsLocalization.Away ((∏ p ∈ S, p : ℕ) : 𝓞 K) R)
    (X : Scheme) (f : X ⟶ Spec (.of R)) (_ : GrpObj (Over.mk f)),
    IsAbelianScheme (Over.mk f) ∧
    letI := Over.grpObjMkPullbackSnd (f := f)
      (g := Spec.map (CommRingCat.ofHom (algebraMap R K)))
    ∃ e : Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ≅ A,
      IsMonHom e.hom

/-- `A` and `B` are isogenous over `K`: there is a homomorphism of group schemes over `K`
from `A` to `B` that is surjective and finite. -/
def Isogenous {K : Type} [Field K] (A B : Over (Spec (.of K))) [GrpObj A] [GrpObj B] : Prop :=
  ∃ φ : A ⟶ B, IsMonHom φ ∧ Surjective φ.left ∧ IsFinite φ.left

theorem main :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ d g : ℕ, 2 ≤ d → 2 ≤ g →
      ∃ T : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
        ∀ (A : Fin (T + 1) → Over (Spec (.of K))) [∀ i, GrpObj (A i)],
          (∀ i, IsAbelianScheme (A i) ∧ topologicalKrullDim (A i).left = g ∧
            GoodReductionOutside S (A i)) →
          ∃ i j, i ≠ j ∧ Isogenous (A i) (A j) := by
  sorry

end OMA.S_mo_317274
