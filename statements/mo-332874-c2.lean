-- corrects: mo-332874
import Mathlib

/-!
# Quantum scattering experiments: C-modules, N-modules and their monads

Source: https://mathoverflow.net/questions/332874
Credit: @yhay81

The source conjectures that ℂ-modules and ℕ-modules are monadic over Set and that the composite
`M_P = M_C · M_N` of the two monads on Set is again a monad. Its edit rephrases the last point: can
we define a distributive law that makes the composition into a monad, and what is this law?
The former edition stated only that ℂ-modules are monadic over Set.

The statement below has four parts.
1. The underlying-set functor of ℂ-modules is monadic: it has a left adjoint, and the comparison
   functor to the algebras of the resulting monad is an equivalence.
2. The underlying-set functor of ℕ-modules is monadic in the same sense. As the asker says in a comment, an ℕ-module
   is a semimodule over the natural numbers.
3. There is a distributive law `M_N M_C ⟶ M_C M_N`, given by multiplying out: a finite collection
   of complex combinations goes to the product of these combinations, expanded as a complex
   combination of finite collections. It makes `M_C M_N` into a monad.
4. This law is not the only one: there are infinitely many distributive laws `M_N M_C ⟶ M_C M_N`.
   The source raises this possibility with the words `If there is a large freedom`.

Conventions. Set is `Type`. `M_C X` is `X →₀ ℂ` (complex combinations of elements of `X`) and
`M_N X` is `X →₀ ℕ` (finite collections with multiplicity); both monads come from the free-forgetful
adjunctions. `M_C M_N` applies `M_N` first, which fits the reading in the source, complex
combinations of collections. Distributive laws are those of Beck: natural transformations
compatible with both units and both multiplications.

Not treated: which law, if any, captures an aspect of the physics, and the classification of all
laws.
-/

namespace OMA.S_mo_332874_c2

open CategoryTheory

/-- The underlying-set functor of the category of `R`-modules, for a semiring `R`. -/
abbrev underlying (R : Type) [Semiring R] : SemimoduleCat.{0} R ⥤ Type :=
  forget (SemimoduleCat.{0} R)

/-- The free module functor: `X` goes to the finitely supported functions `X →₀ R`. -/
noncomputable def free (R : Type) [Semiring R] : Type ⥤ SemimoduleCat.{0} R where
  obj X := SemimoduleCat.of R (X →₀ R)
  map f := SemimoduleCat.ofHom (Finsupp.lmapDomain R R f)
  map_id X := by
    ext : 1
    exact Finsupp.lmapDomain_id R R
  map_comp f g := by
    ext : 1
    exact Finsupp.lmapDomain_comp R R f g

/-- The free-forgetful adjunction. A map `ψ : X → M` corresponds to the linear map that sends
`v : X →₀ R` to the sum of the `v x • ψ x`. -/
noncomputable def adj (R : Type) [Semiring R] : free R ⊣ underlying R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X M =>
        { toFun := fun φ => ↾fun x => φ.hom (Finsupp.single x (1 : R))
          invFun := fun ψ => SemimoduleCat.ofHom (Finsupp.linearCombination R (ψ : X → M))
          left_inv := fun φ => by
            ext : 1
            refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
            exact (Finsupp.linearCombination_single R 1 x).trans (one_smul R _)
          right_inv := fun ψ => by
            ext x
            exact (Finsupp.linearCombination_single R 1 x).trans (one_smul R _) }
      homEquiv_naturality_left_symm := fun f g => by
        ext : 1
        refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
        refine (Finsupp.linearCombination_single R 1 x).trans ?_
        refine Eq.trans ?_ (congrArg (Finsupp.linearCombination R g)
          (Finsupp.mapDomain_single (f := f) (a := x) (b := (1 : R))).symm)
        exact (Finsupp.linearCombination_single R 1 (f x)).symm
      homEquiv_naturality_right := fun f g => by
        ext x
        rfl }

/-- The monad `M_C` on Set that factors through ℂ-modules. -/
noncomputable def MC : Monad Type := (ModuleCat.adj.{0} ℂ).toMonad

/-- The monad `M_N` on Set that factors through ℕ-modules. -/
noncomputable def MN : Monad Type := (adj ℕ).toMonad

/-- A distributive law (Beck) of the monad `T` over the monad `S`: a natural transformation
`T (S X) ⟶ S (T X)` compatible with the units and the multiplications of `T` and `S`. -/
structure DistributiveLaw {C : Type*} [Category C] (T S : Monad C) where
  law : S.toFunctor ⋙ T.toFunctor ⟶ T.toFunctor ⋙ S.toFunctor
  unit_left : ∀ X, T.η.app (S.obj X) ≫ law.app X = S.map (T.η.app X)
  unit_right : ∀ X, T.map (S.η.app X) ≫ law.app X = S.η.app (T.obj X)
  mul_left : ∀ X, T.μ.app (S.obj X) ≫ law.app X =
    T.map (law.app X) ≫ law.app (T.obj X) ≫ S.map (T.μ.app X)
  mul_right : ∀ X, T.map (S.μ.app X) ≫ law.app X =
    law.app (S.obj X) ≫ S.map (law.app X) ≫ S.μ.app (T.obj X)

/-- The composite functor `X ↦ S (T X)` is a monad whose unit is the composite of the two units
and whose multiplication is `S T S T ⟶ S S T T ⟶ S T`, the law followed by the two
multiplications. -/
def DistributiveLaw.MakesCompositeMonad {C : Type*} [Category C] {T S : Monad C}
    (l : DistributiveLaw T S) : Prop :=
  ∃ (P : Monad C) (e : P.toFunctor ≅ T.toFunctor ⋙ S.toFunctor),
    (∀ X, P.η.app X ≫ e.hom.app X = T.η.app X ≫ S.η.app (T.obj X)) ∧
    ∀ X, P.μ.app X ≫ e.hom.app X =
      P.map (e.hom.app X) ≫ e.hom.app (S.obj (T.obj X)) ≫
        S.map (l.law.app (T.obj X)) ≫ S.μ.app (T.obj (T.obj X)) ≫ S.map (T.μ.app X)

/-- The product of a finite collection `f` of complex combinations `u`, in which an element `x` of
`X` is a variable. A monomial in these variables is a finite collection of elements of `X`. -/
noncomputable def multiplyOut {X : Type} (f : (X →₀ ℂ) →₀ ℕ) : MvPolynomial X ℂ :=
  f.prod fun u n => (u.sum fun x a => MvPolynomial.C a * MvPolynomial.X x) ^ n

theorem main :
    Nonempty (MonadicRightAdjoint (forget (ModuleCat.{0} ℂ))) ∧
    Nonempty (MonadicRightAdjoint (underlying ℕ)) ∧
    (∃ l : DistributiveLaw MN MC,
      (∀ (X : Type) (f : (X →₀ ℂ) →₀ ℕ) (m : X →₀ ℕ),
        (show (X →₀ ℕ) →₀ ℂ from l.law.app X f) m = (multiplyOut f).coeff m) ∧
      l.MakesCompositeMonad) ∧
    Infinite (DistributiveLaw MN MC) := by
  sorry

end OMA.S_mo_332874_c2
