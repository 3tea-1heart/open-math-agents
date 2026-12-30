-- corrects: mo-343060
import Mathlib

/-!
# The zero section of V(E) is the support of the cokernel of f^* E → O_C

Source: https://mathoverflow.net/questions/343060
Credit: @yhay81

Let `S` be a scheme, `E` a quasi-coherent `O_S`-module, `C = V(E) = Spec (Sym E)` with structure
morphism `f : C ⟶ S`, `i : S ⟶ C` the zero section and `u : f^* E ⟶ O_C` the homomorphism that
corresponds to `id_C`. The source asks why the complement of `i(S)` is exactly the locus where `u`
is surjective, or equivalently why `i(S) = Supp (Coker u)`. The theorem states both equalities, for
every `S` and every `E`. Surjectivity at `c` means surjectivity of the map of stalks at `c`, as in
the source, and the support is the set of points with nonzero stalk.

The former edition stated facts about the augmentation `Sym_R M → R` over a ring and about duals of
modules; the homomorphism `u`, its cokernel and the complement of the zero section did not occur.

Conventions. `IsBundle E f u` describes `(C, f, u)` as the relative spectrum of `Sym E`: `f` is
affine and, over each affine open `U` of `S`, the map adjoint to `u` makes `Γ(C, f⁻¹ U)` the
symmetric algebra of the `Γ(S, U)`-module `Γ(E, U)`. `IsZeroSection f u i` says that `i` is a
section of `f` whose maps on sections kill the elements of degree one, as the augmentation does.
The theorem also states that such a `(C, f, u)` exists for every quasi-coherent `E`, and that each
one has exactly one zero section, so the two equalities are not empty statements.
-/

namespace OMA.S_mo_343060_c2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-- The structure sheaf of `X`, as a module over itself. -/
noncomputable abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- For `u : f^* E ⟶ O_C` and `U` open in `S`: the `Γ(S, U)`-linear map `Γ(E, U) → Γ(C, f⁻¹ U)`
given by the homomorphism `E ⟶ f_* O_C` adjoint to `u`. -/
noncomputable def adjointMap {S C : Scheme.{u}} {E : S.Modules} (f : C ⟶ S)
    (u : (Scheme.Modules.pullback f).obj E ⟶ structureModule C) (U : S.Opens) :
    letI := (f.app U).hom.toAlgebra
    Γ(E, U) →ₗ[Γ(S, U)] Γ(C, f ⁻¹ᵁ U) :=
  letI := (f.app U).hom.toAlgebra
  { toFun := fun e =>
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ u).app U).hom e
    map_add' := fun a b => map_add _ a b
    map_smul' := fun r a => Scheme.Modules.Hom.app_smul _ r a }

/-- `(C, f, u)` is the quasi-coherent bundle `V(E) = Spec (Sym E)` with its structure morphism
`f : C ⟶ S` and its tautological homomorphism `u : f^* E ⟶ O_C`: the morphism `f` is affine and,
for every affine open `U` of `S`, the map `Γ(E, U) → Γ(C, f⁻¹ U)` adjoint to `u` makes
`Γ(C, f⁻¹ U)` the symmetric algebra of the `Γ(S, U)`-module `Γ(E, U)`. -/
structure IsBundle {S C : Scheme.{u}} (E : S.Modules) (f : C ⟶ S)
    (u : (Scheme.Modules.pullback f).obj E ⟶ structureModule C) : Prop where
  isAffineHom : IsAffineHom f
  isSymmetricAlgebra : ∀ U : S.Opens, IsAffineOpen U →
    letI := (f.app U).hom.toAlgebra
    IsSymmetricAlgebra (adjointMap f u U)

/-- `i` is the zero section of `(C, f, u)`: it is a section of `f`, and the homomorphisms
`Γ(C, f⁻¹ U) → Γ(S, U)` it induces kill the image of `Γ(E, U)`, the elements of degree one. -/
structure IsZeroSection {S C : Scheme.{u}} {E : S.Modules} (f : C ⟶ S)
    (u : (Scheme.Modules.pullback f).obj E ⟶ structureModule C) (i : S ⟶ C) : Prop where
  comp_eq_id : i ≫ f = 𝟙 S
  kills : ∀ (U : S.Opens) (e : Γ(E, U)), (i.app (f ⁻¹ᵁ U)).hom (adjointMap f u U e) = 0

/-- The homomorphism `M_c → N_c` of stalks at `c` is surjective. -/
def SurjectiveAt {C : Scheme.{u}} {M N : C.Modules} (t : M ⟶ N) (c : C) : Prop :=
  Function.Surjective ((TopCat.Presheaf.stalkFunctor Ab c).map t.mapPresheaf)

/-- The support of a module: the points with nonzero stalk. -/
def support {C : Scheme.{u}} (M : C.Modules) : Set C :=
  {c | Nontrivial (M.presheaf.stalk c)}

theorem main : ∀ (S : Scheme.{u}) (E : S.Modules), E.IsQuasicoherent →
    (∃ (C : Scheme.{u}) (f : C ⟶ S)
      (u : (Scheme.Modules.pullback f).obj E ⟶ structureModule C), IsBundle E f u) ∧
    ∀ (C : Scheme.{u}) (f : C ⟶ S)
      (u : (Scheme.Modules.pullback f).obj E ⟶ structureModule C), IsBundle E f u →
      (∃! i : S ⟶ C, IsZeroSection f u i) ∧
      ∀ i : S ⟶ C, IsZeroSection f u i →
        (Set.range i)ᶜ = {c | SurjectiveAt u c} ∧
        Set.range i = support (cokernel u) := by
  sorry

end OMA.S_mo_343060_c2
