-- corrects: mo-501516
import Mathlib

/-!
# The category of Banach spaces is quasi-abelian, but not abelian

Source: https://mathoverflow.net/questions/501516
Credit: @yhay81

The question asks why `Ban`, the category of Banach spaces and continuous linear maps, is
quasi-abelian, as a consequence of the open mapping theorem; the asker wants an example of a
quasi-abelian category that is not abelian. The former edition states only the open mapping theorem.

This edition states, for Banach spaces over `ℝ` or `ℂ`:
* a map is a kernel iff it is injective with closed range, and a cokernel iff it is surjective
  (the description of strict monomorphisms and strict epimorphisms given in a comment by
  Yemon Choi, for which the asker then requests a reference);
* `Ban` is quasi-abelian;
* `Ban` carries no abelian structure.

`IsQuasiAbelian` is the definition of the two pages linked in the question (Wikipedia, and
arXiv:0811.1480, Definition 4.1): an additive category with all kernels and cokernels, in which
kernels are stable under pushout and cokernels under pullback along arbitrary morphisms.
A kernel (cokernel) is a morphism that is a kernel (cokernel) of some morphism; this is Mathlib's
`NormalMono` (`NormalEpi`). The underlying sets of the Banach spaces live in `Type`.

The accompanying proof uses the open mapping theorem to show that surjections are cokernels and that
injections with closed range are kernels. Stability of cokernels under pullback then follows from
the description of cokernels as surjections, as a comment by Arnaud D. indicates.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_501516_c2

/-- A Banach space over `𝕜`. -/
structure Ban (𝕜 : Type) [RCLike 𝕜] : Type 1 where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [space : NormedSpace 𝕜 carrier]
  [complete : CompleteSpace carrier]

instance (𝕜 : Type) [RCLike 𝕜] : CoeSort (Ban 𝕜) Type := ⟨Ban.carrier⟩

instance (𝕜 : Type) [RCLike 𝕜] (X : Ban 𝕜) : NormedAddCommGroup X := X.normed
instance (𝕜 : Type) [RCLike 𝕜] (X : Ban 𝕜) : NormedSpace 𝕜 X := X.space
instance (𝕜 : Type) [RCLike 𝕜] (X : Ban 𝕜) : CompleteSpace X := X.complete

/-- Morphisms of `Ban 𝕜` are the continuous linear maps. -/
instance (𝕜 : Type) [RCLike 𝕜] : Category (Ban 𝕜) where
  Hom X Y := X →L[𝕜] Y
  id X := ContinuousLinearMap.id 𝕜 X
  comp f g := ContinuousLinearMap.comp g f

/-- Morphisms are added pointwise. -/
instance (𝕜 : Type) [RCLike 𝕜] : Preadditive (Ban 𝕜) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X →L[𝕜] Y))
  add_comp _ _ _ f f' g := ContinuousLinearMap.comp_add g f f'
  comp_add _ _ _ f g g' := ContinuousLinearMap.add_comp g g' f

/-- Quasi-abelian categories. -/
structure IsQuasiAbelian (C : Type 1) [Category.{0} C] [Preadditive C] : Prop where
  finiteBiproducts : HasFiniteBiproducts C
  kernels : HasKernels C
  cokernels : HasCokernels C
  /-- The pushout `f'` of a kernel `f` along any morphism `h` is a kernel. -/
  pushout_kernel : ∀ {X Y Z Q : C} (f : X ⟶ Y) (h : X ⟶ Z) (h' : Y ⟶ Q) (f' : Z ⟶ Q),
    IsPushout f h h' f' → Nonempty (NormalMono f) → Nonempty (NormalMono f')
  /-- The pullback `g'` of a cokernel `g` along any morphism `h` is a cokernel. -/
  pullback_cokernel : ∀ {P X Y Z : C} (h' : P ⟶ X) (g' : P ⟶ Z) (g : X ⟶ Y) (h : Z ⟶ Y),
    IsPullback h' g' g h → Nonempty (NormalEpi g) → Nonempty (NormalEpi g')

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜],
    (∀ (X Y : Ban 𝕜) (f : X →L[𝕜] Y),
      Nonempty (NormalMono (C := Ban 𝕜) (X := X) (Y := Y) f) ↔
        Function.Injective f ∧ IsClosed (Set.range f)) ∧
    (∀ (X Y : Ban 𝕜) (f : X →L[𝕜] Y),
      Nonempty (NormalEpi (C := Ban 𝕜) (X := X) (Y := Y) f) ↔ Function.Surjective f) ∧
    IsQuasiAbelian (Ban 𝕜) ∧
    IsEmpty (Abelian (Ban 𝕜)) := by
  sorry

end OMA.S_mo_501516_c2
