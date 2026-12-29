import OMAStatements.S_mo_370312
import Mathlib

/-!
# A cotangent criterion for the non-uniruled fiber problem

Credit: @PythonProgrammer77.
The two geometric inputs concern the kernels of pullback on cotangent
spaces at closed points over a single point of the base. The proof below
handles the passage from these kernels to smoothness and flatness.
-/

namespace OMA.R_mo_370312_R2
open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential
open OMA.S_mo_370312 (IsProjectiveOver IsUniruled)
open scoped TensorProduct

/-- The tangent images at the closed points of a smooth fiber jointly span the
base tangent space. No non-uniruled hypothesis is used in this input. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y),
    f ≫ pY = pX → ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    ∀ x : X, IsClosed {x} →
    let R := (Spec (CommRingCat.of k)).presheaf.stalk (pY (f x))
    let S := Y.presheaf.stalk (f x)
    let i := (pY.stalkMap (f x)).hom
    letI := i.toAlgebra
    ∀ w : Ω[S⁄R],
    let T := X.presheaf.stalk x
    let j := (f.stalkMap x).hom
    letI := j.toAlgebra
    letI := (j.comp i).toAlgebra
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    (∀ z : X, IsClosed {z} → ∀ e : f x = f z,
      let U := X.presheaf.stalk z
      let l := (eqToHom (congrArg Y.presheaf.stalk e) ≫ f.stalkMap z).hom
      letI := l.toAlgebra
      letI := (l.comp i).toAlgebra
      letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
      (1 : ResidueField U) ⊗ₜ[U] (KaehlerDifferential.map R R S U w) = 0) →
    (1 : ResidueField T) ⊗ₜ[T] ((1 : T) ⊗ₜ[S] w) = 0

/-- Rigidity of the tangent images on a fiber: a base covector annihilating
one image annihilates all of them under the non-uniruled hypotheses. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (X Y : Scheme.{0})
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y),
    f ≫ pY = pX → ConnectedSpace X → ConnectedSpace Y →
    Smooth pX → Smooth pY →
    IsProjectiveOver (CommRingCat.of k) pX →
    IsProjectiveOver (CommRingCat.of k) pY →
    AlgebraicGeometry.Surjective f →
    (∀ y : Y, ConnectedSpace (f.fiber y)) →
    (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
    (∀ y : Y, ¬ IsUniruled (f.fiberToSpecResidueField y)) →
    ∀ x : X, IsClosed {x} →
    let R := (Spec (CommRingCat.of k)).presheaf.stalk (pY (f x))
    let S := Y.presheaf.stalk (f x)
    let i := (pY.stalkMap (f x)).hom
    letI := i.toAlgebra
    ∀ w : Ω[S⁄R],
    let T := X.presheaf.stalk x
    let j := (f.stalkMap x).hom
    letI := j.toAlgebra
    letI := (j.comp i).toAlgebra
    letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
    (1 : ResidueField T) ⊗ₜ[T] (KaehlerDifferential.map R R S T w) = 0 →
    ∀ z : X, IsClosed {z} → ∀ e : f x = f z,
      let U := X.presheaf.stalk z
      let l := (eqToHom (congrArg Y.presheaf.stalk e) ≫ f.stalkMap z).hom
      letI := l.toAlgebra
      letI := (l.comp i).toAlgebra
      letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
      (1 : ResidueField U) ⊗ₜ[U] (KaehlerDifferential.map R R S U w) = 0

section
open Algebra
variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

lemma relative_h1 [FormallySmooth R T] (hi : Function.Injective (mapBaseChange R S T)) :
    Subsingleton (H1Cotangent S T) := by
  have zero (x : H1Cotangent S T) : x = 0 := by
    have he : H1Cotangent.δ R S T x = 0 := by
      apply hi
      rw [map_zero]
      exact (H1Cotangent.exact_δ_mapBaseChange R S T).apply_apply_eq_zero x
    obtain ⟨y,rfl⟩ := (H1Cotangent.exact_map_δ R S T x).mp he
    rw [Subsingleton.elim y 0, map_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

lemma smooth_of_residue_injection [IsLocalRing T] [EssFiniteType R T] [EssFiniteType R S]
    [FormallySmooth R T]
    (hi : Function.Injective ((mapBaseChange R S T).lTensor (ResidueField T))) :
    FormallySmooth S T := by
  have : Module.Free T Ω[T⁄R] := Module.free_of_flat_of_isLocalRing
  have : Module.Free T Ω[T⁄S] := Module.free_of_lTensor_residueField_injective
    (mapBaseChange R S T) (KaehlerDifferential.map R S T T)
    (map_surjective R S T) (exact_mapBaseChange_map R S T) hi
  rw [Algebra.formallySmooth_iff]
  obtain ⟨l,hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).2 hi
  exact ⟨inferInstance,relative_h1 R S T
    (Function.HasLeftInverse.injective ⟨l,LinearMap.congr_fun hl⟩)⟩
end

variable {X Y Z : Scheme.{0}}

lemma ring_test {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [IsLocalRing T]
    (i : R →+* S) (j : S →+* T)
    (hs : i.EssFiniteType) (ht : (j.comp i).EssFiniteType)
    (hx : (j.comp i).FormallySmooth) (hg :
      letI := i.toAlgebra
      letI := j.toAlgebra
      letI := (j.comp i).toAlgebra
      letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
      Function.Injective ((mapBaseChange R S T).lTensor (ResidueField T))) :
    j.FormallySmooth := by
  algebraize [i, j, j.comp i]
  exact smooth_of_residue_injection R S T hg

lemma closed_test (f : X ⟶ Y) (p : Y ⟶ Z) [Smooth (f ≫ p)]
    [LocallyOfFiniteType p] [LocallyOfFinitePresentation f] [JacobsonSpace X]
    (hg : ∀ x : X, IsClosed {x} →
      let i := (p.stalkMap (f x)).hom
      let j := (f.stalkMap x).hom
      letI := i.toAlgebra
      letI := j.toAlgebra
      letI := (j.comp i).toAlgebra
      let R := Z.presheaf.stalk (p (f x))
      let S := Y.presheaf.stalk (f x)
      let T := X.presheaf.stalk x
      letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
      Function.Injective ((mapBaseChange R S T).lTensor (ResidueField T))) :
    Smooth f := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← top_le_iff]
  intro x _
  by_contra hn
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints
    (Z := (f.smoothLocus : Set X)ᶜ) ⟨x,hn⟩ f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  apply hy
  change y ∈ f.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus]
  have ht := LocallyOfFiniteType.stalkMap (f ≫ p) y
  have hx : y ∈ (f ≫ p).smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; exact Set.mem_univ _
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp] at hx
  rw [Scheme.Hom.stalkMap_comp] at ht
  exact ring_test (p.stalkMap (f y)).hom (f.stalkMap y).hom (LocallyOfFiniteType.stalkMap p (f y)) ht hx (hg y hc)

lemma flat_of_closed (k : Type) [Field k] (f : X ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth (f ≫ p)] [LocallyOfFiniteType p]
    (hg : ∀ x : X, IsClosed {x} →
      let i := (p.stalkMap (f x)).hom
      let j := (f.stalkMap x).hom
      letI := i.toAlgebra
      letI := j.toAlgebra
      letI := (j.comp i).toAlgebra
      let R := (Spec (CommRingCat.of k)).presheaf.stalk (p (f x))
      let S := Y.presheaf.stalk (f x)
      let T := X.presheaf.stalk x
      letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
      Function.Injective ((mapBaseChange R S T).lTensor (ResidueField T))) :
    Flat f := by
  have := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := locallyOfFiniteType_of_comp f p
  have := closed_test f p hg
  infer_instance

section
variable {k : Type} [Field k] [IsAlgClosed k]
lemma residue_surjective (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType (f ≫ p)] (x : X) (hx : IsClosed {x}) :
    Function.Surjective ((residue (X.presheaf.stalk x)).comp (f.stalkMap x).hom) := by
  let g := Spec.preimage (Y.fromSpecResidueField (f x) ≫ p)
  let e := residueFieldIsoBase (f ≫ p) x hx
  have he : g ≫ f.residueFieldMap x = e.inv := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map g = _ from Spec.map_preimage _,
      ← Category.assoc,Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,Category.assoc]
    exact (SpecMap_residueFieldIsoBase_inv _ _ _).symm
  have hs : Function.Surjective (f.residueFieldMap x).hom := by
    intro y
    refine ⟨g (e.hom y),?_⟩
    change (g ≫ f.residueFieldMap x) (e.hom y) = y
    rw [he]
    exact ConcreteCategory.congr_hom e.hom_inv_id y
  intro y
  obtain ⟨a,ha⟩ := hs y
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective (R := Y.presheaf.stalk (f x)) a
  refine ⟨b,?_⟩
  change (f.stalkMap x ≫ X.residue x) b = _
  rw [← Scheme.residue_residueFieldMap]
  exact (congrArg (f.residueFieldMap x).hom hb).trans ha

end

open TensorProduct
lemma outer_rep {T M : Type} [CommRing T] [IsLocalRing T] [AddCommGroup M] [Module T M]
    (x : ResidueField T ⊗[T] M) : ∃ w : M, (1 : ResidueField T) ⊗ₜ[T] w = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,by rw [tmul_add]⟩
  | tmul r m =>
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨a • m,by rw [← smul_tmul,Algebra.smul_def,mul_one];rfl⟩

lemma tangent_rep {S T M : Type} [CommRing S] [CommRing T] [IsLocalRing T]
    [Algebra S T] [AddCommGroup M] [Module S M]
    (hs : Function.Surjective ((residue T).comp (algebraMap S T)))
    (x : ResidueField T ⊗[T] (T ⊗[S] M)) :
    ∃ w : M, (1 : ResidueField T) ⊗ₜ[T] ((1:T) ⊗ₜ[S] w) = x := by
  obtain ⟨u,rfl⟩ := outer_rep x
  induction u using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [tmul_add,tmul_add,tmul_add,ha,hb]⟩
  | tmul t m =>
    obtain ⟨s,hs⟩ := hs (residue T t)
    refine ⟨s • m,?_⟩
    have aux (r : T) : (1 : ResidueField T) ⊗ₜ[T] (r ⊗ₜ[S] m) =
        (residue T r) ⊗ₜ[T] ((1:T) ⊗ₜ[S] m) := by
      nth_rw 1 [← mul_one r]
      change (1 : ResidueField T) ⊗ₜ[T] ((r • (1:T)) ⊗ₜ[S] m) = _
      rw [← smul_tmul',← smul_tmul,Algebra.smul_def,mul_one]
      rfl
    rw [← smul_tmul,Algebra.smul_def,mul_one,aux,aux t]
    rw [RingHom.comp_apply] at hs
    rw [hs]

theorem main : H1 → H2 → type_of% @OMA.S_mo_370312.main := by
  intro h1 h2 k _ _ X Y pX pY f he hX hY sX sY projX projY surj conn sm nu
  subst pX
  apply flat_of_closed k f pY
  intro x hx
  let R := (Spec (CommRingCat.of k)).presheaf.stalk (pY (f x))
  let S := Y.presheaf.stalk (f x)
  let T := X.presheaf.stalk x
  let i := (pY.stalkMap (f x)).hom
  let j := (f.stalkMap x).hom
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp i).toAlgebra
  let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  change Function.Injective ((mapBaseChange R S T).lTensor (ResidueField T))
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  obtain ⟨w,rfl⟩ := tangent_rep (S := S) (T := T) (M := Ω[S⁄R])
    (residue_surjective f pY x hx) u
  rw [LinearMap.lTensor_tmul, mapBaseChange_tmul, one_smul] at hu
  exact h1 k X Y _ pY f rfl hX hY sX sY projX projY surj conn sm x hx w
    (h2 k X Y _ pY f rfl hX hY sX sY projX projY surj conn sm nu x hx w hu)

end OMA.R_mo_370312_R2
