import OMAStatements.S_mo_353918
import Mathlib

-- Problem: mo-353918
-- Upstream: https://mathoverflow.net/questions/353918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_353918
open CategoryTheory OMA.S_mo_353918

theorem hom_ext {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : B ⥤ C} {P Q : TwoFiberProd F G}
    {a b : P ⟶ Q} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (TwoFiberProd.Hom.mk.injEq ..).mpr ⟨h1, h2⟩

theorem pointwise {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    (pointwiseComparison f g).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, Functor.essSurj_of_surj fun ⟨⟨i,x⟩,y,e⟩ => ⟨⟨i,x,y,e⟩, rfl⟩⟩
  · rintro P Q ⟨a⟩ ⟨b⟩ h
    exact congrArg _ (hom_ext ((Sigma.incl _).map_injective (congrArg (·.fst) h)) (congrArg (·.snd) h))
  · rintro ⟨i,p⟩ ⟨j,q⟩ ⟨⟨a⟩,b,h⟩
    exact ⟨Sigma.SigmaHom.mk ⟨a,b,h⟩, rfl⟩

def cStack (G : Type) [AddGroup G] : GroupoidStack Type where
  fiber T := ClassifyingFiber G T
  instGroupoid := classifyingFiberGroupoid G
  pull a := { obj := fun _ => ⟨⟨⟩⟩, map := fun h s => h (a s) }
  pullId _ := Iso.refl _
  pullComp _ _ := Iso.refl _
  descent D := by
    refine ⟨⟨fun {P Q a b} h => funext fun t => ?_⟩, ⟨fun a => ?_⟩,
      Functor.essSurj_of_surj fun _ => ⟨⟨⟨⟩⟩, rfl⟩⟩
    · obtain ⟨i,s,rfl⟩ := Limits.Cofan.inj_jointly_surjective_of_isColimit D.isColimit t
      exact congrFun (congrFun h i) s
    · exact ⟨fun t => D.isColimit.desc (Limits.Cofan.mk G fun i => TypeCat.ofHom (a i)) t,
        funext fun i => funext fun s => ConcreteCategory.congr_hom (D.isColimit.fac _ ⟨i⟩) s⟩

def cMap {G H : Type} [AddGroup G] [AddGroup H] : StackMorphism (cStack G) (cStack H) :=
  ⟨fun _ => (Functor.const _).obj (⟨⟨⟩⟩ : ClassifyingFiber H _), fun _ => Iso.refl _⟩

section
variable {C : Type*} [Category C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C)

theorem stack_equiv : (stackComparison f g T).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rintro P Q ⟨a⟩ ⟨b⟩ h
    exact congrArg _ (funext fun i => hom_ext
      (congrFun ((Sigma.incl _).map_injective (congrArg (·.fst) h)) i)
      (congrFun ((Y.restrictFunctor _).inv.map_injective (congrArg (·.snd) h)) i))
  · rintro ⟨D,p⟩ ⟨E,q⟩ ⟨⟨a⟩,b,comm⟩
    obtain ⟨b, rfl⟩ := (Y.restrictFunctor D).inv.map_surjective b
    refine ⟨Sigma.SigmaHom.mk fun i => ⟨a i, b i, ?_⟩, ?_⟩
    · let r : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)) := fun i =>
        ⟨(p i).fst, (q i).snd, (p i).iso ≪≫ (g.app _).mapIso (asIso (b i))⟩
      have h := ((stackComparison f g T).map (X := ⟨D,p⟩) (Y := ⟨D,r⟩)
        (Sigma.SigmaHom.mk fun i => ⟨𝟙 _, b i, by simp [r]⟩)).comm
      have key := comm.trans h.symm
      erw [(lmbDesc f T).map_id ⟨D, fun i => (p i).fst⟩, Category.id_comp] at key
      have := (Z.restrictFunctor D).inv.map_injective ((Iso.cancel_iso_hom_right _ _ _).mp
        (((Z.restrictFunctor D).inv.map_comp_assoc ..).trans key))
      exact (cancel_mono _).mp ((Category.assoc ..).trans (congrFun this i))
    · apply hom_ext <;> rfl
  · rintro ⟨⟨D,x⟩,y,e⟩
    let yy := (Y.restrictFunctor D).obj y
    let y' := (Y.restrictFunctor D).inv.obj yy
    let b : y' ≅ y := stackUnitInvIso Y D y
    obtain ⟨k, hk⟩ := ((Z.restrictFunctor D).asEquivalence.symm.toAdjunction.homEquiv _ _).symm.surjective
      (e.hom ≫ (g.app T).map b.inv)
    let p : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)) := fun i =>
      ⟨x i, yy i, asIso (k i ≫ inv ((g.app _).map (stackCounitInv Y D yy i) ≫
        (g.comm (D.incl i)).hom.app y'))⟩
    have h : (stackComparisonIso f g D p).hom = e.hom ≫ (g.app T).map b.inv := by
      have : (fun i => (p i).iso.hom ≫ (g.app _).map (stackCounitInv Y D yy i) ≫
          (g.comm (D.incl i)).hom.app y') = k :=
        funext fun i => (IsIso.eq_comp_inv _).mp rfl
      exact (congrArg (fun m => (Z.restrictFunctor D).inv.map m ≫ (stackUnitInvIso Z D _).hom) this).trans hk
    refine ⟨⟨D,p⟩, ⟨⟨⟨𝟙 _, b.hom, ?_⟩, ⟨𝟙 _, b.inv, ?_⟩,
      hom_ext (Category.id_comp _) b.hom_inv_id, hom_ext (Category.id_comp _) b.inv_hom_id⟩⟩⟩
    all_goals simp [stackComparison, h]

end
end OMA.Aux_mo_353918

open OMA.Aux_mo_353918 in
theorem OMA.solution : type_of% @OMA.S_mo_353918.main := by
  exact ⟨fun _ _ _ _ _ _ _ f g => pointwise f g, fun _ _ _ _ _ _ f g T => stack_equiv f g T,
    cStack (ZMod 2), cStack (ZMod 3), cStack (ZMod 6), cMap, cMap, cMap,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => stack_equiv ..⟩
