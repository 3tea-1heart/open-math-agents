import OMAStatements.S_mo_295021

/-!
`T F` is the product of `F` with the constant functor on the set of subsets of the bad defects of `F`, and
`η` picks the empty subset. So `η` is invertible at `F` exactly when `F` has no bad defect, that is,
when `F` preserves every selected colimit.
-/

namespace OMA.P_mo_295021

open OMA.S_mo_295021 CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

variable {C : Type u} [SmallCategory C] (Γ : Family.{u, v, w} C)

/- A possible defect: two elements of `F` over objects mapping to `c` with the same image in `F c`. -/
structure Defect (F : C ⥤ Type u) where
  {a b c : C}
  l : a ⟶ c
  m : b ⟶ c
  x : F.obj a
  y : F.obj b
  e : F.map l x = F.map m y

/- `d` is good if every selected cocone at `d.c` reaches the common image and identifies the two elements. -/
def Good (F : C ⥤ Type u) (d : Defect F) : Prop :=
  ∀ K : Test.{u, v, w} C d.c, Selected Γ K →
    (∃ j z, F.map (K.legs.app j) z = F.map d.l d.x) ∧
    ∀ j k (g : d.a ⟶ K.diagram.obj j) (h : d.b ⟶ K.diagram.obj k),
      g ≫ K.legs.app j = d.l → h ≫ K.legs.app k = d.m →
      (K.diagram ⋙ F).ιColimitType j (F.map g d.x) = (K.diagram ⋙ F).ιColimitType k (F.map h d.y)

def push {F G : C ⥤ Type u} (f : F ⟶ G) (d : Defect F) : Defect G :=
  ⟨d.l, d.m, f.app _ d.x, f.app _ d.y, by simp [← NatTrans.naturality_apply, d.e]⟩

lemma good_push {F G : C ⥤ Type u} (f : F ⟶ G) {d : Defect F} (h : Good Γ F d) :
    Good Γ G (push f d) := by
  dsimp only [Good, push] at h ⊢
  intro K hK
  obtain ⟨⟨j, z, hz⟩, hi⟩ := h K hK
  refine ⟨⟨j, f.app _ z, (NatTrans.naturality_apply f _ _).symm.trans
    ((congrArg (f.app _) hz).trans (NatTrans.naturality_apply f _ _))⟩, fun j k g g' h₁ h₂ => ?_⟩
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact congrArg ((K.diagram ⋙ F).descColimitType
    ((K.diagram ⋙ G).coconeTypes.precompose (fun _ => f.app _)
      fun m => funext (NatTrans.naturality_apply f (K.diagram.map m)))) (hi _ _ _ _ h₁ h₂)

/- The set of bad defects of `F`, functorially in `F`. -/
def D : (C ⥤ Type u) ⥤ Type u where
  obj F := Set {d : Defect F // ¬ Good Γ F d}
  map f := ↾fun S => {d | ∃ x ∈ S, push f x.1 = d.1}
  map_id F := by
    ext S d
    exact ⟨fun ⟨x, hx, e⟩ => Subtype.ext e ▸ hx, fun hd => ⟨d, hd, rfl⟩⟩
  map_comp f g := by
    ext S d
    exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨push f x.1, fun h => d.2 (e ▸ good_push Γ g h)⟩, ⟨x, hx, rfl⟩, e⟩,
      fun ⟨y, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, (congrArg (push g) e').trans e⟩⟩

def eta : 𝟭 (C ⥤ Type u) ⟶ 𝟭 _ ⊗ (D Γ ⋙ Functor.const C) where
  app F := { app := fun _ => ↾fun x => (x, (∅ : Set _)) }
  naturality F G f := by
    ext d x
    exact Prod.ext rfl (Set.ext fun _ => ⟨False.elim, fun ⟨_, h, _⟩ => h⟩)

lemma isIso_eta_iff (F : C ⥤ Type u) : IsIso ((eta Γ).app F) ↔ PreservesFamily Γ F := by
  have key : PreservesFamily Γ F ↔ ∀ d : Defect F, Good Γ F d := by
    simp only [PreservesFamily, Types.isColimit_iff_coconeTypesIsColimit]
    constructor
    · intro h d K hK
      have hc := h _ K hK
      refine ⟨hc.ι_jointly_surjective _, fun j k g g' h₁ h₂ => hc.bijective.1 ?_⟩
      change F.map (K.legs.app j) (F.map g d.x) = F.map (K.legs.app k) (F.map g' d.y)
      simp only [← Functor.map_comp_apply, h₁, h₂, d.e]
    · intro h c K hK
      refine ⟨⟨fun a b e => ?_, (Functor.CoconeTypes.descColimitType_surjective_iff _).2 fun y =>
        (h ⟨𝟙 c, 𝟙 c, y, y, rfl⟩ K hK).1.imp fun j ⟨z, hz⟩ => ⟨z, hz.trans (F.map_id_apply _ _)⟩⟩⟩
      obtain ⟨j, z, rfl⟩ := Functor.ιColimitType_jointly_surjective _ a
      obtain ⟨k, t, rfl⟩ := Functor.ιColimitType_jointly_surjective _ b
      simpa using (h ⟨_, _, z, t, e⟩ K hK).2 j k (𝟙 _) (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  rw [key, NatTrans.isIso_iff_isIso_app]
  simp_rw [isIso_iff_bijective]
  constructor
  · intro h d
    by_contra hd
    obtain ⟨x, hx⟩ := (h d.c).2 (F.map d.l d.x, ({⟨d, hd⟩} : Set _))
    exact Set.singleton_ne_empty _ (congrArg Prod.snd hx).symm
  · intro h c
    have : IsEmpty {d : Defect F // ¬ Good Γ F d} := ⟨fun d => d.2 (h _)⟩
    exact ⟨fun _ _ e => congrArg Prod.fst e,
      fun ⟨x, S⟩ => ⟨x, Prod.ext rfl (Subsingleton.elim (α := Set _) _ _)⟩⟩

end OMA.P_mo_295021

theorem OMA.solution : type_of% @OMA.S_mo_295021.main := by
  intro C _ Γ
  exact ⟨_, OMA.P_mo_295021.eta Γ, OMA.P_mo_295021.isIso_eta_iff Γ⟩
