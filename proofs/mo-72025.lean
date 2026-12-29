import OMAStatements.S_mo_72025
open OMA.S_mo_72025
section ABC

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe u v

namespace OMA.P_mo_72025

section Lift

variable {A B X Y : Type u} [Category.{u} A] [Category.{u} B] [Category.{u} X] [Category.{u} Y]

/-- isofibration -/
def IsoFib (p : X ⥤ Y) : Prop :=
  ∀ (x : X) (y : Y) (e : p.obj x ≅ y), ∃ (x' : X) (e' : x ≅ x') (h : p.obj x' = y),
    p.map e'.hom ≫ eqToHom h = e.hom

theorem sandwich {a a' b b' c c' : Y} (E : a ≅ b) (E' : a' ≅ b') (h : b = c) (h' : b' = c')
    (M : a ⟶ a') (β : a ⟶ c) (β' : a' ⟶ c') (N : c ⟶ c') (q : E.hom ≫ eqToHom h = β)
    (q' : E'.hom ≫ eqToHom h' = β') (n : M ≫ β' = β ≫ N) :
    E.inv ≫ M ≫ E'.hom = eqToHom h ≫ N ≫ eqToHom h'.symm := by
  subst h h' q q'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at n ⊢
  rw [n]; simp

theorem strict_lift (i : A ⥤ B) (hi : Function.Injective i.obj) (p : X ⥤ Y) (hp : IsoFib p)
    (f : A ⥤ X) (g : B ⥤ Y) (w : f ⋙ p = i ⋙ g) (G : B ⥤ X) (α : i ⋙ G ≅ f) (β : G ⋙ p ≅ g)
    (hc : ∀ a, p.map (α.hom.app a) ≫ eqToHom (Functor.congr_obj w a) = β.hom.app (i.obj a)) :
    ∃ k : B ⥤ X, i ⋙ k = f ∧ k ⋙ p = g := by
  have key : ∀ b : B, ∃ (x : X) (e : G.obj b ≅ x) (h : p.obj x = g.obj b),
      p.map e.hom ≫ eqToHom h = β.hom.app b ∧
      ∀ a (ha : i.obj a = b), ∃ hx : x = f.obj a,
        G.map (eqToHom ha) ≫ e.hom ≫ eqToHom hx = α.hom.app a := by
    intro b
    by_cases hb : ∃ a, i.obj a = b
    · obtain ⟨a, rfl⟩ := hb
      refine ⟨f.obj a, α.app a, Functor.congr_obj w a, by simpa using hc a, ?_⟩
      intro a' ha'
      obtain rfl := hi ha'
      exact ⟨rfl, by simp⟩
    · obtain ⟨x, e, h, he⟩ := hp (G.obj b) (g.obj b) (β.app b)
      exact ⟨x, e, h, by simpa using he, fun a ha => (hb ⟨a, ha⟩).elim⟩
  choose x e h h1 h2 using key
  refine ⟨G.copyObj x e, ?_, ?_⟩
  · have h3 : ∀ a, ∃ hx : x (i.obj a) = f.obj a, (e (i.obj a)).hom ≫ eqToHom hx = α.hom.app a := by
      intro a
      obtain ⟨hx, hq⟩ := h2 _ a rfl
      refine ⟨hx, ?_⟩
      rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hq
      exact hq
    choose h4 h5 using h3
    refine CategoryTheory.Functor.ext h4 ?_
    intro a a' m
    exact sandwich (e (i.obj a)) (e (i.obj a')) _ _ _ _ _ _ (h5 a) (h5 a') (α.hom.naturality m)
  · refine CategoryTheory.Functor.ext h ?_
    intro b b' m
    have := sandwich (p.mapIso (e b)) (p.mapIso (e b')) (h b) (h b') (p.map (G.map m)) _ _ _ (h1 b) (h1 b')
      (β.hom.naturality m)
    refine Eq.trans ?_ this
    exact (p.map_comp _ _).trans (congrArg (_ ≫ ·) (p.map_comp _ _))

theorem lift_left (i : A ⥤ B) (hi : Function.Injective i.obj) [i.IsEquivalence] (p : X ⥤ Y)
    (hp : IsoFib p) (f : A ⥤ X) (g : B ⥤ Y) (w : f ⋙ p = i ⋙ g) :
    ∃ k : B ⥤ X, i ⋙ k = f ∧ k ⋙ p = g := by
  refine strict_lift i hi p hp f g w (i.inv ⋙ f)
    (Functor.isoWhiskerRight i.asEquivalence.unitIso.symm f ≪≫ f.leftUnitor)
    (Functor.isoWhiskerLeft i.inv (eqToIso w) ≪≫
      Functor.isoWhiskerRight i.asEquivalence.counitIso g ≪≫ g.leftUnitor) ?_
  intro a
  have h2 : i.asEquivalence.counitIso.hom.app (i.obj a) = i.map (i.asEquivalence.unitIso.inv.app a) :=
    i.asEquivalence.counit_app_functor a
  have h3 := Functor.congr_hom w (i.asEquivalence.unitIso.inv.app a)
  have e1 : (Functor.isoWhiskerRight i.asEquivalence.unitIso.symm f ≪≫ f.leftUnitor).hom.app a =
    f.map (i.asEquivalence.unitIso.inv.app a) := Category.comp_id _
  have e2 : (Functor.isoWhiskerLeft i.inv (eqToIso w) ≪≫
      Functor.isoWhiskerRight i.asEquivalence.counitIso g ≪≫ g.leftUnitor).hom.app (i.obj a) =
      (eqToHom w).app (i.inv.obj (i.obj a)) ≫ g.map (i.asEquivalence.counitIso.hom.app (i.obj a)) :=
    congrArg (_ ≫ ·) (Category.comp_id _)
  refine (congrArg (fun t => p.map t ≫ _) e1).trans (Eq.trans ?_ e2.symm)
  rw [h2, eqToHom_app]
  refine (congrArg (· ≫ _) h3).trans ?_
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

theorem lift_right (i : A ⥤ B) (hi : Function.Injective i.obj) (p : X ⥤ Y) [p.IsEquivalence]
    (hp : IsoFib p) (f : A ⥤ X) (g : B ⥤ Y) (w : f ⋙ p = i ⋙ g) :
    ∃ k : B ⥤ X, i ⋙ k = f ∧ k ⋙ p = g := by
  refine strict_lift i hi p hp f g w (g ⋙ p.inv)
    (Functor.isoWhiskerRight (eqToIso w.symm) p.inv ≪≫
      Functor.isoWhiskerLeft f p.asEquivalence.unitIso.symm ≪≫ f.rightUnitor)
    (Functor.isoWhiskerLeft g p.asEquivalence.counitIso ≪≫ g.rightUnitor) ?_
  intro a
  have h2 : p.asEquivalence.counitIso.hom.app (p.obj (f.obj a)) =
      p.map (p.asEquivalence.unitIso.inv.app (f.obj a)) :=
    p.asEquivalence.counit_app_functor _
  have h4 : ∀ {y y' : Y} (h : y = y'), p.map (p.inv.map (eqToHom h)) ≫
      p.asEquivalence.counitIso.hom.app y' = p.asEquivalence.counitIso.hom.app y ≫ eqToHom h := by
    rintro y _ rfl
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (congrArg (· ≫ _) ((congrArg p.map (p.inv.map_id y)).trans (p.map_id _))).trans ?_
    exact Category.id_comp _
  have h5 := h4 (Functor.congr_obj w a).symm
  have e1 : (Functor.isoWhiskerRight (eqToIso w.symm) p.inv ≪≫
      Functor.isoWhiskerLeft f p.asEquivalence.unitIso.symm ≪≫ f.rightUnitor).hom.app a =
      p.inv.map ((eqToHom w.symm).app a) ≫ p.asEquivalence.unitIso.inv.app (f.obj a) :=
    congrArg (_ ≫ ·) (Category.comp_id _)
  have e2 : (Functor.isoWhiskerLeft g p.asEquivalence.counitIso ≪≫ g.rightUnitor).hom.app (i.obj a) =
      p.asEquivalence.counitIso.hom.app (g.obj (i.obj a)) := Category.comp_id _
  refine (congrArg (fun t => p.map t ≫ _) e1).trans (Eq.trans ?_ e2.symm)
  rw [eqToHom_app]
  refine (congrArg (· ≫ _) ((p.map_comp _ _).trans (congrArg (_ ≫ ·) h2.symm))).trans ?_
  refine (congrArg (· ≫ _) h5).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans ?_)
  exact Category.comp_id _

end Lift

/-! ### The category V -/

section V

variable {K : Type (u + 1)} [Category.{u} K] {C : Type u} [Category.{u} C]
  (Φ : C ⥤ Cat.{u, u})

variable (K) in
structure VV where
  d : Cat.{u, u}
  N : ObjectProperty (d ⥤ K)
  iso : N.IsClosedUnderIsomorphisms
  Q : ∀ X : C, Set (Φ.obj X ⟶ d)

namespace VV

instance (v : VV K Φ) : v.N.IsClosedUnderIsomorphisms := v.iso

variable {Φ}

lemma mem_assoc {A B D E : Cat.{u, u}} {S : Set (A ⟶ E)} {q : A ⟶ B} {f : B ⟶ D} {g : D ⟶ E}
    (h : q ≫ f ≫ g ∈ S) : (q ≫ f) ≫ g ∈ S := by rwa [Category.assoc]

structure Hom (v w : VV K Φ) where
  h : v.d ⟶ w.d
  hN : ∀ s, w.N s → v.N (h.toFunctor ⋙ s)
  hQ : ∀ X q, q ∈ v.Q X → q ≫ h ∈ w.Q X

lemma Hom.ext {v w : VV K Φ} {f g : Hom v w} (h : f.h = g.h) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (VV K Φ) where
  Hom := Hom
  id v := ⟨𝟙 _, fun s hs => hs, fun X q hq => by simpa using hq⟩
  comp f g := ⟨f.h ≫ g.h, fun s hs => f.hN _ (g.hN s hs),
    fun X q hq => by simpa using g.hQ _ _ (f.hQ X q hq)⟩

@[simp] lemma id_h (v : VV K Φ) : Hom.h (𝟙 v) = 𝟙 _ := rfl
@[simp] lemma comp_h {v w x : VV K Φ} (f : v ⟶ w) (g : w ⟶ x) : (f ≫ g).h = f.h ≫ g.h := rfl
lemma hom_ext {v w : VV K Φ} {f g : v ⟶ w} (h : f.h = g.h) : f = g := Hom.ext h

variable (K Φ) in
def U : VV K Φ ⥤ Cat.{u, u} where
  obj v := v.d
  map f := f.h

@[simp] lemma U_obj (v : VV K Φ) : (U K Φ).obj v = v.d := rfl
@[simp] lemma U_map {v w : VV K Φ} (f : v ⟶ w) : (U K Φ).map f = f.h := rfl

section Lim
variable {J : Type} [SmallCategory J] (F : J ⥤ VV K Φ)

def limPt (c : Cone (F ⋙ U K Φ)) : VV K Φ where
  d := c.pt
  N s := ∃ j s', (F.obj j).N s' ∧ Nonempty (s ≅ (c.π.app j).toFunctor ⋙ s')
  iso := ⟨fun e ⟨j, s', h, ⟨e'⟩⟩ => ⟨j, s', h, ⟨e.symm ≪≫ e'⟩⟩⟩
  Q X := {q | ∀ j, q ≫ c.π.app j ∈ (F.obj j).Q X}

def limCone (c : Cone (F ⋙ U K Φ)) : Cone F where
  pt := limPt F c
  π := { app j := ⟨c.π.app j, fun s hs => ⟨j, s, hs, ⟨Iso.refl _⟩⟩, fun X q hq => hq j⟩
         naturality j j' m := by apply VV.hom_ext; exact c.π.naturality m }

def limIs (c : Cone (F ⋙ U K Φ)) (hc : IsLimit c) : IsLimit (limCone F c) where
  lift s := ⟨hc.lift ((U K Φ).mapCone s), by
      rintro t ⟨j, s', h, ⟨e⟩⟩
      have e1 := (s.π.app j).hN s' h
      have e2 : (s.π.app j).h = hc.lift ((U K Φ).mapCone s) ≫ c.π.app j :=
        (hc.fac ((U K Φ).mapCone s) j).symm
      rw [e2] at e1
      exact ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft _ e.symm) e1, by
      intro X q hq j
      have := (s.π.app j).hQ X q hq
      have e2 : (s.π.app j).h = hc.lift ((U K Φ).mapCone s) ≫ c.π.app j :=
        (hc.fac ((U K Φ).mapCone s) j).symm
      rw [e2] at this
      exact mem_assoc this⟩
  fac s j := by apply VV.hom_ext; exact hc.fac ((U K Φ).mapCone s) j
  uniq s m h := by
    apply VV.hom_ext
    exact hc.uniq ((U K Φ).mapCone s) m.h (fun j => congrArg Hom.h (h j))

def colimPt (c : Cocone (F ⋙ U K Φ)) : VV K Φ where
  d := c.pt
  N s := ∀ j, (F.obj j).N ((c.ι.app j).toFunctor ⋙ s)
  iso := ⟨fun e h j => ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft _ e) (h j)⟩
  Q X := {q | ∃ j, ∃ q' ∈ (F.obj j).Q X, q = q' ≫ c.ι.app j}

def colimCocone (c : Cocone (F ⋙ U K Φ)) : Cocone F where
  pt := colimPt F c
  ι := { app j := ⟨c.ι.app j, fun s hs => hs j, fun X q hq => ⟨j, q, hq, rfl⟩⟩
         naturality j j' m := by apply VV.hom_ext; exact c.ι.naturality m }

def colimIs (c : Cocone (F ⋙ U K Φ)) (hc : IsColimit c) : IsColimit (colimCocone F c) where
  desc s := ⟨hc.desc ((U K Φ).mapCocone s), by
      intro t h j
      have e1 := (s.ι.app j).hN t h
      have e2 : (s.ι.app j).h = c.ι.app j ≫ hc.desc ((U K Φ).mapCocone s) :=
        (hc.fac ((U K Φ).mapCocone s) j).symm
      rw [e2] at e1
      exact e1, by
      rintro X q ⟨j, q', hq', rfl⟩
      have := (s.ι.app j).hQ X q' hq'
      have e2 : (s.ι.app j).h = c.ι.app j ≫ hc.desc ((U K Φ).mapCocone s) :=
        (hc.fac ((U K Φ).mapCocone s) j).symm
      rw [e2] at this
      exact mem_assoc this⟩
  fac s j := by apply VV.hom_ext; exact hc.fac ((U K Φ).mapCocone s) j
  uniq s m h := by
    apply VV.hom_ext
    exact hc.uniq ((U K Φ).mapCocone s) m.h (fun j => congrArg Hom.h (h j))

end Lim

instance : HasFiniteLimits (VV K Φ) where
  out J _ _ := ⟨fun F => by
    have : HasLimitsOfShape J Cat.{u, u} :=
      hasLimitsOfShape_of_equivalence (AsSmall.equiv.{0, 0, u} (C := J)).symm
    exact ⟨⟨_, limIs F _ (limit.isLimit _)⟩⟩⟩

instance : HasFiniteColimits (VV K Φ) where
  out J _ _ := ⟨fun F => by
    have : HasColimitsOfShape J Cat.{u, u} :=
      hasColimitsOfShape_of_equivalence (AsSmall.equiv.{0, 0, u} (C := J)).symm
    exact ⟨⟨_, colimIs F _ (colimit.isColimit _)⟩⟩⟩

/-! model structure -/

def cof : MorphismProperty (VV K Φ) := fun _ _ f => Function.Injective f.h.toFunctor.obj

def weq : MorphismProperty (VV K Φ) := fun v w f =>
  f.h.toFunctor.IsEquivalence ∧ ∀ s, v.N (f.h.toFunctor ⋙ s) → w.N s

def fibE : MorphismProperty (VV K Φ) := fun v w f =>
  IsoFib f.h.toFunctor ∧ ∀ X q, q ≫ f.h ∈ w.Q X → q ∈ v.Q X

lemma cat_comm {A B X Y : Cat.{u, u}} {f : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {g : B ⟶ Y}
    (w : f ≫ p = i ≫ g) : f.toFunctor ⋙ p.toFunctor = i.toFunctor ⋙ g.toFunctor :=
  congrArg Cat.Hom.toFunctor w

lemma lift1 {A B X Y : VV K Φ} (i : A ⟶ B) (p : X ⟶ Y) (hi : cof i) (hi' : weq i) (hp : fibE p) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have w := cat_comm (congrArg Hom.h sq.w)
    have := hi'.1
    obtain ⟨k, h1, h2⟩ := lift_left _ hi _ hp.1 _ _ w
    refine ⟨⟨⟨⟨k.toCatHom, fun s hs => hi'.2 _ ?_, fun Z q hq => hp.2 _ _ ?_⟩, ?_, ?_⟩⟩⟩
    · have := f.hN s hs
      rw [← h1] at this
      exact this
    · have := g.hQ _ q hq
      have e : g.h = k.toCatHom ≫ p.h := Cat.ext h2.symm
      rw [e] at this
      exact mem_assoc this
    · apply VV.hom_ext; exact Cat.ext h1
    · apply VV.hom_ext; exact Cat.ext h2

lemma lift2 {A B X Y : VV K Φ} (i : A ⟶ B) (p : X ⟶ Y) (hi : cof i) (hp : fibE p) (hp' : weq p) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    have w := cat_comm (congrArg Hom.h sq.w)
    have := hp'.1
    obtain ⟨k, h1, h2⟩ := lift_right _ hi _ hp.1 _ _ w
    refine ⟨⟨⟨⟨k.toCatHom, fun s hs => ?_, fun Z q hq => hp.2 _ _ ?_⟩, ?_, ?_⟩⟩⟩
    · let e : p.h.toFunctor ⋙ p.h.toFunctor.inv ⋙ s ≅ s :=
        Functor.isoWhiskerRight p.h.toFunctor.asEquivalence.unitIso.symm s ≪≫ s.leftUnitor
      have a1 := g.hN _ (hp'.2 _ (ObjectProperty.prop_of_iso _ e.symm hs))
      rw [← h2] at a1
      exact ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft k e) a1
    · have := g.hQ _ q hq
      have e : g.h = k.toCatHom ≫ p.h := Cat.ext h2.symm
      rw [e] at this
      exact mem_assoc this
    · apply VV.hom_ext; exact Cat.ext h1
    · apply VV.hom_ext; exact Cat.ext h2

/-! factorizations -/

section Fac
variable {v w : VV K Φ} (f : v ⟶ w)

abbrev cylMap : v.d ⊕ w.d → w.d := Sum.elim f.h.toFunctor.obj id

abbrev Cyl := InducedCategory w.d (cylMap f)

abbrev cylP : Cyl f ⥤ w.d := inducedFunctor _

def cylI : v.d ⥤ Cyl f where
  obj a := (Sum.inl a : v.d ⊕ w.d)
  map m := InducedCategory.homMk (f.h.toFunctor.map m)

lemma cylP_iso : IsoFib (cylP f) := fun x y e =>
  ⟨(Sum.inr y : v.d ⊕ w.d), InducedCategory.isoMk e, rfl, Category.comp_id _⟩

instance : (cylP f).EssSurj := ⟨fun y => ⟨(Sum.inr y : v.d ⊕ w.d), ⟨Iso.refl _⟩⟩⟩
instance : (cylP f).IsEquivalence where

def cyl : VV K Φ where
  d := Cat.of (Cyl f)
  N s := ∃ s', w.N s' ∧ Nonempty (s ≅ cylP f ⋙ s')
  iso := ⟨fun e ⟨s', h, ⟨e'⟩⟩ => ⟨s', h, ⟨e.symm ≪≫ e'⟩⟩⟩
  Q X := {q | q ≫ (cylP f).toCatHom ∈ w.Q X}

lemma fac2 : ∃ (m : VV K Φ) (i : v ⟶ m) (p : m ⟶ w), i ≫ p = f ∧ cof i ∧ fibE p ∧ weq p := by
  refine ⟨cyl f, ⟨(cylI f).toCatHom, ?_, ?_⟩, ⟨(cylP f).toCatHom, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro s ⟨s', h, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft (cylI f) e.symm) (f.hN _ h)
  · intro X q hq
    exact f.hQ X q hq
  · intro s hs; exact ⟨s, hs, ⟨Iso.refl _⟩⟩
  · intro X q hq; exact hq
  · rfl
  · intro a b h; exact Sum.inl_injective h
  · exact cylP_iso f
  · intro X q h; exact h
  · exact inferInstanceAs (cylP f).IsEquivalence
  · rintro s ⟨s', h, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _
      (((Functor.whiskeringLeft _ _ K).obj (cylP f)).preimageIso e).symm h

structure PathO where
  a : v.d
  b : w.d
  e : f.h.toFunctor.obj a ≅ b

abbrev Path := InducedCategory v.d (PathO.a (f := f))

def pathP : Path f ⥤ w.d where
  obj x := PathO.b (f := f) x
  map {x y} m := (PathO.e (f := f) x).inv ≫ f.h.toFunctor.map m.hom ≫ (PathO.e (f := f) y).hom

def pathI : v.d ⥤ Path f where
  obj a := (⟨a, _, Iso.refl _⟩ : PathO f)
  map m := InducedCategory.homMk m

instance : (pathI f).Full := ⟨fun m => ⟨m.hom, rfl⟩⟩
instance : (pathI f).Faithful := ⟨fun h => congrArg InducedCategory.Hom.hom h⟩
instance : (pathI f).EssSurj := ⟨fun x => ⟨PathO.a (f := f) x, ⟨InducedCategory.isoMk (Iso.refl _)⟩⟩⟩
instance : (pathI f).IsEquivalence where

lemma pathAux {Y : Type u} [Category.{u} Y] {a b c : Y} (E : a ≅ b) (m : b ⟶ c) (i : a ⟶ a)
    (h : i = 𝟙 _) : E.inv ≫ i ≫ E.hom ≫ m = m := by simp [h]

lemma pathP_iso : IsoFib (pathP f) := fun x y e =>
  ⟨(⟨PathO.a (f := f) x, y, PathO.e (f := f) x ≪≫ e⟩ : PathO f), InducedCategory.isoMk (Iso.refl _), rfl, by
    refine (Category.comp_id _).trans ?_
    exact pathAux (PathO.e (f := f) x) e.hom _ (f.h.toFunctor.map_id _)⟩

lemma path_fac : pathI f ⋙ pathP f = f.h.toFunctor :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun a b m => (Category.id_comp _).trans (Category.id_comp _).symm)

def path : VV K Φ where
  d := Cat.of (Path f)
  N s := v.N (pathI f ⋙ s)
  iso := ⟨fun e h => ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft _ e) h⟩
  Q X := {q | q ≫ (pathP f).toCatHom ∈ w.Q X}

lemma fac1 : ∃ (m : VV K Φ) (i : v ⟶ m) (p : m ⟶ w), i ≫ p = f ∧ cof i ∧ weq i ∧ fibE p := by
  have e : (pathI f).toCatHom ≫ (pathP f).toCatHom = f.h := Cat.ext (path_fac f)
  refine ⟨path f, ⟨(pathI f).toCatHom, ?_, ?_⟩, ⟨(pathP f).toCatHom, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s h; exact h
  · intro X q hq
    have := f.hQ X q hq
    rw [← e] at this
    exact mem_assoc this
  · intro s hs
    have := f.hN s hs
    rw [← path_fac f] at this
    exact this
  · intro X q hq; exact hq
  · apply VV.hom_ext; exact e
  · intro a b h; exact congrArg (PathO.a (f := f)) h
  · exact inferInstanceAs (pathI f).IsEquivalence
  · intro s h; exact h
  · exact pathP_iso f
  · intro X q h; exact h

end Fac

lemma weq_iff_comp {A B D : VV K Φ} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).h.toFunctor = f.h.toFunctor ⋙ g.h.toFunctor := rfl

instance : (weq (K := K) (Φ := Φ)).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    have := hf.1; have := hg.1
    exact ⟨inferInstanceAs (f.h.toFunctor ⋙ g.h.toFunctor).IsEquivalence,
      fun s hs => hg.2 _ (hf.2 _ hs)⟩
  of_postcomp {A B D} f g hg hfg := by
    have := hg.1
    have h : (f.h.toFunctor ⋙ g.h.toFunctor).IsEquivalence := hfg.1
    refine ⟨Functor.isEquivalence_of_comp_right _ g.h.toFunctor, fun s hs => ?_⟩
    let e : g.h.toFunctor ⋙ g.h.toFunctor.inv ⋙ s ≅ s :=
        Functor.isoWhiskerRight g.h.toFunctor.asEquivalence.unitIso.symm s ≪≫ s.leftUnitor
    exact ObjectProperty.prop_of_iso _ e (g.hN _ (hfg.2 (g.h.toFunctor.inv ⋙ s)
      (ObjectProperty.prop_of_iso _ (Functor.isoWhiskerLeft f.h.toFunctor e.symm) hs)))
  of_precomp {A B D} f g hf hfg := by
    have := hf.1
    have h : (f.h.toFunctor ⋙ g.h.toFunctor).IsEquivalence := hfg.1
    exact ⟨Functor.isEquivalence_of_comp_left f.h.toFunctor _, fun s hs => hfg.2 s (f.hN _ hs)⟩

lemma retract_equiv {A B X Y : Cat.{u, u}} {f : A ⟶ B} {g : X ⟶ Y}
    (r : RetractArrow f g) (h : g.toFunctor.IsEquivalence) : f.toFunctor.IsEquivalence := by
  have h1 : r.i.left.toFunctor ⋙ g.toFunctor = f.toFunctor ⋙ r.i.right.toFunctor :=
    congrArg Cat.Hom.toFunctor r.i_w
  have h2 : r.r.left.toFunctor ⋙ f.toFunctor = g.toFunctor ⋙ r.r.right.toFunctor :=
    congrArg Cat.Hom.toFunctor r.r_w
  have h3 : r.i.left.toFunctor ⋙ r.r.left.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor r.retract_left
  have h4 : r.i.right.toFunctor ⋙ r.r.right.toFunctor = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor r.retract_right
  generalize r.i.left.toFunctor = il at *
  generalize r.i.right.toFunctor = ir at *
  generalize r.r.left.toFunctor = rl at *
  generalize r.r.right.toFunctor = rr at *
  generalize f.toFunctor = f at *
  generalize g.toFunctor = g at *
  have i1 : f ⋙ ir ≅ il ⋙ g := eqToIso h1.symm
  have i2 : rl ⋙ f ≅ g ⋙ rr := eqToIso h2
  have i3 : il ⋙ rl ≅ 𝟭 _ := eqToIso h3
  have i4 : ir ⋙ rr ≅ 𝟭 _ := eqToIso h4
  exact Functor.IsEquivalence.mk' (F := f) (ir ⋙ g.inv ⋙ rl)
    (i3.symm ≪≫ Functor.isoWhiskerLeft il (rl.leftUnitor.symm ≪≫
      Functor.isoWhiskerRight g.asEquivalence.unitIso rl) ≪≫
      Functor.isoWhiskerRight i1.symm (g.inv ⋙ rl))
    (Functor.isoWhiskerLeft (ir ⋙ g.inv) i2 ≪≫
      Functor.isoWhiskerLeft ir (Functor.isoWhiskerRight g.asEquivalence.counitIso rr ≪≫ rr.leftUnitor)
      ≪≫ i4)

instance : (weq (K := K) (Φ := Φ)).IsStableUnderRetracts where
  of_retract {A B X Y f g} r hg := by
    refine ⟨retract_equiv (RetractArrow.map r (U K Φ)) hg.1, fun s hs => ?_⟩
    have h2 : r.r.left.h.toFunctor ⋙ f.h.toFunctor = g.h.toFunctor ⋙ r.r.right.h.toFunctor :=
      congrArg (fun t => (Hom.h t).toFunctor) r.r_w
    have h4 : r.i.right.h.toFunctor ⋙ r.r.right.h.toFunctor = 𝟭 _ :=
      congrArg (fun t => (Hom.h t).toFunctor) r.retract_right
    have a1 := r.r.left.hN _ hs
    rw [← Functor.assoc, h2] at a1
    have a2 := r.i.right.hN _ (hg.2 (r.r.right.h.toFunctor ⋙ s) a1)
    rw [← Functor.assoc, h4] at a2
    exact a2

instance : (cof (K := K) (Φ := Φ)).IsStableUnderRetracts where
  of_retract {A B X Y f g} r hg := by
    intro a b hab
    have h1 : r.i.left.h.toFunctor ⋙ g.h.toFunctor = f.h.toFunctor ⋙ r.i.right.h.toFunctor :=
      congrArg (fun t => (Hom.h t).toFunctor) r.i_w
    have h3 : r.i.left.h.toFunctor ⋙ r.r.left.h.toFunctor = 𝟭 _ :=
      congrArg (fun t => (Hom.h t).toFunctor) r.retract_left
    have e : g.h.toFunctor.obj (r.i.left.h.toFunctor.obj a) =
        g.h.toFunctor.obj (r.i.left.h.toFunctor.obj b) :=
      (Functor.congr_obj h1 a).trans ((congrArg _ hab).trans (Functor.congr_obj h1 b).symm)
    have e2 := congrArg r.r.left.h.toFunctor.obj (hg e)
    exact (Functor.congr_obj h3 a).symm.trans (e2.trans (Functor.congr_obj h3 b))

instance : CategoryWithCofibrations (VV K Φ) := ⟨cof⟩
instance : CategoryWithWeakEquivalences (VV K Φ) := ⟨weq⟩
instance : CategoryWithFibrations (VV K Φ) := ⟨(cof ⊓ weq).rlp⟩

lemma fibE_le {A B : VV K Φ} (p : A ⟶ B) (hp : fibE p) : (cof ⊓ weq).rlp p :=
  fun _ _ i hi => lift1 i p hi.1 hi.2 hp

instance : (cof (K := K) (Φ := Φ)).HasFactorization ((cof ⊓ weq).rlp ⊓ weq) :=
  ⟨fun f => by
    obtain ⟨m, i, p, h, h1, h2, h3⟩ := fac2 f
    exact ⟨⟨m, i, p, h, h1, fibE_le p h2, h3⟩⟩⟩

instance : (cof (K := K) (Φ := Φ) ⊓ weq).HasFactorization ((cof ⊓ weq).rlp) :=
  ⟨fun f => by
    obtain ⟨m, i, p, h, h1, h2, h3⟩ := fac1 f
    exact ⟨⟨m, i, p, h, ⟨h1, h2⟩, fibE_le p h3⟩⟩⟩

instance wfs1 : (cof (K := K) (Φ := Φ) ⊓ weq).IsWeakFactorizationSystem ((cof ⊓ weq).rlp) :=
  .mk' _ _ (fun _ _ hi hp => hp _ hi)

instance wfs2 : (cof (K := K) (Φ := Φ)).IsWeakFactorizationSystem ((cof ⊓ weq).rlp ⊓ weq) :=
  .mk' _ _ (fun i p hi hp => by
    obtain ⟨m, j, q, h, h1, h2, h3⟩ := fac2 p
    have hj : weq j := (weq (K := K) (Φ := Φ)).of_postcomp j q h3 (h ▸ hp.2)
    have := hp.1 j ⟨h1, hj⟩
    have r := RetractArrow.ofRightLiftingProperty h
    have := lift2 i q hi h2 h3
    exact r.rightLiftingProperty i)

instance model : ModelCategory (VV K Φ) :=
  letI : (weakEquivalences (VV K Φ)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (weq (K := K) (Φ := Φ)).HasTwoOutOfThreeProperty
  letI : (cofibrations (VV K Φ)).IsWeakFactorizationSystem (trivialFibrations (VV K Φ)) :=
    inferInstanceAs ((cof (K := K) (Φ := Φ)).IsWeakFactorizationSystem ((cof ⊓ weq).rlp ⊓ weq))
  letI : (trivialCofibrations (VV K Φ)).IsWeakFactorizationSystem (fibrations (VV K Φ)) := wfs1
  ModelCategory.mk' _

lemma weak_iff {A B : VV K Φ} (f : A ⟶ B) : WeakEquivalence f ↔ weq f :=
  weakEquivalence_iff f

/-! the modules -/

def modF : (VV K Φ)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj v := Cat.of v.unop.N.FullSubcategory
  map {v w} f := (ObjectProperty.lift w.unop.N
    (v.unop.N.ι ⋙ (Functor.whiskeringLeft _ _ K).obj f.unop.h.toFunctor)
    (fun s => f.unop.hN _ s.property)).toCatHom
  map_id v := rfl
  map_comp f g := rfl

lemma modF_equiv {v w : VV K Φ} (f : v ⟶ w) (hf : weq f) :
    (modF.map f.op).toFunctor.IsEquivalence := by
  have := hf.1
  let W := (Functor.whiskeringLeft _ _ K).obj f.h.toFunctor
  have ff : (w.N.ι ⋙ W).FullyFaithful := (ObjectProperty.fullyFaithfulι _).comp (Functor.FullyFaithful.ofFullyFaithful W)
  have : (modF.map f.op).toFunctor.Full := ⟨fun g => ⟨ff.preimage g.hom, by
    apply ObjectProperty.hom_ext; exact ff.map_preimage g.hom⟩⟩
  have : (modF.map f.op).toFunctor.Faithful := ⟨fun {a b g g'} h => by
    apply ff.map_injective; exact (ObjectProperty.ι _).congr_map h⟩
  have : (modF.map f.op).toFunctor.EssSurj := ⟨fun s => by
    let e := W.objObjPreimageIso s.obj
    refine ⟨⟨W.objPreimage s.obj, hf.2 _ (ObjectProperty.prop_of_iso _ e.symm s.property)⟩, ⟨?_⟩⟩
    exact ObjectProperty.isoMk _ e⟩
  exact {}



end VV
end V
end OMA.P_mo_72025

namespace OMA.P_mo_72025

/-! ### shrinking a category strictly -/
section Shr
universe v' u'
variable (O : Type u') [Category.{v'} O] [Small.{u} O] [LocallySmall.{u} O]

structure Shr where
  as : Shrink.{u} O

variable {O} in
noncomputable abbrev Shr.o (x : Shr.{u} O) : O := (equivShrink O).symm x.as

noncomputable instance : Category.{u} (Shr.{u} O) where
  Hom x y := Shrink.{u} (x.o ⟶ y.o)
  id x := equivShrink _ (𝟙 _)
  comp f g := equivShrink _ ((equivShrink _).symm f ≫ (equivShrink _).symm g)
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by simp

noncomputable def shrR : Shr.{u} O ⥤ O where
  obj x := x.o
  map f := (equivShrink _).symm f
  map_id x := (equivShrink _).symm_apply_apply _
  map_comp f g := (equivShrink _).symm_apply_apply _

variable {O} in
lemma shr_o (x : O) : (⟨equivShrink O x⟩ : Shr.{u} O).o = x := (equivShrink _).symm_apply_apply _

noncomputable def shrS : O ⥤ Shr.{u} O where
  obj x := ⟨equivShrink O x⟩
  map {x y} f := (equivShrink _) (eqToHom (shr_o x) ≫ f ≫ eqToHom (shr_o y).symm)
  map_id x := by
    refine congrArg (equivShrink _) ?_
    simp
  map_comp f g := by
    refine congrArg (equivShrink _) ?_
    simp

lemma shrSR : shrS.{u} O ⋙ shrR O = 𝟭 O :=
  CategoryTheory.Functor.ext shr_o (fun x y f => (equivShrink _).symm_apply_apply _)

instance : (shrR.{u} O).Faithful := ⟨fun h => (equivShrink _).symm.injective h⟩
instance : (shrR.{u} O).Full := ⟨fun f => ⟨equivShrink _ f, (equivShrink _).symm_apply_apply _⟩⟩
instance : (shrR.{u} O).EssSurj := ⟨fun x => ⟨(shrS O).obj x, ⟨eqToIso (shr_o x)⟩⟩⟩
instance : (shrR.{u} O).IsEquivalence where

lemma map_eqs {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {a a' b b' : A} (h : a = a')
    (h' : b' = b) (f : a' ⟶ b') : G.map (eqToHom h ≫ f ≫ eqToHom h') =
      eqToHom (congrArg G.obj h) ≫ G.map f ≫ eqToHom (congrArg G.obj h') := by
  subst h h'; simp

lemma shrRS : shrR.{u} O ⋙ shrS O = 𝟭 _ := by
  have h : ∀ x : Shr.{u} O, (⟨equivShrink O x.o⟩ : Shr.{u} O) = x := fun x =>
    congrArg Shr.mk ((equivShrink _).apply_symm_apply _)
  refine CategoryTheory.Functor.ext h (fun x y f => ?_)
  apply (shrR O).map_injective
  have h2 := Functor.congr_hom (shrSR.{u} O) ((shrR O).map f)
  exact h2.trans (map_eqs (shrR O) (h x) (h y).symm f).symm

end Shr

section Formal

variable {D : Type u} [SmallCategory D] (F : Dᵒᵖ ⥤ Cat.{u, u + 1})

/-! the target category K -/

inductive KO : Type (u + 1)
  | star : KO
  | of (x : Grothendieck F) : KO

namespace KO
variable {F}

def Hm : KO F → KO F → Type u
  | star, star => PUnit
  | star, of x => (Z : Dᵒᵖ) × (Z ⟶ x.base)
  | of _, star => PEmpty
  | of x, of y => x ⟶ y

instance : Category (KO F) where
  Hom := Hm
  id
    | star => PUnit.unit
    | of x => 𝟙 x
  comp {x y z} f g := match x, y, z, f, g with
    | star, star, star, _, _ => PUnit.unit
    | star, star, of _, _, g => g
    | star, of _, star, _, g => g.elim
    | star, of _, of _, f, g => ⟨f.1, f.2 ≫ (show _ ⟶ _ from g).base⟩
    | of _, star, _, f, _ => f.elim
    | of _, of _, star, _, g => g.elim
    | of _, of _, of _, f, g => (show _ ⟶ _ from f) ≫ (show _ ⟶ _ from g)
  id_comp {x y} f := by
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · rfl
    · exact f.elim
    · exact @Category.id_comp (Grothendieck F) _ _ _ f
  comp_id {x y} f := by
    rcases x with _ | x <;> rcases y with _ | y
    · rfl
    · exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))
    · exact f.elim
    · exact @Category.comp_id (Grothendieck F) _ _ _ f
  assoc {x y z w} f g h := by
    rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> rcases w with _ | w <;>
      first
      | rfl
      | exact f.elim
      | exact g.elim
      | exact h.elim
      | exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))
      | exact @Category.assoc (Grothendieck F) _ _ _ _ _ f g h

variable (F) in
def inK : Grothendieck F ⥤ KO F where
  obj := of
  map f := f

instance : (inK F).Faithful := ⟨fun h => h⟩

end KO

open KO

abbrev bsF (X : Dᵒᵖ) : F.obj X ⥤ KO F := Grothendieck.ι F X ⋙ inK F

def stF (X : Dᵒᵖ) : F.obj X ⥤ KO F := (Functor.const _).obj star

def linkF {X Y : Dᵒᵖ} (f : X ⟶ Y) : bsF F X ⟶ (F.map f).toFunctor ⋙ bsF F Y :=
  Functor.whiskerRight (Grothendieck.ιNatTrans f) (inK F)

def starF (X : Dᵒᵖ) : stF F X ⟶ bsF F X where
  app N := (⟨X, 𝟙 X⟩ : (Z : Dᵒᵖ) × (Z ⟶ X))
  naturality N N' f := by
    change (⟨X, 𝟙 X⟩ : (Z : Dᵒᵖ) × (Z ⟶ X)) = ⟨X, 𝟙 X ≫ 𝟙 X⟩
    rw [Category.comp_id]

/-- an endomorphism over the star is a map in the fibre -/
lemma of_star {X : Dᵒᵖ} {N N' : F.obj X} (η : (bsF F X).obj N ⟶ (bsF F X).obj N')
    (h : (starF F X).app N ≫ η = (starF F X).app N') : ∃ f : N ⟶ N', η = (bsF F X).map f := by
  have h1 : (⟨X, 𝟙 X ≫ (show (⟨X, N⟩ : Grothendieck F) ⟶ ⟨X, N'⟩ from η).base⟩ :
    (Z : Dᵒᵖ) × (Z ⟶ X)) = ⟨X, 𝟙 X⟩ := h
  have h2 := eq_of_heq (Sigma.mk.inj h1).2
  rw [Category.id_comp] at h2
  change (⟨X, N⟩ : Grothendieck F) ⟶ ⟨X, N'⟩ at η
  obtain ⟨b, φ⟩ := η
  change b = 𝟙 X at h2
  subst h2
  refine ⟨eqToHom (by simp) ≫ φ, ?_⟩
  change (⟨𝟙 X, φ⟩ : (⟨X, N⟩ : Grothendieck F) ⟶ ⟨X, N'⟩) = ⟨𝟙 X, eqToHom _ ≫ eqToHom _ ≫ φ⟩
  congr 1
  simp

lemma eq3 {A : Type*} [Category* A] {a b c e : A} (h1 : a = b) (h2 : b = c) (h3 : c = a) (f : a ⟶ e) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 ≫ f = f := by
  subst h1 h2; simp

lemma link_cancel {X Y : Dᵒᵖ} (f : X ⟶ Y) (N : F.obj X) (M : F.obj Y)
    (a b : (F.map f).toFunctor.obj N ⟶ M)
    (h : (linkF F f).app N ≫ (bsF F Y).map a = (linkF F f).app N ≫ (bsF F Y).map b) : a = b := by
  have h' : (Grothendieck.ιNatTrans f).app N ≫ (Grothendieck.ι F Y).map a =
    (Grothendieck.ιNatTrans f).app N ≫ (Grothendieck.ι F Y).map b := h
  have key : ∀ a : (F.map f).toFunctor.obj N ⟶ M, (Grothendieck.ιNatTrans f).app N ≫
      (Grothendieck.ι F Y).map a = (⟨f, a⟩ : (⟨X, N⟩ : Grothendieck F) ⟶ ⟨Y, M⟩) := by
    intro a
    refine Grothendieck.ext _ _ (Category.comp_id f) ?_
    change eqToHom _ ≫ eqToHom _ ≫ (F.map (𝟙 Y)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ a = a
    refine (congrArg (fun t => eqToHom _ ≫ eqToHom _ ≫ t ≫ eqToHom _ ≫ a)
      ((F.map (𝟙 Y)).toFunctor.map_id _)).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ eqToHom _ ≫ t) (Category.id_comp _)).trans ?_
    exact eq3 _ _ _ a
  rw [key, key] at h'
  exact eq_of_heq (Grothendieck.Hom.mk.inj h').2

variable (W : MorphismProperty D)

/-- names of functors out of `F X` -/
inductive Cd : D → Type u
  | bs (X : D) : Cd X
  | st (X : D) : Cd X
  | pull {Z X : D} (f : Z ⟶ X) (t : Cd Z) : Cd X
  | inv {A Y : D} (p : A ⟶ Y) (hp : W p) (t : Cd Y) : Cd A

variable {F W} (hW : ∀ {A Y : D} (p : A ⟶ Y), W p → (F.map p.op).toFunctor.IsEquivalence)

noncomputable def pinv {A Y : D} (p : A ⟶ Y) (hp : W p) : F.obj (op A) ⥤ F.obj (op Y) :=
  letI := hW p hp
  (F.map p.op).toFunctor.inv

noncomputable def pun {A Y : D} (p : A ⟶ Y) (hp : W p) :
    pinv hW p hp ⋙ (F.map p.op).toFunctor ≅ 𝟭 _ :=
  letI := hW p hp
  (F.map p.op).toFunctor.asEquivalence.counitIso

noncomputable def pco {A Y : D} (p : A ⟶ Y) (hp : W p) :
    (F.map p.op).toFunctor ⋙ pinv hW p hp ≅ 𝟭 _ :=
  letI := hW p hp
  (F.map p.op).toFunctor.asEquivalence.unitIso.symm

noncomputable def dec : ∀ {X : D}, Cd W X → (F.obj (op X) ⥤ KO F)
  | _, .bs X => bsF F (op X)
  | _, .st X => stF F (op X)
  | _, .pull f t => (F.map f.op).toFunctor ⋙ dec t
  | _, .inv p hp t => pinv hW p hp ⋙ dec t

inductive HCd : ∀ {X : D}, Cd W X → Cd W X → Type u
  | link {Z X : D} (f : Z ⟶ X) : HCd (.bs X) (.pull f (.bs Z))
  | star (X : D) : HCd (.st X) (.bs X)
  | eq {X : D} (t t' : Cd W X) (h : dec hW t = dec hW t') : HCd t t'
  | comp {X : D} {t t' t'' : Cd W X} (a : HCd t t') (b : HCd t' t'') : HCd t t''
  | pull {Z X : D} (f : Z ⟶ X) {t t' : Cd W Z} (a : HCd t t') : HCd (.pull f t) (.pull f t')
  | inv {A Y : D} (p : A ⟶ Y) (hp : W p) {t t' : Cd W Y} (a : HCd t t') :
      HCd (.inv p hp t) (.inv p hp t')
  | un {A Y : D} (p : A ⟶ Y) (hp : W p) (t : Cd W A) : HCd (.inv p hp (.pull p t)) t
  | un' {A Y : D} (p : A ⟶ Y) (hp : W p) (t : Cd W A) : HCd t (.inv p hp (.pull p t))
  | co {A Y : D} (p : A ⟶ Y) (hp : W p) (t : Cd W Y) : HCd (.pull p (.inv p hp t)) t
  | co' {A Y : D} (p : A ⟶ Y) (hp : W p) (t : Cd W Y) : HCd t (.pull p (.inv p hp t))

noncomputable def decH : ∀ {X : D} {t t' : Cd W X}, HCd hW t t' → (dec hW t ⟶ dec hW t')
  | _, _, _, .link f => linkF F f.op
  | _, _, _, .star X => starF F (op X)
  | _, _, _, .eq _ _ h => eqToHom h
  | _, _, _, .comp a b => decH a ≫ decH b
  | _, _, _, .pull f a => Functor.whiskerLeft (F.map f.op).toFunctor (decH a)
  | _, _, _, .inv p hp a => Functor.whiskerLeft (pinv hW p hp) (decH a)
  | _, _, _, .un p hp t => Functor.whiskerRight (pun hW p hp).hom (dec hW t)
  | _, _, _, .un' p hp t => Functor.whiskerRight (pun hW p hp).inv (dec hW t)
  | _, _, _, .co p hp t => Functor.whiskerRight (pco hW p hp).hom (dec hW t)
  | _, _, _, .co' p hp t => Functor.whiskerRight (pco hW p hp).inv (dec hW t)

/-- the big form of `d_X` -/
structure OO (X : D) where
  t : F.obj (op X) ⥤ KO F
  h : ∃ c : Cd W X, dec hW c = t

variable {hW}

inductive IsH {X : D} : ∀ {t t' : F.obj (op X) ⥤ KO F}, (t ⟶ t') → Prop
  | mk {c c' : Cd W X} (h : HCd hW c c') : IsH (decH hW h)

lemma IsH.out {X : D} {t t' : F.obj (op X) ⥤ KO F} {ν : t ⟶ t'} (hν : IsH (hW := hW) ν) :
    ∃ (c c' : Cd W X) (e : t = dec hW c) (e' : dec hW c' = t') (h : HCd hW c c'),
      ν = eqToHom e ≫ decH hW h ≫ eqToHom e' := by
  cases hν with
  | mk h => exact ⟨_, _, rfl, rfl, h, by simp⟩

lemma IsH.of {X : D} {t t' : F.obj (op X) ⥤ KO F} {ν : t ⟶ t'} (c c' : Cd W X) (e : t = dec hW c)
    (e' : dec hW c' = t') (h : HCd hW c c') (hν : ν = eqToHom e ≫ decH hW h ≫ eqToHom e') :
    IsH (hW := hW) ν := by
  subst e e' hν
  simpa using IsH.mk h

structure OO.Hom {X : D} (t t' : OO hW X) where
  ν : t.t ⟶ t'.t
  h : IsH (hW := hW) ν

lemma OO.Hom.ext {X : D} {t t' : OO hW X} {f g : OO.Hom t t'} (h : f.ν = g.ν) : f = g := by
  cases f; cases g; cases h; rfl

instance (X : D) : Category (OO hW X) where
  Hom := OO.Hom
  id t := ⟨𝟙 _, by
    obtain ⟨c, hc⟩ := t.h
    exact .of c c hc.symm hc (.eq _ _ rfl) (by simp [decH])⟩
  comp f g := ⟨f.ν ≫ g.ν, by
    obtain ⟨c1, c2, e1, e2, h, h'⟩ := f.h.out
    obtain ⟨c3, c4, e3, e4, k, k'⟩ := g.h.out
    exact .of c1 c4 e1 e4 (.comp h (.comp (.eq _ _ (e2.trans e3)) k)) (by
      rw [h', k']; simp [decH])⟩
  id_comp f := OO.Hom.ext (Category.id_comp f.ν)
  comp_id f := OO.Hom.ext (Category.comp_id f.ν)
  assoc f g h := OO.Hom.ext (Category.assoc f.ν g.ν h.ν)

@[simp] lemma OO.id_ν {X : D} (t : OO hW X) : OO.Hom.ν (𝟙 t) = 𝟙 _ := rfl
@[simp] lemma OO.comp_ν {X : D} {t t' t'' : OO hW X} (f : t ⟶ t') (g : t' ⟶ t'') :
    (f ≫ g).ν = f.ν ≫ g.ν := rfl
lemma OO.hom_ext {X : D} {t t' : OO hW X} {f g : t ⟶ t'} (h : f.ν = g.ν) : f = g := OO.Hom.ext h

lemma OO.ext' {X : D} {t t' : OO hW X} (h : t.t = t'.t) : t = t' := by
  cases t; cases t'; cases h; rfl

instance (X : D) : Small.{u} (OO hW X) :=
  small_of_surjective (f := fun c : Cd W X => (⟨dec hW c, c, rfl⟩ : OO hW X))
    (fun t => by obtain ⟨c, h⟩ := t.h; exact ⟨c, OO.ext' h⟩)

instance (X : D) : LocallySmall.{u} (OO hW X) := ⟨fun t t' => by
  let T := (c : {c : Cd W X // t.t = dec hW c}) × (c' : {c : Cd W X // dec hW c = t'.t}) × HCd hW c.1 c'.1
  exact small_of_surjective (α := T)
    (f := fun x => (⟨eqToHom x.1.2 ≫ decH hW x.2.2 ≫ eqToHom x.2.1.2, IsH.of _ _ x.1.2 x.2.1.2 x.2.2 rfl⟩ : t ⟶ t'))
    (fun f => by
      obtain ⟨c, c', e, e', h, h'⟩ := f.h.out
      exact ⟨⟨⟨c, e⟩, ⟨c', e'⟩, h⟩, OO.Hom.ext h'.symm⟩)⟩

noncomputable def mkO {X : D} (c : Cd W X) : OO hW X := ⟨dec hW c, c, rfl⟩
noncomputable def mkH {X : D} {c c' : Cd W X} (h : HCd hW c c') : (mkO c : OO hW X) ⟶ mkO c' :=
  ⟨decH hW h, IsH.mk h⟩

lemma isH_pull {X Y : D} (f : X ⟶ Y) {t t' : F.obj (op X) ⥤ KO F} {ν : t ⟶ t'}
    (h : IsH (hW := hW) ν) : IsH (hW := hW) (Functor.whiskerLeft (F.map f.op).toFunctor ν) := by
  cases h with
  | mk h => exact IsH.mk (.pull f h)

lemma isH_inv {A Y : D} (p : A ⟶ Y) (hp : W p) {t t' : F.obj (op Y) ⥤ KO F} {ν : t ⟶ t'}
    (h : IsH (hW := hW) ν) : IsH (hW := hW) (Functor.whiskerLeft (pinv hW p hp) ν) := by
  cases h with
  | mk h => exact IsH.mk (.inv p hp h)

/-- pushing names forward along `f` -/
def phiO {X Y : D} (f : X ⟶ Y) : OO hW X ⥤ OO hW Y where
  obj t := ⟨(F.map f.op).toFunctor ⋙ t.t, by
    obtain ⟨c, h⟩ := t.h
    exact ⟨.pull f c, by rw [dec, h]⟩⟩
  map a := ⟨Functor.whiskerLeft _ a.ν, by
    obtain ⟨ν, h⟩ := a
    exact isH_pull f h⟩
  map_id t := OO.Hom.ext (Functor.whiskerLeft_id' _)
  map_comp a b := OO.Hom.ext (Functor.whiskerLeft_comp _ _ _)

noncomputable def psiO {A Y : D} (p : A ⟶ Y) (hp : W p) : OO hW Y ⥤ OO hW A where
  obj t := ⟨pinv hW p hp ⋙ t.t, by
    obtain ⟨c, h⟩ := t.h
    exact ⟨.inv p hp c, by rw [dec, h]⟩⟩
  map a := ⟨Functor.whiskerLeft _ a.ν, by
    obtain ⟨ν, h⟩ := a
    exact isH_inv p hp h⟩
  map_id t := OO.Hom.ext (Functor.whiskerLeft_id' _)
  map_comp a b := OO.Hom.ext (Functor.whiskerLeft_comp _ _ _)

lemma phi_equiv {A Y : D} (p : A ⟶ Y) (hp : W p) : (phiO (hW := hW) p).IsEquivalence := by
  refine CategoryTheory.Functor.IsEquivalence.mk' (psiO p hp)
    (NatIso.ofComponents (fun t => ⟨⟨Functor.whiskerRight (pun hW p hp).inv t.t, ?_⟩,
      ⟨Functor.whiskerRight (pun hW p hp).hom t.t, ?_⟩, ?_, ?_⟩) ?_)
    (NatIso.ofComponents (fun t => ⟨⟨Functor.whiskerRight (pco hW p hp).hom t.t, ?_⟩,
      ⟨Functor.whiskerRight (pco hW p hp).inv t.t, ?_⟩, ?_, ?_⟩) ?_)
  · obtain ⟨t, c, rfl⟩ := t
    exact IsH.mk (.un' p hp c)
  · obtain ⟨t, c, rfl⟩ := t
    exact IsH.mk (.un p hp c)
  · exact OO.Hom.ext (Functor.isoWhiskerRight (pun hW p hp) t.t).inv_hom_id
  · exact OO.Hom.ext (Functor.isoWhiskerRight (pun hW p hp) t.t).hom_inv_id
  · intro t t' a; apply OO.hom_ext; ext N; simp [phiO, psiO]
  · obtain ⟨t, c, rfl⟩ := t
    exact IsH.mk (.co p hp c)
  · obtain ⟨t, c, rfl⟩ := t
    exact IsH.mk (.co' p hp c)
  · exact OO.Hom.ext (Functor.isoWhiskerRight (pco hW p hp) t.t).hom_inv_id
  · exact OO.Hom.ext (Functor.isoWhiskerRight (pco hW p hp) t.t).inv_hom_id
  · intro t t' a; apply OO.hom_ext; ext N; simp [phiO, psiO]

/-- evaluation -/
def evO (X : D) : F.obj (op X) ⥤ (OO hW X ⥤ KO F) where
  obj N := { obj t := t.t.obj N, map a := a.ν.app N }
  map f := { app t := t.t.map f, naturality t t' a := (a.ν.naturality f).symm }
  map_id N := by ext t; exact t.t.map_id N
  map_comp f g := by ext t; exact t.t.map_comp f g

lemma ev_base {X : D} {N N' : F.obj (op X)} (η : (evO (hW := hW) X).obj N ⟶ (evO X).obj N') :
    ∃ f : N ⟶ N', η.app (mkO (.bs X)) = (bsF F (op X)).map f := by
  apply of_star
  have := η.naturality (mkH (HCd.star X))
  refine this.trans ?_
  exact (rfl : η.app (mkO (.st X)) ≫ (starF F (op X)).app N' = (starF F (op X)).app N')

lemma ev_all {X : D} (c : Cd W X) : ∀ {N N' : F.obj (op X)}
    (η : (evO (hW := hW) X).obj N ⟶ (evO X).obj N') (f : N ⟶ N')
    (_ : η.app (mkO (.bs X)) = (bsF F (op X)).map f), η.app (mkO c) = (dec hW c).map f := by
  induction c with
  | bs X => intro N N' η f h; exact h
  | st X => intro N N' η f h; rfl
  | @pull Z X g t ih =>
    intro N N' η f h
    let η' : (evO (hW := hW) Z).obj ((F.map g.op).toFunctor.obj N) ⟶
        (evO Z).obj ((F.map g.op).toFunctor.obj N') :=
      { app := fun s => η.app ((phiO g).obj s)
        naturality := fun s s' a => η.naturality ((phiO g).map a) }
    refine ih η' ((F.map g.op).toFunctor.map f) ?_
    obtain ⟨f'', h''⟩ := ev_base η'
    rw [h'']
    congr 1
    apply link_cancel F g.op N
    have n1 := η.naturality (mkH (HCd.link g))
    have n2 := (linkF F g.op).naturality f
    rw [← h''] 
    refine (n1.trans ?_).trans n2
    exact congrArg (· ≫ _) h
  | @inv A Y p hp t ih =>
    intro N N' η f h
    let η' : (evO (hW := hW) Y).obj ((pinv hW p hp).obj N) ⟶ (evO Y).obj ((pinv hW p hp).obj N') :=
      { app := fun s => η.app ((psiO p hp).obj s)
        naturality := fun s s' a => η.naturality ((psiO p hp).map a) }
    refine ih η' ((pinv hW p hp).map f) ?_
    obtain ⟨f'', h''⟩ := ev_base η'
    rw [h'']
    congr 1
    have := hW p hp
    apply (F.map p.op).toFunctor.map_injective
    rw [← cancel_mono ((pun hW p hp).hom.app N')]
    apply link_cancel F p.op
    have n1 := η.naturality (mkH (HCd.comp (HCd.inv p hp (HCd.link p)) (HCd.un p hp (.bs A))))
    have n2 := (Functor.whiskerLeft (pinv hW p hp) (linkF F p.op) ≫
      Functor.whiskerRight (pun hW p hp).hom (bsF F (op A))).naturality f
    have n3 := (linkF F p.op).naturality f''
    have n4 := (linkF F p.op).naturality ((pinv hW p hp).map f)
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ _) n3.symm).trans (Eq.trans ?_ (congrArg (· ≫ _) n4))
    rw [Category.assoc, Category.assoc, ← h'']
    refine Eq.trans ?_ n2.symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
    exact n1.symm

instance (X : D) : (evO (hW := hW) X).Full := ⟨fun {N N'} η => by
  obtain ⟨f, h⟩ := ev_base η
  refine ⟨f, ?_⟩
  ext t
  obtain ⟨t, c, rfl⟩ := t
  exact (ev_all c η f h).symm⟩

instance (X : D) : (evO (hW := hW) X).Faithful := ⟨fun {N N' f g} h => by
  have h1 := congrArg (fun η => NatTrans.app η (mkO (.bs X))) h
  exact (bsF F (op X)).map_injective h1⟩

lemma OO.eq_ν {X : D} {t t' : OO hW X} (h : t = t') :
    OO.Hom.ν (eqToHom h) = eqToHom (congrArg OO.t h) := by subst h; rfl

lemma whisk_eq {A B E : Type*} [Category* A] [Category* B] [Category* E] {G G' : A ⥤ B} (h : G = G')
    {t t' : B ⥤ E} (ν : t ⟶ t') : Functor.whiskerLeft G ν =
      eqToHom (by rw [h]) ≫ Functor.whiskerLeft G' ν ≫ eqToHom (by rw [h]) := by
  subst h; simp

lemma phiO_id (X : D) : phiO (hW := hW) (𝟙 X) = 𝟭 _ := by
  have h : (F.map (𝟙 X).op).toFunctor = 𝟭 _ := congrArg Cat.Hom.toFunctor (F.map_id (op X))
  refine CategoryTheory.Functor.ext (fun t => OO.ext' ?_) (fun t t' a => ?_)
  · change (F.map (𝟙 X).op).toFunctor ⋙ t.t = _
    rw [h]; rfl
  · apply OO.Hom.ext
    rw [OO.comp_ν, OO.comp_ν, OO.eq_ν, OO.eq_ν]
    exact whisk_eq h a.ν

lemma phiO_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    phiO (hW := hW) (f ≫ g) = phiO f ⋙ phiO g := by
  have h : (F.map (f ≫ g).op).toFunctor = (F.map g.op).toFunctor ⋙ (F.map f.op).toFunctor :=
    congrArg Cat.Hom.toFunctor (F.map_comp g.op f.op)
  refine CategoryTheory.Functor.ext (fun t => OO.ext' ?_) (fun t t' a => ?_)
  · change (F.map (f ≫ g).op).toFunctor ⋙ t.t = _
    rw [h]; rfl
  · apply OO.Hom.ext
    rw [OO.comp_ν, OO.comp_ν, OO.eq_ν, OO.eq_ν]
    exact whisk_eq h a.ν

variable (hW) in
noncomputable def PhiC : D ⥤ Cat.{u, u} where
  obj X := Cat.of (Shr.{u} (OO hW X))
  map f := (shrR _ ⋙ phiO f ⋙ shrS _).toCatHom
  map_id X := by
    apply Cat.ext
    change shrR _ ⋙ phiO (𝟙 X) ⋙ shrS _ = 𝟭 _
    rw [phiO_id]
    exact shrRS _
  map_comp {X Y Z} f g := by
    apply Cat.ext
    change shrR _ ⋙ phiO (f ≫ g) ⋙ shrS _ = (shrR _ ⋙ phiO f ⋙ shrS _) ⋙ shrR _ ⋙ phiO g ⋙ shrS _
    rw [phiO_comp]
    have := shrSR.{u} (OO hW Y)
    calc _ = shrR _ ⋙ phiO f ⋙ 𝟭 _ ⋙ phiO g ⋙ shrS _ := rfl
      _ = _ := by rw [← this]; rfl

end Formal
end OMA.P_mo_72025

namespace OMA.P_mo_72025
section Asm
variable {D : Type u} [SmallCategory D] {F : Dᵒᵖ ⥤ Cat.{u, u + 1}} {W : MorphismProperty D}
  (hW : ∀ {A Y : D} (p : A ⟶ Y), W p → (F.map p.op).toFunctor.IsEquivalence)

noncomputable def evS (X : D) : F.obj (op X) ⥤ ((PhiC hW).obj X ⥤ KO F) :=
  evO (hW := hW) X ⋙ (Functor.whiskeringLeft _ _ _).obj (shrR _)

instance (X : D) : (evS hW X).Full :=
  have : ((Functor.whiskeringLeft _ _ (KO F)).obj (shrR.{u} (OO hW X))).Full := inferInstance
  Functor.Full.comp (evO (hW := hW) X) ((Functor.whiskeringLeft _ _ (KO F)).obj (shrR.{u} (OO hW X)))
instance (X : D) : (evS hW X).Faithful :=
  have : ((Functor.whiskeringLeft _ _ (KO F)).obj (shrR.{u} (OO hW X))).Faithful := inferInstance
  Functor.Faithful.comp (evO (hW := hW) X) ((Functor.whiskeringLeft _ _ (KO F)).obj (shrR.{u} (OO hW X)))

lemma evS_nat {X Y : D} (f : X ⟶ Y) (N : F.obj (op Y)) :
    ((PhiC hW).map f).toFunctor ⋙ (evS hW Y).obj N = (evS hW X).obj ((F.map f.op).toFunctor.obj N) := by
  change (shrR _ ⋙ phiO f ⋙ shrS _) ⋙ shrR _ ⋙ (evO Y).obj N = _
  calc _ = shrR _ ⋙ phiO f ⋙ (shrS _ ⋙ shrR _) ⋙ (evO (hW := hW) Y).obj N := rfl
    _ = _ := by rw [shrSR]; rfl

lemma evS_nat_hom {X Y : D} (f : X ⟶ Y) {N N' : F.obj (op Y)} (a : N ⟶ N') :
    (evS hW X).map ((F.map f.op).toFunctor.map a) = eqToHom (evS_nat hW f N).symm ≫
      Functor.whiskerLeft ((PhiC hW).map f).toFunctor ((evS hW Y).map a) ≫ eqToHom (evS_nat hW f N') := by
  have h : ((PhiC hW).map f).toFunctor ⋙ shrR _ = shrR _ ⋙ phiO (hW := hW) f := by
    change (shrR _ ⋙ phiO f ⋙ shrS _) ⋙ shrR _ = _
    calc _ = shrR _ ⋙ phiO f ⋙ (shrS _ ⋙ shrR _) := rfl
      _ = _ := by rw [shrSR]; rfl
  have h2 := whisk_eq h ((evO (hW := hW) Y).map a)
  have h3 : Functor.whiskerLeft ((PhiC hW).map f).toFunctor ((evS hW Y).map a) =
    eqToHom (evS_nat hW f N) ≫ (evS hW X).map ((F.map f.op).toFunctor.map a) ≫
      eqToHom (evS_nat hW f N').symm := h2
  rw [h3]; simp

noncomputable def JO : D ⥤ VV (KO F) (PhiC hW) where
  obj X := { d := (PhiC hW).obj X
             N := fun s => ∃ N, Nonempty (s ≅ (evS hW X).obj N)
             iso := ⟨fun e ⟨N, ⟨e'⟩⟩ => ⟨N, ⟨e.symm ≪≫ e'⟩⟩⟩
             Q := fun Z => Set.range (fun f : Z ⟶ X => (PhiC hW).map f) }
  map {X Y} f := ⟨(PhiC hW).map f, by
      rintro s ⟨N, ⟨e⟩⟩
      exact ⟨(F.map f.op).toFunctor.obj N,
        ⟨Functor.isoWhiskerLeft _ e ≪≫ eqToIso (evS_nat hW f N)⟩⟩, by
      rintro Z _ ⟨g, rfl⟩
      exact ⟨g ≫ f, (PhiC hW).map_comp g f⟩⟩
  map_id X := by apply VV.hom_ext; exact (PhiC hW).map_id X
  map_comp f g := by apply VV.hom_ext; exact (PhiC hW).map_comp f g

instance : (JO hW).Full := ⟨fun {X Y} h => by
  obtain ⟨f, hf⟩ := h.hQ X (𝟙 _) ⟨𝟙 X, (PhiC hW).map_id X⟩
  refine ⟨f, ?_⟩
  apply VV.hom_ext
  exact hf.trans (Category.id_comp _)⟩

lemma Phi_faithful (hF : ∀ (X Y : D) (f g : X ⟶ Y),
    (∀ N, (F.map f.op).toFunctor.obj N = (F.map g.op).toFunctor.obj N) → f = g)
    {X Y : D} (f g : X ⟶ Y) (h : (PhiC hW).map f = (PhiC hW).map g) : f = g := by
  apply hF
  intro N
  have h1 := evS_nat hW f N
  rw [h, evS_nat hW g N] at h1
  have h2 := Functor.congr_obj h1 ((shrS _).obj (mkO (.bs X)))
  have h3 : ∀ M : F.obj (op X), ((evS hW X).obj M).obj ((shrS _).obj (mkO (.bs X))) = KO.of ⟨op X, M⟩ := by
    intro M
    change ((evO X).obj M).obj ((shrS _ ⋙ shrR _).obj (mkO (.bs X))) = _
    rw [shrSR]; rfl
  rw [h3, h3] at h2
  exact (eq_of_heq (Grothendieck.mk.inj (KO.of.inj h2)).2).symm

lemma JO_faithful (hF : ∀ (X Y : D) (f g : X ⟶ Y),
    (∀ N, (F.map f.op).toFunctor.obj N = (F.map g.op).toFunctor.obj N) → f = g) :
    (JO hW).Faithful := ⟨fun {X Y f g} h => Phi_faithful hW hF f g (congrArg VV.Hom.h h)⟩

lemma JO_weq {A Y : D} (p : A ⟶ Y) (hp : W p) : VV.weq ((JO hW).map p) := by
  have e1 := phi_equiv (hW := hW) p hp
  have e0 : (shrS.{u} (OO hW Y)).IsEquivalence := by
    have : (shrS.{u} (OO hW Y) ⋙ shrR _).IsEquivalence := by
      rw [shrSR]; infer_instance
    exact Functor.isEquivalence_of_comp_right _ (shrR _)
  have e2 : ((PhiC hW).map p).toFunctor.IsEquivalence :=
    inferInstanceAs (shrR _ ⋙ phiO p ⋙ shrS _).IsEquivalence
  refine ⟨e2, ?_⟩
  rintro s ⟨M, ⟨e⟩⟩
  have := hW p hp
  let N := (F.map p.op).toFunctor.objPreimage M
  let i : (F.map p.op).toFunctor.obj N ≅ M := (F.map p.op).toFunctor.objObjPreimageIso M
  refine ⟨N, ⟨((Functor.whiskeringLeft _ _ _).obj ((PhiC hW).map p).toFunctor).preimageIso
    (e ≪≫ (evS hW A).mapIso i.symm ≪≫ eqToIso (evS_nat hW p N).symm)⟩⟩

/-- the strict comparison -/
noncomputable def cmp : F ⟶ (JO hW).op ⋙ VV.modF where
  app X := (ObjectProperty.lift ((JO hW).obj X.unop).N (evS hW X.unop) (fun N => ⟨N, ⟨Iso.refl _⟩⟩)).toCatHom
  naturality X Y f := by
    apply Cat.ext
    refine CategoryTheory.Functor.ext (fun N => ?_) (fun N N' a => ?_)
    · apply ObjectProperty.FullSubcategory.ext
      exact (evS_nat hW f.unop N).symm
    · apply (ObjectProperty.ι _).map_injective
      refine Eq.trans ?_ (map_eqs _ _ _ _).symm
      exact evS_nat_hom hW f.unop a

instance (X : D) : ((cmp hW).app (op X)).toFunctor.IsEquivalence := by
  let G := ObjectProperty.lift ((JO hW).obj X).N (evS hW X) (fun N => ⟨N, ⟨Iso.refl _⟩⟩)
  have : G.EssSurj := ⟨fun s => by
    obtain ⟨N, ⟨e⟩⟩ := s.property
    exact ⟨N, ⟨ObjectProperty.isoMk _ e.symm⟩⟩⟩
  have : G.Full := ⟨fun g => ⟨(evS hW X).preimage g.hom, by
    apply ObjectProperty.hom_ext; exact (evS hW X).map_preimage g.hom⟩⟩
  have : G.Faithful := ⟨fun h => (evS hW X).map_injective ((ObjectProperty.ι _).congr_map h)⟩
  exact (show G.IsEquivalence from {})

end Asm

theorem formalC {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u} C]
    (FC : Cᵒᵖ ⥤ Cat.{u, u + 1})
    (hF : ∀ (X Y : C) (f g : X ⟶ Y),
      (∀ N, (FC.map f.op).toFunctor.obj N = (FC.map g.op).toFunctor.obj N) → f = g) :
    ∃ (V : Type (u + 1)) (_ : Category.{u} V) (_ : ModelCategory V) (J : C ⥤ V) (_ : J.Full)
      (_ : J.Faithful) (M : Vᵒᵖ ⥤ Cat.{u, u + 1}) (κ : FC ⟶ J.op ⋙ M),
      (∀ X, (κ.app X).toFunctor.IsEquivalence) ∧
      (∀ (X Y : C) (f : X ⟶ Y), (FC.map f.op).toFunctor.IsEquivalence → WeakEquivalence (J.map f)) ∧
      (∀ (A B : V) (f : A ⟶ B), WeakEquivalence f → (M.map f.op).toFunctor.IsEquivalence) := by
  let q := equivSmallModel.{u} C
  let F : (SmallModel.{u} C)ᵒᵖ ⥤ Cat.{u, u + 1} := q.inverse.op ⋙ FC
  let W : MorphismProperty (SmallModel.{u} C) := fun _ _ p => (F.map p.op).toFunctor.IsEquivalence
  have hW : ∀ {A Y : SmallModel.{u} C} (p : A ⟶ Y), W p → (F.map p.op).toFunctor.IsEquivalence :=
    fun p h => h
  have hf : (JO hW).Faithful := JO_faithful hW (fun X Y f g h =>
    q.inverse.map_injective (hF _ _ _ _ h))
  let ι : FC ≅ q.functor.op ⋙ F :=
    NatIso.ofComponents (fun X => FC.mapIso (q.unitIso.app X.unop).symm.op) (fun {X Y} f => by
      change FC.map f ≫ FC.map (q.unitIso.inv.app Y.unop).op =
        FC.map (q.unitIso.inv.app X.unop).op ≫ FC.map (q.inverse.map (q.functor.map f.unop)).op
      rw [← FC.map_comp, ← FC.map_comp]
      congr 1
      apply Quiver.Hom.unop_inj
      exact (q.unitIso.inv.naturality f.unop).symm)
  refine ⟨VV (KO F) (PhiC hW), inferInstance, inferInstance, q.functor ⋙ JO hW, inferInstance,
    inferInstance, VV.modF, ι.hom ≫ Functor.whiskerLeft q.functor.op (cmp hW), ?_, ?_, ?_⟩
  · intro X
    have h1 : ((cmp hW).app (op (q.functor.obj X.unop))).toFunctor.IsEquivalence := inferInstance
    have h2 : (ι.hom.app X).toFunctor.IsEquivalence :=
      (Cat.equivOfIso (ι.app X)).isEquivalence_functor
    exact inferInstanceAs ((ι.hom.app X).toFunctor ⋙
      ((cmp hW).app (op (q.functor.obj X.unop))).toFunctor).IsEquivalence
  · intro X Y f h
    rw [VV.weak_iff]
    refine JO_weq hW (q.functor.map f) ?_
    have h2 : ∀ X, (ι.hom.app X).toFunctor.IsEquivalence := fun X =>
      (Cat.equivOfIso (ι.app X)).isEquivalence_functor
    have h3 := congrArg Cat.Hom.toFunctor (ι.hom.naturality f.op)
    have h4 := h2 (op X)
    have h5 := h2 (op Y)
    have h6 : ((ι.hom.app (op Y)).toFunctor ⋙ (F.map (q.functor.map f).op).toFunctor).IsEquivalence := by
      have : ((FC.map f.op).toFunctor ⋙ (ι.hom.app (op X)).toFunctor).IsEquivalence := inferInstance
      have h7 : (FC.map f.op).toFunctor ⋙ (ι.hom.app (op X)).toFunctor =
        (ι.hom.app (op Y)).toFunctor ⋙ (F.map (q.functor.map f).op).toFunctor := h3
      rw [← h7]; exact this
    exact Functor.isEquivalence_of_comp_left (ι.hom.app (op Y)).toFunctor _
  · intro A B f h
    exact VV.modF_equiv f ((VV.weak_iff f).1 h)
end OMA.P_mo_72025

end ABC

section RED
universe u v
open CategoryTheory Limits AlgebraicGeometry Opposite HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory MonObj


namespace OMA.P_mo_72025
open OMA.S_mo_72025 Pseudofunctor.LocallyDiscreteOpToCat

/-! ### strict shrinking of the morphisms -/
section HS
universe v' u'
structure HS (O : Type u') where
  as : O

variable (O : Type u') [Category.{v'} O] [LocallySmall.{u} O]

noncomputable instance : Category.{u} (HS O) where
  Hom x y := Shrink.{u} (x.as ⟶ y.as)
  id x := equivShrink _ (𝟙 _)
  comp f g := equivShrink _ ((equivShrink _).symm f ≫ (equivShrink _).symm g)
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by simp

noncomputable def hsR : HS O ⥤ O where
  obj x := x.as
  map f := (equivShrink _).symm f
  map_id x := (equivShrink _).symm_apply_apply _
  map_comp f g := (equivShrink _).symm_apply_apply _

noncomputable def hsS : O ⥤ HS O where
  obj x := ⟨x⟩
  map f := equivShrink _ f
  map_id x := rfl
  map_comp f g := by
    change _ = equivShrink _ ((equivShrink _).symm (equivShrink _ f) ≫ (equivShrink _).symm (equivShrink _ g))
    simp

lemma hsRS : hsR O ⋙ hsS O = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => by
    exact ((equivShrink _).apply_symm_apply f).trans (by simp : f = eqToHom rfl ≫ f ≫ eqToHom rfl))

lemma hsSR : hsS O ⋙ hsR O = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => by
    exact ((equivShrink _).symm_apply_apply f).trans (by simp : f = eqToHom rfl ≫ f ≫ eqToHom rfl))

instance : (hsR O).Faithful := ⟨fun h => (equivShrink _).symm.injective h⟩
instance : (hsR O).Full := ⟨fun f => ⟨equivShrink _ f, (equivShrink _).symm_apply_apply _⟩⟩
instance : (hsR O).EssSurj := ⟨fun x => ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩
instance : (hsR O).IsEquivalence where
end HS

section CMs
variable {C0 : Type (u + 1)} [Category.{u} C0] (P : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{u, u + 1})

abbrev Fi (Z : C0) : Type (u + 1) := P.obj (.mk (op Z))

abbrev pb {Z' Z : C0} (g : Z' ⟶ Z) : Fi P Z ⥤ Fi P Z' := (P.map g.op.toLoc).toFunctor

/-- `(g ≫ f)^* M ≅ g^* f^* M` -/
def cI {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (k : Z' ⟶ X) (h : g ≫ f = k) (M : Fi P X) :
    (pb P k).obj M ≅ (pb P g).obj ((pb P f).obj M) :=
  (Cat.Hom.toNatIso (P.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc (by subst h; rfl))).app M

def iI (X : C0) (M : Fi P X) : (pb P (𝟙 X)).obj M ≅ M :=
  (Cat.Hom.toNatIso (P.mapId (.mk (op X)))).app M

variable {P}

lemma cI_nat {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (k : Z' ⟶ X) (h : g ≫ f = k) {M N : Fi P X}
    (a : M ⟶ N) : (pb P k).map a ≫ (cI P g f k h N).hom =
      (cI P g f k h M).hom ≫ (pb P g).map ((pb P f).map a) :=
  (Cat.Hom.toNatIso (P.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc (by subst h; rfl))).hom.naturality a

lemma cI_nat' {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (k : Z' ⟶ X) (h : g ≫ f = k) {M N : Fi P X}
    (a : M ⟶ N) : (pb P g).map ((pb P f).map a) ≫ (cI P g f k h N).inv =
      (cI P g f k h M).inv ≫ (pb P k).map a :=
  (Cat.Hom.toNatIso (P.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc (by subst h; rfl))).inv.naturality a

lemma iI_nat {X : C0} {M N : Fi P X} (a : M ⟶ N) :
    (pb P (𝟙 X)).map a ≫ (iI P X N).hom = (iI P X M).hom ≫ a :=
  (Cat.Hom.toNatIso (P.mapId (.mk (op X)))).hom.naturality a

lemma cI_assoc {Z'' Z' Z X : C0} (g' : Z'' ⟶ Z') (g : Z' ⟶ Z) (f : Z ⟶ X) (gf : Z' ⟶ X) (g'g : Z'' ⟶ Z)
    (k : Z'' ⟶ X) (h1 : g ≫ f = gf) (h2 : g' ≫ g = g'g) (h3 : g' ≫ gf = k) (h4 : g'g ≫ f = k)
    (M : Fi P X) :
    (cI P g' gf k h3 M).hom ≫ (pb P g').map (cI P g f gf h1 M).hom =
      (cI P g'g f k h4 M).hom ≫ (cI P g' g g'g h2 ((pb P f).obj M)).hom :=
  P.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app f.op.toLoc g.op.toLoc g'.op.toLoc gf.op.toLoc
    g'g.op.toLoc k.op.toLoc (by subst h1; rfl) (by subst h2; rfl) (by subst h3; rfl) M

lemma cI_id_left {Z X : C0} (f : Z ⟶ X) (M : Fi P X) :
    (cI P (𝟙 Z) f f (Category.id_comp f) M).hom ≫ (iI P Z ((pb P f).obj M)).hom = 𝟙 _ := by
  have h := congrArg (fun t => t.toNatTrans.app M) (P.mapComp'_comp_id_hom f.op.toLoc)
  have h2 : (cI P (𝟙 Z) f f (Category.id_comp f) M).hom = (iI P Z ((pb P f).obj M)).inv :=
    h.trans (by simp [iI])
  rw [h2, Iso.inv_hom_id]

lemma cI_id_right {Z X : C0} (f : Z ⟶ X) (M : Fi P X) :
    (cI P f (𝟙 X) f (Category.comp_id f) M).hom ≫ (pb P f).map (iI P X M).hom = 𝟙 _ := by
  have h := congrArg (fun t => t.toNatTrans.app M) (P.mapComp'_id_comp_hom f.op.toLoc)
  have h2 : (cI P f (𝟙 X) f (Category.comp_id f) M).hom = (pb P f).map (iI P X M).inv :=
    h.trans (by simp [iI]; rfl)
  rw [h2, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

lemma equiv_id_faith (Z : C0) {M N : Fi P Z} {a b : M ⟶ N} (h : (pb P (𝟙 Z)).map a = (pb P (𝟙 Z)).map b) :
    a = b := by
  have h1 := iI_nat (P := P) a
  rw [h, iI_nat] at h1
  exact ((cancel_epi _).1 h1).symm

/-- the 2-truncated functor of points of a simplicial object -/
structure Tr (C0 : Type (u + 1)) [Category.{u} C0] where
  A : C0 → Type u
  B : C0 → Type u
  T : C0 → Type u
  r {Z' Z : C0} (g : Z' ⟶ Z) : A Z → A Z'
  rb {Z' Z : C0} (g : Z' ⟶ Z) : B Z → B Z'
  d0 {Z : C0} : B Z → A Z
  d1 {Z : C0} : B Z → A Z
  e01 {Z : C0} : T Z → B Z
  e12 {Z : C0} : T Z → B Z
  e02 {Z : C0} : T Z → B Z
  tg : Type (u + 1)

structure TrH (S T : Tr C0) where
  fA {Z : C0} : S.A Z → T.A Z
  fB {Z : C0} : S.B Z → T.B Z
  fT {Z : C0} : S.T Z → T.T Z
  ft : S.tg → T.tg
  hr {Z' Z : C0} (g : Z' ⟶ Z) (a : S.A Z) : T.r g (fA a) = fA (S.r g a)
  hb {Z' Z : C0} (g : Z' ⟶ Z) (a : S.B Z) : T.rb g (fB a) = fB (S.rb g a)
  h0 {Z : C0} (b : S.B Z) : T.d0 (fB b) = fA (S.d0 b)
  h1 {Z : C0} (b : S.B Z) : T.d1 (fB b) = fA (S.d1 b)
  h01 {Z : C0} (b : S.T Z) : T.e01 (fT b) = fB (S.e01 b)
  h12 {Z : C0} (b : S.T Z) : T.e12 (fT b) = fB (S.e12 b)
  h02 {Z : C0} (b : S.T Z) : T.e02 (fT b) = fB (S.e02 b)

lemma TrH.ext {S T : Tr C0} {f g : TrH S T} (h1 : @TrH.fA _ _ _ _ f = @TrH.fA _ _ _ _ g)
    (h2 : @TrH.fB _ _ _ _ f = @TrH.fB _ _ _ _ g) (h3 : @TrH.fT _ _ _ _ f = @TrH.fT _ _ _ _ g) (h4 : f.ft = g.ft) : f = g := by
  cases f; cases g; cases h1; cases h2; cases h3; cases h4; rfl

variable (P) (Qc : ∀ X : C0, Fi P X → Prop)

/-- cartesian modules -/
structure CM (T : Tr C0) where
  obj {Z : C0} (a : T.A Z) : Fi P Z
  qc {Z : C0} (a : T.A Z) : Qc Z (obj a)
  tag : T.tg → Prop
  pl {Z' Z : C0} (g : Z' ⟶ Z) (a : T.A Z) (a' : T.A Z') (h : T.r g a = a') : (pb P g).obj (obj a) ≅ obj a'
  pl_comp {Z'' Z' Z : C0} (g' : Z'' ⟶ Z') (g : Z' ⟶ Z) (k : Z'' ⟶ Z) (hk : g' ≫ g = k) (a a' a'')
    (h : T.r g a = a') (h' : T.r g' a' = a'') (h'' : T.r k a = a'') :
    (cI P g' g k hk (obj a)).hom ≫ (pb P g').map (pl g a a' h).hom ≫ (pl g' a' a'' h').hom =
      (pl k a a'' h'').hom
  th {Z : C0} (b : T.B Z) (a0 a1 : T.A Z) (h1 : T.d1 b = a0) (h0 : T.d0 b = a1) : obj a1 ⟶ obj a0
  th_iso {Z : C0} (b : T.B Z) (a0 a1 : T.A Z) (h1 : T.d1 b = a0) (h0 : T.d0 b = a1) :
    IsIso (th b a0 a1 h1 h0)
  th_nat {Z' Z : C0} (g : Z' ⟶ Z) (b : T.B Z) (b' : T.B Z') (hb : T.rb g b = b')
    (a0 a1 : T.A Z) (a0' a1' : T.A Z')
    (h1 : T.d1 b = a0) (h0 : T.d0 b = a1) (h1' : T.d1 b' = a0') (h0' : T.d0 b' = a1')
    (k0 : T.r g a0 = a0') (k1 : T.r g a1 = a1') :
    (pb P g).map (th b a0 a1 h1 h0) ≫ (pl g a0 a0' k0).hom = (pl g a1 a1' k1).hom ≫ th b' a0' a1' h1' h0'
  th_comp {Z : C0} (t : T.T Z) (b01 b12 b02 : T.B Z) (a0 a1 a2 : T.A Z) (k01 : T.e01 t = b01)
    (k12 : T.e12 t = b12) (k02 : T.e02 t = b02) (h1 : T.d1 b01 = a0) (h2 : T.d0 b01 = a1)
    (h3 : T.d1 b12 = a1) (h4 : T.d0 b12 = a2) (h5 : T.d1 b02 = a0) (h6 : T.d0 b02 = a2) :
    th b02 a0 a2 h5 h6 = th b12 a1 a2 h3 h4 ≫ th b01 a0 a1 h1 h2

instance {T : Tr C0} (M : CM P Qc T) {Z : C0} (b : T.B Z) (a0 a1 : T.A Z) (h1 : T.d1 b = a0) (h0 : T.d0 b = a1) :
    IsIso (M.th b a0 a1 h1 h0) := M.th_iso b a0 a1 h1 h0

namespace CM
variable {P Qc} {S T : Tr C0}

structure Hom (M N : CM P Qc T) where
  φ {Z : C0} (a : T.A Z) : M.obj a ⟶ N.obj a
  hp {Z' Z : C0} (g : Z' ⟶ Z) (a : T.A Z) (a' : T.A Z') (h : T.r g a = a') :
    (pb P g).map (φ a) ≫ (N.pl g a a' h).hom = (M.pl g a a' h).hom ≫ φ a'
  ht {Z : C0} (b : T.B Z) (a0 a1 : T.A Z) (h1 : T.d1 b = a0) (h0 : T.d0 b = a1) :
    φ a1 ≫ N.th b a0 a1 h1 h0 = M.th b a0 a1 h1 h0 ≫ φ a0

lemma Hom.ext {M N : CM P Qc T} {f g : Hom M N} (h : @Hom.φ _ _ _ _ _ _ _ f = @Hom.φ _ _ _ _ _ _ _ g) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (CM P Qc T) where
  Hom := Hom
  id M := ⟨fun a => 𝟙 _, by intros; simp, by intros; simp⟩
  comp f g := ⟨fun a => f.φ a ≫ g.φ a, by
    intro Z' Z k a a' h
    rw [Functor.map_comp, Category.assoc, g.hp, ← Category.assoc, f.hp, Category.assoc], by
    intro Z b a0 a1 h1 h0
    rw [Category.assoc, g.ht, ← Category.assoc, f.ht, Category.assoc]⟩
  id_comp f := by apply Hom.ext; funext Z a; exact Category.id_comp _
  comp_id f := by apply Hom.ext; funext Z a; exact Category.comp_id _
  assoc f g h := by apply Hom.ext; funext Z a; exact Category.assoc _ _ _

@[simp] lemma id_φ (M : CM P Qc T) {Z : C0} (a : T.A Z) : Hom.φ (𝟙 M) a = 𝟙 _ := rfl
@[simp] lemma comp_φ {M N L : CM P Qc T} (f : M ⟶ N) (g : N ⟶ L) {Z : C0} (a : T.A Z) :
  (f ≫ g).φ a = f.φ a ≫ g.φ a := rfl
lemma hom_ext {M N : CM P Qc T} {f g : M ⟶ N} (h : ∀ Z (a : T.A Z), f.φ a = g.φ a) : f = g := by
  apply Hom.ext; funext Z a; exact h Z a

def isoMk {M N : CM P Qc T} (e : ∀ {Z : C0} (a : T.A Z), M.obj a ≅ N.obj a)
    (hp : ∀ {Z' Z : C0} (g : Z' ⟶ Z) (a : T.A Z) (a' : T.A Z') (h : T.r g a = a'),
      (pb P g).map (e a).hom ≫ (N.pl g a a' h).hom = (M.pl g a a' h).hom ≫ (e a').hom)
    (ht : ∀ {Z : C0} (b : T.B Z) (a0 a1 : T.A Z) (h1 : T.d1 b = a0) (h0 : T.d0 b = a1),
      (e a1).hom ≫ N.th b a0 a1 h1 h0 = M.th b a0 a1 h1 h0 ≫ (e a0).hom) : M ≅ N where
  hom := ⟨fun a => (e a).hom, hp, ht⟩
  inv := ⟨fun a => (e a).inv, by
    intro Z' Z g a a' h
    rw [← cancel_epi ((pb P g).map (e a).hom), ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, hp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id], by
    intro Z b a0 a1 h1 h0
    rw [← cancel_epi (e a1).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ht, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]⟩
  hom_inv_id := hom_ext (fun Z a => (e a).hom_inv_id)
  inv_hom_id := hom_ext (fun Z a => (e a).inv_hom_id)

/-- reindexing -/
def re (f : TrH S T) : CM P Qc T ⥤ CM P Qc S where
  obj M :=
    { obj a := M.obj (f.fA a)
      qc a := M.qc _
      tag x := M.tag (f.ft x)
      pl g a a' h := M.pl g _ _ (by rw [f.hr, h])
      pl_comp g' g k hk a a' a'' h h' h'' := M.pl_comp g' g k hk _ _ _ _ _ _
      th b a0 a1 h1 h0 := M.th (f.fB b) _ _ (by rw [f.h1, h1]) (by rw [f.h0, h0])
      th_iso b a0 a1 h1 h0 := M.th_iso _ _ _ _ _
      th_nat g b b' hb a0 a1 a0' a1' h1 h0 h1' h0' k0 k1 := M.th_nat g _ _ (by rw [f.hb, hb]) _ _ _ _ _ _ _ _ _ _
      th_comp t b01 b12 b02 a0 a1 a2 k01 k12 k02 h1 h2 h3 h4 h5 h6 := M.th_comp (f.fT t) _ _ _ _ _ _
        (by rw [f.h01, k01]) (by rw [f.h12, k12]) (by rw [f.h02, k02]) _ _ _ _ _ _ }
  map φ := ⟨fun a => φ.φ _, fun g a a' h => φ.hp _ _ _ _, fun b a0 a1 h1 h0 => φ.ht _ _ _ _ _⟩

/-- `pl` along the identity -/
lemma pl_id (M : CM P Qc T) {Z : C0} (a a' : T.A Z) (h : T.r (𝟙 Z) a = a') (h' : a = a') :
    (M.pl (𝟙 Z) a a' h).hom = (iI P Z (M.obj a)).hom ≫ eqToHom (by rw [h']) := by
  subst h'
  have h1 := M.pl_comp (𝟙 Z) (𝟙 Z) (𝟙 Z) (Category.comp_id _) a a a h h h
  rw [← Category.assoc] at h1
  have h2 := (cancel_mono (M.pl (𝟙 Z) a a h).hom).1 (h1.trans (Category.id_comp _).symm)
  have h3 := cI_id_right (P := P) (𝟙 Z) (M.obj a)
  have h4 := h2.trans h3.symm
  have h5 := (cancel_epi _).1 h4
  rw [eqToHom_refl, Category.comp_id]
  exact equiv_id_faith Z h5

end CM

def TrH.id (T : Tr C0) : TrH T T := ⟨fun a => a, fun a => a, fun a => a, fun a => a, fun _ _ => rfl,
  fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def TrH.comp {S T U : Tr C0} (f : TrH S T) (g : TrH T U) : TrH S U where
  fA a := g.fA (f.fA a)
  fB a := g.fB (f.fB a)
  fT a := g.fT (f.fT a)
  ft a := g.ft (f.ft a)
  hr _ _ := by rw [g.hr, f.hr]
  hb _ _ := by rw [g.hb, f.hb]
  h0 _ := by rw [g.h0, f.h0]
  h1 _ := by rw [g.h1, f.h1]
  h01 _ := by rw [g.h01, f.h01]
  h12 _ := by rw [g.h12, f.h12]
  h02 _ := by rw [g.h02, f.h02]

lemma re_id (T : Tr C0) : CM.re (P := P) (Qc := Qc) (TrH.id T) = 𝟭 _ := rfl
lemma re_comp {S T U : Tr C0} (f : TrH S T) (g : TrH T U) :
    CM.re (P := P) (Qc := Qc) (f.comp g) = CM.re g ⋙ CM.re f := rfl

def tr (X : SimplicialObject C0) : Tr C0 where
  A Z := Z ⟶ X.obj (op (.mk 0))
  B Z := Z ⟶ X.obj (op (.mk 1))
  T Z := Z ⟶ X.obj (op (.mk 2))
  r g a := g ≫ a
  rb g a := g ≫ a
  d0 b := b ≫ X.δ 0
  d1 b := b ≫ X.δ 1
  e01 b := b ≫ X.δ 2
  e12 b := b ≫ X.δ 0
  e02 b := b ≫ X.δ 1
  tg := (Y : SimplicialObject C0) × (Y ⟶ X)

def trf {X Y : SimplicialObject C0} (f : X ⟶ Y) : TrH (tr X) (tr Y) where
  fA a := a ≫ f.app _
  fB a := a ≫ f.app _
  fT a := a ≫ f.app _
  ft x := ⟨x.1, x.2 ≫ f⟩
  hr _ _ := (Category.assoc _ _ _).symm
  hb _ _ := (Category.assoc _ _ _).symm
  h0 b := (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (SimplicialObject.δ_naturality f 0).symm).trans (Category.assoc _ _ _).symm)
  h1 b := (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (SimplicialObject.δ_naturality f 1).symm).trans (Category.assoc _ _ _).symm)
  h01 b := (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (SimplicialObject.δ_naturality f 2).symm).trans (Category.assoc _ _ _).symm)
  h12 b := (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (SimplicialObject.δ_naturality f 0).symm).trans (Category.assoc _ _ _).symm)
  h02 b := (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (SimplicialObject.δ_naturality f 1).symm).trans (Category.assoc _ _ _).symm)

lemma trf_id (X : SimplicialObject C0) : trf (𝟙 X) = TrH.id (tr X) := by
  apply TrH.ext
  · funext Z a; exact Category.comp_id _
  · funext Z a; exact Category.comp_id _
  · funext Z a; exact Category.comp_id _
  · funext x; exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

lemma trf_comp {X Y Z : SimplicialObject C0} (f : X ⟶ Y) (g : Y ⟶ Z) :
    trf (f ≫ g) = (trf f).comp (trf g) := by
  apply TrH.ext
  · funext Z a; exact (Category.assoc _ _ _).symm
  · funext Z a; exact (Category.assoc _ _ _).symm
  · funext Z a; exact (Category.assoc _ _ _).symm
  · funext x; exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

lemma CM.ext_univ {X : SimplicialObject C0} {M N : CM P Qc (tr X)} {f g : M ⟶ N}
    (h : f.φ (𝟙 (X.obj (op (.mk 0)))) = g.φ (𝟙 (X.obj (op (.mk 0))))) : f = g := by
  apply CM.hom_ext
  intro Z a
  have h1 := f.hp a (𝟙 _) a (Category.comp_id a)
  have h2 := g.hp a (𝟙 _) a (Category.comp_id a)
  rw [h, h2] at h1
  exact ((cancel_epi _).1 h1).symm

instance (X : SimplicialObject C0) : LocallySmall.{u} (CM P Qc (tr X)) := ⟨fun M N =>
  small_of_injective (β := M.obj (𝟙 (X.obj (op (.mk 0)))) ⟶ N.obj (𝟙 (X.obj (op (.mk 0)))))
    (f := fun f => f.φ (𝟙 _)) (fun _ _ h => CM.ext_univ _ _ h)⟩

/-- the strict functor of cartesian modules -/
noncomputable def FC : (SimplicialObject C0)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj X := Cat.of (HS (CM P Qc (tr X.unop)))
  map f := (hsR _ ⋙ CM.re (trf f.unop) ⋙ hsS _).toCatHom
  map_id X := by
    apply Cat.ext
    change hsR _ ⋙ CM.re (trf (𝟙 X.unop)) ⋙ hsS _ = 𝟭 _
    rw [trf_id]
    exact hsRS _
  map_comp {X Y Z} f g := by
    apply Cat.ext
    change hsR _ ⋙ CM.re (trf (g.unop ≫ f.unop)) ⋙ hsS _ =
      (hsR _ ⋙ CM.re (trf f.unop) ⋙ hsS _) ⋙ hsR _ ⋙ CM.re (trf g.unop) ⋙ hsS _
    rw [trf_comp]
    calc _ = hsR _ ⋙ CM.re (trf f.unop) ⋙ 𝟭 _ ⋙ CM.re (trf g.unop) ⋙ hsS _ := rfl
      _ = _ := by rw [← hsSR]; rfl

def CM.withTag {T : Tr C0} (M : CM P Qc T) (t : T.tg → Prop) : CM P Qc T := { M with tag := t }

lemma FC_faith (hne : ∀ X : SimplicialObject C0, Nonempty (CM P Qc (tr X)))
    (X Y : SimplicialObject C0) (f g : X ⟶ Y)
    (h : ∀ N, ((FC P Qc).map f.op).toFunctor.obj N = ((FC P Qc).map g.op).toFunctor.obj N) : f = g := by
  obtain ⟨M⟩ := hne Y
  have h1 := h ⟨M.withTag P Qc (fun x => x = ⟨X, f⟩)⟩
  have h2 := congrArg (fun N : HS (CM P Qc (tr X)) => N.as.tag ⟨X, 𝟙 X⟩) h1
  have h3 : ((⟨X, 𝟙 X ≫ f⟩ : (Z : SimplicialObject C0) × (Z ⟶ Y)) = ⟨X, f⟩) =
    ((⟨X, 𝟙 X ≫ g⟩ : (Z : SimplicialObject C0) × (Z ⟶ Y)) = ⟨X, f⟩) := h2
  rw [Category.id_comp, Category.id_comp] at h3
  have h4 := h3.mp rfl
  exact (eq_of_heq (Sigma.mk.inj h4).2).symm


/-! ### morphisms and objects from generators -/
lemma asq {A B C C' D : C0} (b : A ⟶ B) (t : B ⟶ C) (p : C ⟶ D) (d : B ⟶ C') (s : C' ⟶ D)
    (h : t ≫ p = d ≫ s) : (b ≫ t) ≫ p = (b ≫ d) ≫ s := by rw [Category.assoc, h, Category.assoc]

lemma asid {A B C : C0} (a : A ⟶ B) (s : B ⟶ C) (u : C ⟶ B) (h : s ≫ u = 𝟙 _) : (a ≫ s) ≫ u = a := by
  rw [Category.assoc, h, Category.comp_id]

namespace CM
variable {P Qc} {X : SimplicialObject C0}

/-- the pull back of a map along a generator -/
def ext0 {M N : CM P Qc (tr X)} {U : C0} (u : U ⟶ X.obj (op (.mk 0)))
    (φ : M.obj (T := tr X) u ⟶ N.obj (T := tr X) u) {Z : C0} (g : Z ⟶ U)
    (a : Z ⟶ X.obj (op (.mk 0))) (h : g ≫ u = a) : M.obj (T := tr X) a ⟶ N.obj (T := tr X) a :=
  (M.pl (T := tr X) g u a h).inv ≫ (pb P g).map φ ≫ (N.pl (T := tr X) g u a h).hom

lemma ext0_comp {M N : CM P Qc (tr X)} {U : C0} (u : U ⟶ X.obj (op (.mk 0)))
    (φ : M.obj (T := tr X) u ⟶ N.obj (T := tr X) u) {Z Z' : C0} (g : Z ⟶ U)
    (a : Z ⟶ X.obj (op (.mk 0))) (h : g ≫ u = a) (g' : Z' ⟶ Z) (k : Z' ⟶ U) (hk : g' ≫ g = k)
    (a' : Z' ⟶ X.obj (op (.mk 0))) (h' : g' ≫ a = a') (h'' : k ≫ u = a') :
    (pb P g').map (ext0 u φ g a h) ≫ (N.pl (T := tr X) g' a a' h').hom =
      (M.pl (T := tr X) g' a a' h').hom ≫ ext0 u φ k a' h'' := by
  have e1 := M.pl_comp (T := tr X) g' g k hk u a a' h h' h''
  have e2 := N.pl_comp (T := tr X) g' g k hk u a a' h h' h''
  have e3 := cI_nat (P := P) g' g k hk φ
  have e4 : (M.pl (T := tr X) g' a a' h').hom ≫ (M.pl (T := tr X) k u a' h'').inv =
      (pb P g').map (M.pl (T := tr X) g u a h).inv ≫ (cI P g' g k hk _).inv := by
    rw [Iso.comp_inv_eq, ← e1, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  unfold ext0
  rw [reassoc_of% e4, ← e2, reassoc_of% e3, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- a morphism from its value on a generator -/
def homMk {M N : CM P Qc (tr X)} {U W : C0} (u : U ⟶ X.obj (op (.mk 0))) (s : X.obj (op (.mk 0)) ⟶ U)
    (su : s ≫ u = 𝟙 _) (w : W ⟶ X.obj (op (.mk 1))) (t : X.obj (op (.mk 1)) ⟶ W) (tw : t ≫ w = 𝟙 _)
    (φ : M.obj (T := tr X) u ⟶ N.obj (T := tr X) u)
    (h : ext0 u φ ((w ≫ X.δ 0) ≫ s) (w ≫ X.δ 0) (by rw [Category.assoc, su, Category.comp_id]) ≫
        N.th (T := tr X) w (w ≫ X.δ 1) (w ≫ X.δ 0) rfl rfl =
      M.th (T := tr X) w (w ≫ X.δ 1) (w ≫ X.δ 0) rfl rfl ≫
        ext0 u φ ((w ≫ X.δ 1) ≫ s) (w ≫ X.δ 1) (by rw [Category.assoc, su, Category.comp_id])) :
    M ⟶ N where
  φ {Z} a := ext0 u φ (a ≫ s) a (asid (C0 := C0) a s u su)
  hp {Z' Z} g a a' h := ext0_comp u φ _ _ _ g _ (by subst h; exact (Category.assoc _ _ _).symm) _ _ _
  ht {Z} b a0 a1 h1 h0 := by
    subst h1 h0
    have hb : (b ≫ t) ≫ w = b := asid (C0 := C0) b t w tw
    have k0 : (b ≫ t) ≫ w ≫ X.δ 0 = b ≫ X.δ 0 := by rw [← Category.assoc, hb]
    have k1 : (b ≫ t) ≫ w ≫ X.δ 1 = b ≫ X.δ 1 := by rw [← Category.assoc, hb]
    have n1 := N.th_nat (T := tr X) (b ≫ t) w b hb _ _ _ _ rfl rfl rfl rfl k1 k0
    have m1 := M.th_nat (T := tr X) (b ≫ t) w b hb _ _ _ _ rfl rfl rfl rfl k1 k0
    have c0 := ext0_comp u φ ((w ≫ X.δ 0) ≫ s) (w ≫ X.δ 0) (by rw [Category.assoc, su, Category.comp_id])
      (b ≫ t) ((b ≫ X.δ 0) ≫ s) (by rw [← k0]; simp only [Category.assoc]) (b ≫ X.δ 0) k0
      (by rw [Category.assoc, su, Category.comp_id])
    have c1 := ext0_comp u φ ((w ≫ X.δ 1) ≫ s) (w ≫ X.δ 1) (by rw [Category.assoc, su, Category.comp_id])
      (b ≫ t) ((b ≫ X.δ 1) ≫ s) (by rw [← k1]; simp only [Category.assoc]) (b ≫ X.δ 1) k1
      (by rw [Category.assoc, su, Category.comp_id])
    have h2 := congrArg (pb P (b ≫ t)).map h
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h2
    refine (cancel_epi (M.pl (T := tr X) (b ≫ t) _ _ k0).hom).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) c0.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n1.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) c1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) m1).trans ?_)
    exact Category.assoc _ _ _

lemma homMk_φ {M N : CM P Qc (tr X)} {U W : C0} (u : U ⟶ X.obj (op (.mk 0))) (s : X.obj (op (.mk 0)) ⟶ U)
    (su : s ≫ u = 𝟙 _) (us : u ≫ s = 𝟙 _) (w : W ⟶ X.obj (op (.mk 1))) (t : X.obj (op (.mk 1)) ⟶ W)
    (tw : t ≫ w = 𝟙 _) (φ : M.obj (T := tr X) u ⟶ N.obj (T := tr X) u) (h) :
    (homMk u s su w t tw φ h).φ (T := tr X) u = φ := by
  change ext0 u φ (u ≫ s) u _ = φ
  have : ∀ (g : U ⟶ U) (hg : g = 𝟙 _) (h : g ≫ u = u), ext0 u φ g u h = φ := by
    intro g hg h
    subst hg
    unfold ext0
    have e1 := pl_id M (T := tr X) u u h rfl
    have e2 := pl_id N (T := tr X) u u h rfl
    rw [Iso.inv_comp_eq, e1, e2]
    simp only [eqToHom_refl, Category.comp_id]
    exact iI_nat φ
  exact this _ us _

lemma ext_gen {M N : CM P Qc (tr X)} {U : C0} (u : U ⟶ X.obj (op (.mk 0))) (s : X.obj (op (.mk 0)) ⟶ U)
    (su : s ≫ u = 𝟙 _) {f g : M ⟶ N} (h : f.φ (T := tr X) u = g.φ (T := tr X) u) : f = g := by
  apply CM.hom_ext
  intro Z a
  have ha : (a ≫ s) ≫ u = a := asid (C0 := C0) a s u su
  have h1 := f.hp (T := tr X) (a ≫ s) u a ha
  have h2 := g.hp (T := tr X) (a ≫ s) u a ha
  rw [h, h2] at h1
  exact ((cancel_epi _).1 h1).symm

end CM

/-- `pullHom` for the fibres -/
def pH {U W Z : C0} {N : Fi P U} {p q : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N) (g : Z ⟶ W)
    (p' q' : Z ⟶ U) (hp : g ≫ p = p') (hq : g ≫ q = q') : (pb P p').obj N ⟶ (pb P q').obj N :=
  (cI P g p p' hp N).hom ≫ (pb P g).map θ ≫ (cI P g q q' hq N).inv

instance pH_iso {U W Z : C0} {N : Fi P U} {p q : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N) [IsIso θ]
    (g : Z ⟶ W) (p' q' : Z ⟶ U) (hp : g ≫ p = p') (hq : g ≫ q = q') : IsIso (pH P θ g p' q' hp hq) := by
  unfold pH; infer_instance

lemma pH_pH {U W Z Z' : C0} {N : Fi P U} {p q : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N) (g : Z ⟶ W)
    (p' q' : Z ⟶ U) (hp : g ≫ p = p') (hq : g ≫ q = q') (g' : Z' ⟶ Z) (k : Z' ⟶ W) (hk : g' ≫ g = k)
    (p'' q'' : Z' ⟶ U) (hp' : g' ≫ p' = p'') (hq' : g' ≫ q' = q'') (hp'' : k ≫ p = p'') (hq'' : k ≫ q = q'') :
    pH P (pH P θ g p' q' hp hq) g' p'' q'' hp' hq' = pH P θ k p'' q'' hp'' hq'' := by
  have a1 := cI_assoc (P := P) g' g p p' k p'' hp hk hp' hp'' N
  have a2 := cI_assoc (P := P) g' g q q' k q'' hq hk hq' hq'' N
  have a3 := cI_nat (P := P) g' g k hk θ
  have a4 : (pb P g').map (cI P g q q' hq N).inv ≫ (cI P g' q' q'' hq' N).inv =
      (cI P g' g k hk _).inv ≫ (cI P k q q'' hq'' N).inv := by
    rw [← cancel_epi (cI P g' g k hk _).hom, Iso.hom_inv_id_assoc, ← cancel_epi (cI P k q q'' hq'' N).hom,
      Iso.hom_inv_id, ← reassoc_of% a2, ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  unfold pH
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, a4,
    reassoc_of% a1, ← reassoc_of% a3, Iso.hom_inv_id_assoc]

lemma pH_comp {U W Z : C0} {N : Fi P U} {p q r : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N)
    (θ' : (pb P q).obj N ⟶ (pb P r).obj N) (g : Z ⟶ W)
    (p' q' r' : Z ⟶ U) (hp : g ≫ p = p') (hq : g ≫ q = q') (hr : g ≫ r = r') :
    pH P (θ ≫ θ') g p' r' hp hr = pH P θ g p' q' hp hq ≫ pH P θ' g q' r' hq hr := by
  unfold pH; simp

/-- an object from a descent datum -/
def CM.mk' (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (X : SimplicialObject C0) {U W V : C0} (s : X.obj (op (.mk 0)) ⟶ U) (t : X.obj (op (.mk 1)) ⟶ W)
    (q : X.obj (op (.mk 2)) ⟶ V) (p0 p1 : W ⟶ U) (c01 c12 c02 : V ⟶ W)
    (h0 : t ≫ p0 = X.δ 0 ≫ s) (h1 : t ≫ p1 = X.δ 1 ≫ s)
    (h01 : q ≫ c01 = X.δ 2 ≫ t) (h12 : q ≫ c12 = X.δ 0 ≫ t) (h02 : q ≫ c02 = X.δ 1 ≫ t)
    (N : Fi P U) (hN : Qc U N) (θ : (pb P p0).obj N ⟶ (pb P p1).obj N) [IsIso θ]
    (v0 v1 v2 : V ⟶ U) (k1 : c02 ≫ p0 = v2) (k2 : c02 ≫ p1 = v0) (k3 : c12 ≫ p0 = v2) (k4 : c12 ≫ p1 = v1)
    (k5 : c01 ≫ p0 = v1) (k6 : c01 ≫ p1 = v0)
    (hc : pH P θ c02 v2 v0 k1 k2 = pH P θ c12 v2 v1 k3 k4 ≫ pH P θ c01 v1 v0 k5 k6) : CM P Qc (tr X) where
  obj {Z} a := (pb P (CategoryStruct.comp (obj := C0) (X := Z) a s)).obj N
  qc _ := hQc _ _ hN
  tag _ := False
  pl {Z' Z} g a a' h := (cI P g _ _ (by rw [← h]; exact (Category.assoc _ _ _).symm) N).symm
  pl_comp g' g k hk a a' a'' h h' h'' := by
    have a1 := cI_assoc (P := P) g' g (CategoryStruct.comp (obj := C0) a s) (CategoryStruct.comp (obj := C0) a' s)
      k (CategoryStruct.comp (obj := C0) a'' s) (by rw [← h]; exact (Category.assoc _ _ _).symm) hk
      (by rw [← h']; exact (Category.assoc _ _ _).symm) (by rw [← h'']; exact (Category.assoc _ _ _).symm) N
    simp only [Iso.symm_hom]
    rw [← cancel_epi (cI P k (CategoryStruct.comp (obj := C0) a s) (CategoryStruct.comp (obj := C0) a'' s)
      (by rw [← h'']; exact (Category.assoc _ _ _).symm) N).hom, ← reassoc_of% a1,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Iso.hom_inv_id]
  th {Z} b a0 a1 e1 e0 := pH P θ (CategoryStruct.comp (obj := C0) (X := Z) b t) _ _
    (by rw [← e0]; change (b ≫ t) ≫ p0 = (b ≫ X.δ 0) ≫ s; exact asq _ _ _ _ _ h0)
    (by rw [← e1]; change (b ≫ t) ≫ p1 = (b ≫ X.δ 1) ≫ s; exact asq _ _ _ _ _ h1)
  th_iso b a0 a1 e1 e0 := pH_iso _ _ _ _ _ _ _
  th_nat {Z' Z} g b b' hb a0 a1 a0' a1' e1 e0 e1' e0' r0 r1 := by
    have := pH_pH P θ (CategoryStruct.comp (obj := C0) (X := Z) b t) (CategoryStruct.comp (obj := C0) a1 s)
      (CategoryStruct.comp (obj := C0) a0 s)
      (by rw [← e0]; change (b ≫ t) ≫ p0 = (b ≫ X.δ 0) ≫ s; exact asq _ _ _ _ _ h0)
      (by rw [← e1]; change (b ≫ t) ≫ p1 = (b ≫ X.δ 1) ≫ s; exact asq _ _ _ _ _ h1)
      g (CategoryStruct.comp (obj := C0) b' t) (by rw [← hb]; exact (Category.assoc _ _ _).symm)
      (CategoryStruct.comp (obj := C0) a1' s) (CategoryStruct.comp (obj := C0) a0' s)
      (by rw [← r1]; exact (Category.assoc _ _ _).symm) (by rw [← r0]; exact (Category.assoc _ _ _).symm)
      (by rw [← e0']; change (b' ≫ t) ≫ p0 = (b' ≫ X.δ 0) ≫ s; exact asq _ _ _ _ _ h0)
      (by rw [← e1']; change (b' ≫ t) ≫ p1 = (b' ≫ X.δ 1) ≫ s; exact asq _ _ _ _ _ h1)
    simp only [Iso.symm_hom]
    rw [Iso.eq_inv_comp, ← this]
    conv_rhs => unfold pH
    rfl
  th_comp {Z} t' b01 b12 b02 a0 a1 a2 e01 e12 e02 l1 l2 l3 l4 l5 l6 := by
    subst e01 e12 e02 l1 l2 l4
    have m01 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ c01 = (t' ≫ X.δ 2) ≫ t := asq (C0 := C0) _ _ _ _ _ h01
    have m12 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ c12 = (t' ≫ X.δ 0) ≫ t := asq (C0 := C0) _ _ _ _ _ h12
    have m02 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ c02 = (t' ≫ X.δ 1) ≫ t := asq (C0 := C0) _ _ _ _ _ h02
    have A0 : ∀ b : Z ⟶ X.obj (op (.mk 1)), (b ≫ t) ≫ p0 = (b ≫ X.δ 0) ≫ s := fun b => by
      rw [Category.assoc, h0, Category.assoc]
    have A1 : ∀ b : Z ⟶ X.obj (op (.mk 1)), (b ≫ t) ≫ p1 = (b ≫ X.δ 1) ≫ s := fun b => by
      rw [Category.assoc, h1, Category.assoc]
    have n0 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ v0 = ((t' ≫ X.δ 2) ≫ X.δ 1) ≫ s := by
      rw [← k6, ← Category.assoc, m01, A1]
    have n1 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ v1 = ((t' ≫ X.δ 2) ≫ X.δ 0) ≫ s := by
      rw [← k5, ← Category.assoc, m01, A0]
    have n2 : (CategoryStruct.comp (obj := C0) (X := Z) t' q) ≫ v2 = ((t' ≫ X.δ 0) ≫ X.δ 0) ≫ s := by
      rw [← k3, ← Category.assoc, m12, A0]
    have B := congrArg (fun z => pH P z (CategoryStruct.comp (obj := C0) (X := Z) t' q) _ _ n2 n0) hc
    rw [pH_comp P _ _ _ _ _ _ n2 n1 n0] at B
    rw [pH_pH P θ c02 _ _ _ _ _ _ m02 _ _ _ _ (by rw [← m02, Category.assoc, k1, n2]) (by rw [← m02, Category.assoc, k2, n0]),
      pH_pH P θ c12 _ _ _ _ _ _ m12 _ _ _ _ (by rw [← m12, Category.assoc, k3, n2]) (by rw [← m12, Category.assoc, k4, n1]),
      pH_pH P θ c01 _ _ _ _ _ _ m01 _ _ _ _ (by rw [← m01, Category.assoc, k5, n1]) (by rw [← m01, Category.assoc, k6, n0])] at B
    exact B


/-! ### constant simplicial objects -/
section const
variable {P Qc}

lemma CM.th_const {S : C0} (M : CM P Qc (tr ((SimplicialObject.const C0).obj S))) {Z : C0} (b : Z ⟶ S)
    (h1 h0) : M.th (T := tr ((SimplicialObject.const C0).obj S)) b b b h1 h0 = 𝟙 _ := by
  have e := M.th_comp (T := tr ((SimplicialObject.const C0).obj S)) b b b b b b b h1 h1 h1 h1 h0 h1 h0 h1 h0
  have i := M.th_iso (T := tr ((SimplicialObject.const C0).obj S)) b b b h1 h0
  exact ((cancel_epi _).1 ((Category.comp_id _).trans e)).symm

/-- evaluation at the identity -/
def evC (S : C0) : CM P Qc (tr ((SimplicialObject.const C0).obj S)) ⥤ Fi P S where
  obj M := M.obj (T := tr ((SimplicialObject.const C0).obj S)) (𝟙 S)
  map f := f.φ (T := tr ((SimplicialObject.const C0).obj S)) (𝟙 S)

instance (S : C0) : (evC (P := P) (Qc := Qc) S).Faithful :=
  ⟨fun {_ _ _ _} h => CM.ext_gen (X := (SimplicialObject.const C0).obj S) (𝟙 S) (𝟙 S) (Category.comp_id _) h⟩

lemma ht_const {S : C0} {M N : CM P Qc (tr ((SimplicialObject.const C0).obj S))}
    (φ : ∀ {Z : C0} (a : Z ⟶ S), M.obj (T := tr ((SimplicialObject.const C0).obj S)) a ⟶
      N.obj (T := tr ((SimplicialObject.const C0).obj S)) a) {Z : C0} (b a0 a1 : Z ⟶ S)
    (h1 : b ≫ 𝟙 S = a0) (h0 : b ≫ 𝟙 S = a1) :
    φ a1 ≫ N.th (T := tr ((SimplicialObject.const C0).obj S)) b a0 a1 h1 h0 =
      M.th (T := tr ((SimplicialObject.const C0).obj S)) b a0 a1 h1 h0 ≫ φ a0 := by
  obtain rfl : b = a0 := (Category.comp_id b).symm.trans h1
  obtain rfl : b = a1 := (Category.comp_id b).symm.trans h0
  exact (congrArg (φ b ≫ ·) (N.th_const b h1 h0)).trans (((Category.comp_id _).trans
    (Category.id_comp _).symm).trans (congrArg (· ≫ φ b) (M.th_const b h1 h0)).symm)

instance (S : C0) : (evC (P := P) (Qc := Qc) S).Full := ⟨fun {M N} φ => by
  have H := ht_const (M := M) (N := N) (fun {Z} a => CM.ext0 (X := (SimplicialObject.const C0).obj S) (𝟙 S) φ
    (a ≫ 𝟙 S) a (asid (C0 := C0) a (𝟙 S) (𝟙 S) (Category.comp_id _))) (𝟙 S) (𝟙 S ≫ 𝟙 S) (𝟙 S ≫ 𝟙 S) rfl rfl
  exact ⟨CM.homMk (X := (SimplicialObject.const C0).obj S) (𝟙 S) (𝟙 S) (Category.comp_id _) (𝟙 S) (𝟙 S)
    (Category.comp_id _) φ H, CM.homMk_φ (X := (SimplicialObject.const C0).obj S) (𝟙 S) (𝟙 S)
      (Category.comp_id _) (Category.comp_id _) (𝟙 S) (𝟙 S) (Category.comp_id _) φ H⟩⟩

lemma pH_id {U Z : C0} (N : Fi P U) (p : U ⟶ U) (g : Z ⟶ U) (p' : Z ⟶ U) (h h') :
    pH P (𝟙 ((pb P p).obj N)) g p' p' h h' = 𝟙 _ := by
  unfold pH; simp

/-- the constant object -/
def CM.cst (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (S : C0) (N : Fi P S) (hN : Qc S N) : CM P Qc (tr ((SimplicialObject.const C0).obj S)) :=
  CM.mk' P Qc hQc ((SimplicialObject.const C0).obj S) (U := S) (W := S) (V := S) (𝟙 S) (𝟙 S) (𝟙 S) (𝟙 S) (𝟙 S)
    (𝟙 S) (𝟙 S) (𝟙 S) rfl rfl rfl rfl rfl N hN (𝟙 _) (𝟙 S) (𝟙 S) (𝟙 S)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (by rw [pH_id]; exact (Category.comp_id _).symm)

lemma evC_essImage (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (hiso : ∀ (Z : C0) (M N : Fi P Z), (M ≅ N) → Qc Z M → Qc Z N)
    (S : C0) (N : Fi P S) : (evC (P := P) (Qc := Qc) S).essImage N ↔ Qc S N := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact hiso _ _ _ e (M.qc _)
  · intro hN
    refine ⟨CM.cst hQc S N hN, ⟨?_⟩⟩
    change (pb P (𝟙 S ≫ 𝟙 S)).obj N ≅ N
    exact eqToIso (by rw [Category.comp_id]) ≪≫ iI P S N
end const

/-! ### the comparison with equivariant objects -/
section equiv
variable [CartesianMonoidalCategory C0] [HasFiniteProducts C0] (G X : C0) [GrpObj G] [ModObj G X]

noncomputable abbrev aS : SimplicialObject C0 := actionSimplicial G X

noncomputable def uu : X ⟶ actionObj G X 0 := lift (Pi.lift fun _ => 1) (𝟙 X)
noncomputable def ss : actionObj G X 0 ⟶ X := snd _ _
lemma us : uu G X ≫ ss G X = 𝟙 _ := lift_snd _ _
lemma su : ss G X ≫ uu G X = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => i.elim0) ?_
  simp [uu, ss]

noncomputable def ww : G ⊗ X ⟶ actionObj G X 1 := lift (Pi.lift fun _ => fst _ _) (snd _ _)
noncomputable def tt' : actionObj G X 1 ⟶ G ⊗ X :=
  lift (fst _ _ ≫ Pi.π (fun _ : Fin 1 => G) 0) (snd _ _)
lemma tw : tt' G X ≫ ww G X = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (Limits.Pi.hom_ext _ _ fun i => ?_) ?_
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [tt', ww]
  · simp [tt', ww]
lemma wt : ww G X ≫ tt' G X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [tt', ww]

/-- the point `(g, h, x)` of `G ⊗ (G ⊗ X)` -/
noncomputable def qq : actionObj G X 2 ⟶ G ⊗ (G ⊗ X) :=
  lift ((fst _ _ ≫ Pi.π (fun _ : Fin 2 => G) 1) * (fst _ _ ≫ Pi.π (fun _ : Fin 2 => G) 0)⁻¹)
    (lift (fst _ _ ≫ Pi.π (fun _ : Fin 2 => G) 0) (snd _ _))

lemma tr0 (n : ℕ) : transport G X n 0 = 1 := rfl
lemma tr1 (n : ℕ) (i : Fin n) : transport G X n i.succ = fst _ _ ≫ Pi.π (fun _ : Fin n => G) i := rfl

lemma h0' (θ : Fin 1 → Fin 2) (h : θ 0 = Fin.succ 0) : tt' G X ≫ act G X = actionMap G X θ ≫ ss G X := by
  simp [actionMap, ss, h, tr1, act, tt', Hom.smul_def]
  rfl
lemma h1' (θ : Fin 1 → Fin 2) (h : θ 0 = 0) : tt' G X ≫ snd G X = actionMap G X θ ≫ ss G X := by
  simp [actionMap, ss, h, tr0, tt']
lemma h01' (θ : Fin 2 → Fin 3) (h : θ 0 = 0) (h' : θ 1 = Fin.succ 0) :
    qq G X ≫ snd _ _ = actionMap G X θ ≫ tt' G X := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [actionMap, h, h', tr0, tr1, tt', qq] <;> rfl
lemma h12' (θ : Fin 2 → Fin 3) (h : θ 0 = Fin.succ 0) (h' : θ 1 = Fin.succ 1) :
    qq G X ≫ (G ◁ act G X) = actionMap G X θ ≫ tt' G X := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [actionMap, h, h', tr0, tr1, tt', qq, act, Hom.smul_def] <;> rfl
lemma h02' (θ : Fin 2 → Fin 3) (h : θ 0 = 0) (h' : θ 1 = Fin.succ 1) :
    qq G X ≫ ((α_ G G X).inv ≫ μ[G] ▷ X) = actionMap G X θ ≫ tt' G X := by
  apply CartesianMonoidalCategory.hom_ext
  · have : qq G X ≫ ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ fst G X =
        (qq G X ≫ fst _ _) * (qq G X ≫ snd _ _ ≫ fst _ _) := by
      rw [Hom.mul_def, Category.assoc, whiskerRight_fst]
      simp only [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, this]
    simp [actionMap, h, h', tr0, tr1, tt', qq]
    rfl
  · simp [actionMap, h, h', tr0, tr1, tt', qq]

lemma h0 : tt' G X ≫ act G X = (aS G X).δ 0 ≫ ss G X := h0' G X _ rfl
lemma h1 : tt' G X ≫ snd G X = (aS G X).δ 1 ≫ ss G X := h1' G X _ rfl
lemma h01 : qq G X ≫ snd _ _ = (aS G X).δ 2 ≫ tt' G X := h01' G X _ rfl rfl
lemma h12 : qq G X ≫ (G ◁ act G X) = (aS G X).δ 0 ≫ tt' G X := h12' G X _ rfl rfl
lemma h02 : qq G X ≫ ((α_ G G X).inv ≫ μ[G] ▷ X) = (aS G X).δ 1 ≫ tt' G X := h02' G X _ rfl rfl

/-- the cartesian module of an equivariant object -/
noncomputable def ofEq (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (N : EquivariantObject P G X) (hN : Qc X N.obj) : CM P Qc (tr (aS G X)) :=
  haveI : IsIso (show (pb P (act G X)).obj N.obj ⟶ (pb P (snd G X)).obj N.obj from N.iso.hom) :=
    N.iso.isIso_hom
  CM.mk' P Qc hQc (aS G X) (ss G X) (tt' G X) (qq G X) (act G X) (snd G X) (snd _ _) (G ◁ act G X)
    ((α_ G G X).inv ≫ μ[G] ▷ X) (h0 G X) (h1 G X) (h01 G X) (h12 G X) (h02 G X) N.obj hN N.iso.hom
    (snd G (G ⊗ X) ≫ snd G X) (snd G (G ⊗ X) ≫ act G X) (G ◁ act G X ≫ act G X)
    (by simp [act]) (by simp) rfl (by simp) rfl rfl N.cocycle

/-! ### `pH` at the identity, and `th` through `pH` -/
omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma pH_one {U W : C0} {N : Fi P U} {p q : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N) (h h') :
    pH P θ (𝟙 W) p q h h' = θ := by
  have e1 := cI_id_left (P := P) p N
  have e2 := cI_id_left (P := P) q N
  have e3 := iI_nat (P := P) θ
  have e4 : (cI P (𝟙 W) q q h' N).inv = (iI P W _).hom := by
    rw [← cancel_epi (cI P (𝟙 W) q q h' N).hom, Iso.hom_inv_id]; exact e2.symm
  unfold pH
  rw [e4, e3, ← Category.assoc, e1, Category.id_comp]

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
/-- `th` transported to a generator -/
lemma th_pH {Y : SimplicialObject C0} (M : CM P Qc (tr Y)) {U W Z : C0} (u : U ⟶ Y.obj (op (.mk 0)))
    (w : W ⟶ Y.obj (op (.mk 1))) (p0 p1 : W ⟶ U) (h0 : p0 ≫ u = w ≫ Y.δ 0) (h1 : p1 ≫ u = w ≫ Y.δ 1)
    (g : Z ⟶ W) (p' q' : Z ⟶ U) (hp : g ≫ p0 = p') (hq : g ≫ p1 = q')
    (b : Z ⟶ Y.obj (op (.mk 1))) (hb : g ≫ w = b) (a0 a1 : Z ⟶ Y.obj (op (.mk 0)))
    (e1 : b ≫ Y.δ 1 = a0) (e0 : b ≫ Y.δ 0 = a1) (r0 : p' ≫ u = a1) (r1 : q' ≫ u = a0) :
    pH P ((M.pl (T := tr Y) p0 u (w ≫ Y.δ 0) h0).hom ≫ M.th (T := tr Y) w (w ≫ Y.δ 1) (w ≫ Y.δ 0) rfl rfl ≫
      (M.pl (T := tr Y) p1 u (w ≫ Y.δ 1) h1).inv) g p' q' hp hq =
    (M.pl (T := tr Y) p' u a1 r0).hom ≫ M.th (T := tr Y) b a0 a1 e1 e0 ≫ (M.pl (T := tr Y) q' u a0 r1).inv := by
  have l0 : g ≫ (w ≫ Y.δ 0) = a1 := by rw [← Category.assoc, hb, e0]
  have l1 : g ≫ (w ≫ Y.δ 1) = a0 := by rw [← Category.assoc, hb, e1]
  have n := M.th_nat (T := tr Y) g w b hb (w ≫ Y.δ 1) (w ≫ Y.δ 0) a0 a1 rfl rfl e1 e0 l1 l0
  have c0 := M.pl_comp (T := tr Y) g p0 p' hp u _ a1 h0 l0 r0
  have c1 := M.pl_comp (T := tr Y) g p1 q' hq u _ a0 h1 l1 r1
  have n' := (Iso.eq_comp_inv _).2 n
  have c1' : (pb P g).map (M.pl (T := tr Y) p1 u (w ≫ Y.δ 1) h1).inv ≫ (cI P g p1 q' hq _).inv =
      (M.pl (T := tr Y) g _ a0 l1).hom ≫ (M.pl (T := tr Y) q' u a0 r1).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← c1, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  unfold pH
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, c1',
    reassoc_of% n, ← c0]
  simp only [Category.assoc]

lemma g0 : act G X ≫ uu G X = ww G X ≫ (aS G X).δ 0 := by
  have h : ww G X ≫ (tt' G X ≫ act G X) ≫ uu G X = ww G X ≫ ((aS G X).δ 0 ≫ ss G X) ≫ uu G X :=
    congrArg (fun z => ww G X ≫ z ≫ uu G X) (h0 G X)
  have h2 := asid (C0 := C0) ((aS G X).δ 0) (ss G X) (uu G X) (su G X)
  refine Eq.trans ?_ (h.trans (congrArg (ww G X ≫ ·) h2))
  rw [Category.assoc, ← Category.assoc, wt, Category.id_comp]
lemma g1 : snd G X ≫ uu G X = ww G X ≫ (aS G X).δ 1 := by
  have h : ww G X ≫ (tt' G X ≫ snd G X) ≫ uu G X = ww G X ≫ ((aS G X).δ 1 ≫ ss G X) ≫ uu G X :=
    congrArg (fun z => ww G X ≫ z ≫ uu G X) (h1 G X)
  have h2 := asid (C0 := C0) ((aS G X).δ 1) (ss G X) (uu G X) (su G X)
  refine Eq.trans ?_ (h.trans (congrArg (ww G X ≫ ·) h2))
  rw [Category.assoc, ← Category.assoc, wt, Category.id_comp]

noncomputable def vv : G ⊗ (G ⊗ X) ⟶ actionObj G X 2 :=
  lift (Pi.lift (Fin.cons (snd _ _ ≫ fst _ _) (fun _ => fst _ _ * (snd _ _ ≫ fst _ _)))) (snd _ _ ≫ snd _ _)
lemma vq : vv G X ≫ qq G X = 𝟙 _ := by
  have a1 : vv G X ≫ fst _ _ ≫ Pi.π (fun _ : Fin 2 => G) 1 = fst _ _ * (snd _ _ ≫ fst _ _) := by
    simp [vv]
  have a0 : vv G X ≫ fst _ _ ≫ Pi.π (fun _ : Fin 2 => G) 0 = (snd _ _ ≫ fst _ _) := by
    simp [vv]
  apply CartesianMonoidalCategory.hom_ext
  · simp [qq, MonObj.comp_mul, GrpObj.comp_inv, a0, a1]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [qq, a0]
    · simp [qq, vv]

lemma v_gen (c : G ⊗ (G ⊗ X) ⟶ G ⊗ X) (d : (aS G X).obj (op (.mk 2)) ⟶ (aS G X).obj (op (.mk 1)))
    (h : qq G X ≫ c = d ≫ tt' G X) : c ≫ ww G X = vv G X ≫ d := by
  have h2 := asid (C0 := C0) d (tt' G X) (ww G X) (tw G X)
  have h3 : vv G X ≫ (qq G X ≫ c) ≫ ww G X = vv G X ≫ (d ≫ tt' G X) ≫ ww G X :=
    congrArg (fun z => vv G X ≫ z ≫ ww G X) h
  refine Eq.trans ?_ (h3.trans (congrArg (vv G X ≫ ·) h2))
  rw [Category.assoc, ← Category.assoc, vq, Category.id_comp]

/-- the equivariant structure of a cartesian module -/
noncomputable def θM (M : CM P Qc (tr (aS G X))) :
    (pb P (act G X)).obj (M.obj (T := tr (aS G X)) (uu G X)) ⟶
      (pb P (snd G X)).obj (M.obj (T := tr (aS G X)) (uu G X)) :=
  (M.pl (T := tr (aS G X)) (act G X) (uu G X) (ww G X ≫ (aS G X).δ 0) (g0 G X)).hom ≫
    M.th (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl ≫
      (M.pl (T := tr (aS G X)) (snd G X) (uu G X) (ww G X ≫ (aS G X).δ 1) (g1 G X)).inv

instance (M : CM P Qc (tr (aS G X))) : IsIso (θM P Qc G X M) := by
  haveI := M.th_iso (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl
  unfold θM; infer_instance

lemma toEq_coc (M : CM P Qc (tr (aS G X))) {V : C0} {vt : V ⟶ (aS G X).obj (op (.mk 2))} (c01 c12 c02 : V ⟶ G ⊗ X)
    (i1 : c01 ≫ ww G X = vt ≫ (aS G X).δ 2) (i2 : c12 ≫ ww G X = vt ≫ (aS G X).δ 0)
    (i3 : c02 ≫ ww G X = vt ≫ (aS G X).δ 1)
    (v0 v1 v2 : V ⟶ X) (k1 : c02 ≫ act G X = v2) (k2 : c02 ≫ snd G X = v0) (k3 : c12 ≫ act G X = v2)
    (k4 : c12 ≫ snd G X = v1) (k5 : c01 ≫ act G X = v1) (k6 : c01 ≫ snd G X = v0) :
    pH P (θM P Qc G X M) c02 v2 v0 k1 k2 =
      pH P (θM P Qc G X M) c12 v2 v1 k3 k4 ≫ pH P (θM P Qc G X M) c01 v1 v0 k5 k6 := by
  have A0 : ∀ (c : V ⟶ G ⊗ X) (b : V ⟶ (aS G X).obj (op (.mk 1))), c ≫ ww G X = b → ∀ v : V ⟶ X, c ≫ act G X = v → b ≫ (aS G X).δ 0 = v ≫ uu G X := by
    intro c b h v h'
    subst h h'
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (g0 G X).symm).trans (Category.assoc _ _ _).symm)
  have A1 : ∀ (c : V ⟶ G ⊗ X) (b : V ⟶ (aS G X).obj (op (.mk 1))), c ≫ ww G X = b → ∀ v : V ⟶ X, c ≫ snd G X = v → b ≫ (aS G X).δ 1 = v ≫ uu G X := by
    intro c b h v h'
    subst h h'
    exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (g1 G X).symm).trans (Category.assoc _ _ _).symm)
  have L := fun (c : V ⟶ G ⊗ X) b hb p' q' hp hq => th_pH P Qc M (uu G X) (ww G X) (act G X) (snd G X)
    (g0 G X) (g1 G X) c p' q' hp hq b hb (q' ≫ uu G X) (p' ≫ uu G X) (A1 c b hb q' hq) (A0 c b hb p' hp) rfl rfl
  have T := M.th_comp (T := tr (aS G X)) vt _ _ _ (v0 ≫ uu G X) (v1 ≫ uu G X) (v2 ≫ uu G X) rfl rfl rfl
    (A1 c01 _ i1 v0 k6) (A0 c01 _ i1 v1 k5) (A1 c12 _ i2 v1 k4) (A0 c12 _ i2 v2 k3) (A1 c02 _ i3 v0 k2)
    (A0 c02 _ i3 v2 k1)
  refine (L c02 _ i3 v2 v0 k1 k2).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (L c12 _ i2 v2 v1 k3 k4)
    (L c01 _ i1 v1 v0 k5 k6)).symm)
  refine (congrArg (fun z => _ ≫ z ≫ _) T).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- the comparison functor -/
noncomputable def toEq : CM P Qc (tr (aS G X)) ⥤ EquivariantObject P G X where
  obj M :=
    { obj := M.obj (T := tr (aS G X)) (uu G X)
      iso := asIso (θM P Qc G X M)
      cocycle := by
        have i1 := v_gen G X _ _ (h01 G X)
        have i2 := v_gen G X _ _ (h12 G X)
        have i3 := v_gen G X _ _ (h02 G X)
        exact toEq_coc P Qc G X M _ _ _ i1 i2 i3 _ _ _ (by simp [act]) (by simp) rfl (by simp) rfl rfl }
  map {M N} f :=
    { hom := f.φ (T := tr (aS G X)) (uu G X)
      comm := by
        have a0 := f.hp (T := tr (aS G X)) (act G X) (uu G X) _ (g0 G X)
        have a1 := f.hp (T := tr (aS G X)) (snd G X) (uu G X) _ (g1 G X)
        have a2 := f.ht (T := tr (aS G X)) (ww G X) _ _ rfl rfl
        change (pb P (act G X)).map (f.φ (T := tr (aS G X)) (uu G X)) ≫ θM P Qc G X N =
          θM P Qc G X M ≫ (pb P (snd G X)).map (f.φ (T := tr (aS G X)) (uu G X))
        have a1' : (M.pl (T := tr (aS G X)) (snd G X) (uu G X) _ (g1 G X)).inv ≫
            (pb P (snd G X)).map (f.φ (T := tr (aS G X)) (uu G X)) = f.φ (T := tr (aS G X)) _ ≫
              (N.pl (T := tr (aS G X)) (snd G X) (uu G X) _ (g1 G X)).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc]; exact (Iso.eq_comp_inv _).2 a1
        unfold θM
        rw [Category.assoc, Category.assoc, a1', reassoc_of% a0]
        refine congrArg (_ ≫ ·) ?_
        refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact congrArg (· ≫ _) a2 }
  map_id M := rfl
  map_comp f g := rfl

instance : (toEq P Qc G X).Faithful := ⟨fun {_ _ _ _} h => CM.ext_gen (X := aS G X) (uu G X) (ss G X) (su G X)
  (congrArg EquivariantObject.Hom.hom h)⟩

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma sh_aux {K : Type*} [Category K] {x1 x2 x3 x4 x5 y2 y3 : K} (f : x1 ⟶ x2) (a : x2 ⟶ x3) (t : x3 ⟶ x4)
    (b : x5 ≅ x4) (a' : x1 ⟶ y2) (t' : y2 ⟶ y3) {y4 : K} (b' : y3 ⟶ y4) (g : y4 ⟶ x5)
    (h : f ≫ (a ≫ t ≫ b.inv) = (a' ≫ t' ≫ b') ≫ g) : f ≫ a ≫ t = a' ≫ t' ≫ b' ≫ g ≫ b.hom := by
  rw [← cancel_mono b.inv]; simpa using h

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma ext0_congr {Y : SimplicialObject C0} {M N : CM P Qc (tr Y)} {U Z : C0} (u : U ⟶ Y.obj (op (.mk 0)))
    (φ : M.obj (T := tr Y) u ⟶ N.obj (T := tr Y) u) (g g' : Z ⟶ U) (hg : g = g') (a) (h h') :
    CM.ext0 u φ g a h = CM.ext0 u φ g' a h' := by subst hg; rfl

lemma s0 : (ww G X ≫ (aS G X).δ 0) ≫ ss G X = act G X := by
  rw [← g0]; exact asid (C0 := C0) (act G X) (uu G X) (ss G X) (us G X)
lemma s1 : (ww G X ≫ (aS G X).δ 1) ≫ ss G X = snd G X := by
  rw [← g1]; exact asid (C0 := C0) (snd G X) (uu G X) (ss G X) (us G X)

instance : (toEq P Qc G X).Full := ⟨fun {M N} φ => by
  have hc : (pb P (act G X)).map φ.hom ≫ θM P Qc G X N = θM P Qc G X M ≫ (pb P (snd G X)).map φ.hom := φ.comm
  have H' : CM.ext0 (M := M) (N := N) (uu G X) φ.hom (act G X) (ww G X ≫ (aS G X).δ 0) (g0 G X) ≫
        N.th (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl =
      M.th (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl ≫
        CM.ext0 (M := M) (N := N) (uu G X) φ.hom (snd G X) (ww G X ≫ (aS G X).δ 1) (g1 G X) := by
    unfold θM at hc
    unfold CM.ext0
    rw [Category.assoc, Category.assoc, Iso.inv_comp_eq]
    exact sh_aux _ _ _ _ _ _ _ _ hc
  have H := ((congrArg (· ≫ N.th (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl)
    (ext0_congr (Y := aS G X) P Qc (M := M) (N := N) (uu G X) φ.hom _ _ (s0 G X) (ww G X ≫ (aS G X).δ 0)
      (asid (C0 := C0) _ _ _ (su G X)) (g0 G X))).trans H').trans
    (congrArg (M.th (T := tr (aS G X)) (ww G X) (ww G X ≫ (aS G X).δ 1) (ww G X ≫ (aS G X).δ 0) rfl rfl ≫ ·)
      (ext0_congr (Y := aS G X) P Qc (M := M) (N := N) (uu G X) φ.hom _ _ (s1 G X) (ww G X ≫ (aS G X).δ 1)
      (asid (C0 := C0) _ _ _ (su G X)) (g1 G X)).symm)
  exact ⟨CM.homMk (X := aS G X) (uu G X) (ss G X) (su G X) (ww G X) (tt' G X) (tw G X) φ.hom H,
    (EquivariantObject.Hom.mk.injEq _ _ _ _).mpr
      (CM.homMk_φ (X := aS G X) (uu G X) (ss G X) (su G X) (us G X) (ww G X) (tt' G X) (tw G X) φ.hom H)⟩⟩

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma glue1 {U W : C0} {N : Fi P U} {p q : W ⟶ U} (θ : (pb P p).obj N ⟶ (pb P q).obj N) (e : U ⟶ U)
    (he : e = 𝟙 U) (g : W ⟶ W) (hg : g = 𝟙 W) (p' q' : W ⟶ U) (hp : g ≫ p = p') (hq : g ≫ q = q')
    (hp2 : p ≫ e = p') (hq2 : q ≫ e = q') :
    (pb P p).map ((eqToIso (by rw [he]) : (pb P e).obj N ≅ (pb P (𝟙 U)).obj N) ≪≫ iI P U N).hom ≫ θ =
    ((cI P p e p' hp2 N).inv ≫ pH P θ g p' q' hp hq ≫ (cI P q e q' hq2 N).hom) ≫
      (pb P q).map ((eqToIso (by rw [he]) : (pb P e).obj N ≅ (pb P (𝟙 U)).obj N) ≪≫ iI P U N).hom := by
  subst he hg
  obtain rfl : p = p' := (Category.comp_id _).symm.trans hp2
  obtain rfl : q = q' := (Category.comp_id _).symm.trans hq2
  have e1 := cI_id_right (P := P) p N
  have e2 := cI_id_right (P := P) q N
  rw [pH_one]
  simp only [eqToIso_refl, Iso.refl_trans, Category.assoc]
  rw [e2, Category.comp_id, Iso.eq_inv_comp, ← Category.assoc, e1, Category.id_comp]

omit [HasFiniteProducts C0] in
/-- isomorphisms of equivariant objects -/
def eqIso {M N : EquivariantObject P G X} (c : M.obj ≅ N.obj)
    (h : (pb P (act G X)).map c.hom ≫ N.iso.hom = M.iso.hom ≫ (pb P (snd G X)).map c.hom) : M ≅ N where
  hom := ⟨c.hom, h⟩
  inv := ⟨c.inv, by
    change (pb P (act G X)).map c.inv ≫ M.iso.hom = N.iso.hom ≫ (pb P (snd G X)).map c.inv
    rw [← cancel_epi ((pb P (act G X)).map c.hom), ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, h, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  hom_inv_id := (EquivariantObject.Hom.mk.injEq _ _ _ _).mpr c.hom_inv_id
  inv_hom_id := (EquivariantObject.Hom.mk.injEq _ _ _ _).mpr c.inv_hom_id

lemma toEq_essImage (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (hiso : ∀ (Z : C0) (M N : Fi P Z), (M ≅ N) → Qc Z M → Qc Z N) (N : EquivariantObject P G X) :
    (toEq P Qc G X).essImage N ↔ Qc X N.obj := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact hiso _ _ _ ((EquivariantObject.forget P G X).mapIso e) (M.qc _)
  · intro hN
    exact ⟨ofEq P Qc G X hQc N hN, ⟨eqIso P G X ((eqToIso (by rw [us]) :
      (pb P (uu G X ≫ ss G X)).obj N.obj ≅ (pb P (𝟙 X)).obj N.obj) ≪≫ iI P X N.obj)
      (glue1 P N.iso.hom (uu G X ≫ ss G X) (us G X) (ww G X ≫ tt' G X) (wt G X) _ _ _ _
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ss G X) (g0 G X)))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ss G X) (g1 G X))))⟩⟩

/-- the underlying object by restriction to the constant object -/
noncomputable def toEqForget : toEq P Qc G X ⋙ EquivariantObject.forget P G X ≅
    CM.re (trf (fromConst (G := G) (X := X))) ⋙ evC (P := P) (Qc := Qc) X :=
  NatIso.ofComponents (fun M => (iI P X _).symm ≪≫ M.pl (T := tr (aS G X)) (𝟙 X) (uu G X) _ rfl)
    (fun {M N} f => by
      have a0 := f.hp (T := tr (aS G X)) (𝟙 X) (uu G X) _ rfl
      have a1 := iI_nat (P := P) (f.φ (T := tr (aS G X)) (uu G X))
      change f.φ (T := tr (aS G X)) (uu G X) ≫ (iI P X _).inv ≫ (N.pl (T := tr (aS G X)) (𝟙 X) (uu G X) _ rfl).hom =
        ((iI P X _).inv ≫ (M.pl (T := tr (aS G X)) (𝟙 X) (uu G X) _ rfl).hom) ≫ f.φ (T := tr (aS G X)) _
      have a2 : f.φ (T := tr (aS G X)) (uu G X) ≫ (iI P X _).inv = (iI P X _).inv ≫
          (pb P (𝟙 X)).map (f.φ (T := tr (aS G X)) (uu G X)) := by
        rw [Iso.comp_inv_eq, Category.assoc, a1, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, a2, Category.assoc, a0, Category.assoc])

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma aug_aux {Y : C0} (M : CM P Qc (tr ((SimplicialObject.const C0).obj Y))) {X W : C0} (f : X ⟶ Y)
    (p q : W ⟶ X) (r : W ⟶ Y) (hp : p ≫ f = r) (hq : q ≫ f = r) (a : X ⟶ Y) (h : f ≫ 𝟙 Y = a)
    (b a0 a1 : W ⟶ Y) (h1 : b ≫ 𝟙 Y = a0) (h0 : b ≫ 𝟙 Y = a1) (r0 : p ≫ a = a1) (r1 : q ≫ a = a0) :
    (pb P p).map (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) f (𝟙 Y) a h).hom ≫
      (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) p a a1 r0).hom ≫
      M.th (T := tr ((SimplicialObject.const C0).obj Y)) b a0 a1 h1 h0 ≫
      (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) q a a0 r1).inv =
    ((cI P p f r hp _).inv ≫ (cI P q f r hq _).hom) ≫
      (pb P q).map (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) f (𝟙 Y) a h).hom := by
  obtain rfl : b = a0 := (Category.comp_id b).symm.trans h1
  obtain rfl : b = a1 := (Category.comp_id b).symm.trans h0
  have hb : r ≫ 𝟙 Y = b := by rw [Category.comp_id, ← r0, ← h, Category.comp_id, hp]
  have e1 := M.pl_comp (T := tr ((SimplicialObject.const C0).obj Y)) p f r hp (𝟙 Y) a b h r0 hb
  have e2 := M.pl_comp (T := tr ((SimplicialObject.const C0).obj Y)) q f r hq (𝟙 Y) a b h r1 hb
  have e3 : M.th (T := tr ((SimplicialObject.const C0).obj Y)) b b b h1 h0 ≫
      (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) q a b r1).inv = (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) q a b r1).inv :=
    (congrArg (· ≫ _) (M.th_const b h1 h0)).trans (Category.id_comp _)
  refine (congrArg (fun z => _ ≫ _ ≫ z) e3).trans ?_
  rw [Category.assoc, Iso.eq_inv_comp]
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, e1, ← e2]

noncomputable def toEqAug {Y : C0} (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f) :
    evC (P := P) (Qc := Qc) Y ⋙ EquivariantObject.invariantPullback P f hf ≅
      CM.re (trf (augmentation f hf)) ⋙ toEq P Qc G X := by
  have hu : f ≫ 𝟙 Y = uu G X ≫ (augmentation f hf).app (op (.mk 0)) := by
    rw [Category.comp_id]
    change f = uu G X ≫ snd _ _ ≫ f
    rw [← Category.assoc]
    exact ((congrArg (· ≫ f) (us G X)).trans (Category.id_comp f)).symm
  refine NatIso.ofComponents (fun M => eqIso P G X
    (M.pl (T := tr ((SimplicialObject.const C0).obj Y)) f (𝟙 Y) (uu G X ≫ (augmentation f hf).app (op (.mk 0))) hu) ?_) ?_
  · exact aug_aux P Qc M f (act G X) (snd G X) (act G X ≫ f) rfl hf.symm _ hu _ _ _ _ _ _ _
  · intro M N φ
    exact (EquivariantObject.Hom.mk.injEq _ _ _ _).mpr
      (φ.hp (T := tr ((SimplicialObject.const C0).obj Y)) f (𝟙 Y) _ hu)
end equiv
end CMs
end OMA.P_mo_72025

namespace OMA.P_mo_72025

section inv
open Bicategory
variable {D : Type (u+1)} [Category.{u} D] {S T : D ⥤ Cat.{u, u+1}} (κ : S ⟶ T)
  (P : Pseudofunctor (LocallyDiscrete D) Cat.{u, u+1})

lemma eqh {A B : Cat.{u, u+1}} {F G : A ⟶ B} (h : F = G) (M : A) :
    (eqToHom h).toNatTrans.app M = eqToHom (by rw [h]) := by subst h; rfl

lemma cg {A B : Cat.{u, u+1}} {F G : A ⟶ B} (h : F = G) {M N : A} (φ : M ⟶ N) :
    F.toFunctor.map φ = eqToHom (by rw [h]) ≫ G.toFunctor.map φ ≫ eqToHom (by rw [h]) := by
  subst h; simp

lemma cg2 {A B C : Cat.{u, u+1}} (F : A ⟶ B) (G : B ⟶ C) {M N : A} (φ : M ⟶ N) :
    (F ≫ G).toFunctor.map φ = G.toFunctor.map (F.toFunctor.map φ) := rfl

variable [hκ : ∀ X, (κ.app X).toFunctor.IsEquivalence]

noncomputable abbrev Ri (X : D) : (T.obj X : Type (u+1)) ⥤ S.obj X := (κ.app X).toFunctor.inv
noncomputable abbrev ep (X : D) (M : T.obj X) : (κ.app X).toFunctor.obj ((Ri κ X).obj M) ≅ M :=
  (κ.app X).toFunctor.asEquivalence.counitIso.app M

lemma ep_nat (X : D) {M N : T.obj X} (φ : M ⟶ N) :
    (κ.app X).toFunctor.map ((Ri κ X).map φ) = (ep κ X M).hom ≫ φ ≫ (ep κ X N).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact (κ.app X).toFunctor.asEquivalence.counitIso.hom.naturality φ

lemma kobj {X Y : D} (f : X ⟶ Y) (M : S.obj X) : (T.map f).toFunctor.obj ((κ.app X).toFunctor.obj M) =
    (κ.app Y).toFunctor.obj ((S.map f).toFunctor.obj M) :=
  (congrArg (fun F : S.obj X ⟶ T.obj Y => F.toFunctor.obj M) (κ.naturality f)).symm

lemma kmap {X Y : D} (f : X ⟶ Y) {M N : S.obj X} (φ : M ⟶ N) :
    (κ.app Y).toFunctor.map ((S.map f).toFunctor.map φ) = eqToHom (kobj κ f M).symm ≫
      (T.map f).toFunctor.map ((κ.app X).toFunctor.map φ) ≫ eqToHom (kobj κ f N) :=
  cg (κ.naturality f) φ

noncomputable def th' {X Y : D} (f : X ⟶ Y) (M : T.obj X) :
    (Ri κ Y).obj ((T.map f).toFunctor.obj M) ≅ (S.map f).toFunctor.obj ((Ri κ X).obj M) :=
  (κ.app Y).toFunctor.preimageIso (ep κ Y _ ≪≫ (T.map f).toFunctor.mapIso (ep κ X M).symm ≪≫ eqToIso (kobj κ f _))

lemma th'_map {X Y : D} (f : X ⟶ Y) (M : T.obj X) : (κ.app Y).toFunctor.map (th' κ f M).hom =
    (ep κ Y _).hom ≫ (T.map f).toFunctor.map (ep κ X M).inv ≫ eqToHom (kobj κ f _) := by
  simp [th']

lemma th'_nat {X Y : D} (f : X ⟶ Y) {M N : T.obj X} (φ : M ⟶ N) :
    (Ri κ Y).map ((T.map f).toFunctor.map φ) ≫ (th' κ f N).hom =
      (th' κ f M).hom ≫ (S.map f).toFunctor.map ((Ri κ X).map φ) := by
  apply (κ.app Y).toFunctor.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, th'_map, th'_map, ep_nat, kmap, ep_nat]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← CategoryTheory.Functor.map_comp_assoc]

lemma th'_id (X : D) (M : T.obj X) : (th' κ (𝟙 X) M).hom ≫ eqToHom (by rw [S.map_id]; rfl) =
    (Ri κ X).map (eqToHom (by rw [T.map_id]; rfl)) := by
  apply (κ.app X).toFunctor.map_injective
  rw [CategoryTheory.Functor.map_comp, th'_map, ep_nat, cg (T.map_id X), eqToHom_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact Category.comp_id _

lemma th'_comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (M : T.obj X) :
    (th' κ (f ≫ g) M).hom ≫ eqToHom (by rw [S.map_comp]; rfl) =
      (Ri κ Z).map (eqToHom (by rw [T.map_comp]; rfl)) ≫ (th' κ g ((T.map f).toFunctor.obj M)).hom ≫
        (S.map g).toFunctor.map (th' κ f M).hom := by
  apply (κ.app Z).toFunctor.map_injective
  rw [(κ.app Z).toFunctor.map_comp, (κ.app Z).toFunctor.map_comp, (κ.app Z).toFunctor.map_comp,
    th'_map, th'_map, ep_nat, kmap, th'_map, cg (T.map_comp f g), eqToHom_map]
  rw [cg2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [← (T.map g).toFunctor.map_comp_assoc, Iso.inv_hom_id_assoc, (T.map g).toFunctor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

/-- the data of a strong transformation from a strict functor -/
structure ST (S : D ⥤ Cat.{u, u+1}) where
  a (X : D) : (S.obj X : Type (u+1)) ⥤ (P.obj (.mk X) : Type (u+1))
  n {X Y : D} (f : X ⟶ Y) (M : S.obj X) : (a Y).obj ((S.map f).toFunctor.obj M) ≅
    (P.map f.toLoc).toFunctor.obj ((a X).obj M)
  nat {X Y : D} (f : X ⟶ Y) {M N : S.obj X} (φ : M ⟶ N) :
    (a Y).map ((S.map f).toFunctor.map φ) ≫ (n f N).hom = (n f M).hom ≫ (P.map f.toLoc).toFunctor.map ((a X).map φ)
  h1 (X : D) (M : S.obj X) : (n (𝟙 X) M).hom ≫ (P.mapId (.mk X)).hom.toNatTrans.app ((a X).obj M) =
      (a X).map (eqToHom (by rw [S.map_id]; rfl))
  h2 {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (M : S.obj X) :
      (n (f ≫ g) M).hom ≫ (P.mapComp f.toLoc g.toLoc).hom.toNatTrans.app ((a X).obj M) =
      (a Z).map (eqToHom (by rw [S.map_comp]; rfl)) ≫
        (n g ((S.map f).toFunctor.obj M)).hom ≫ (P.map g.toLoc).toFunctor.map (n f M).hom

variable {P}
noncomputable def ST.inv (s : ST P S) : ST P T where
  a X := Ri κ X ⋙ s.a X
  n {X Y} f M := (s.a Y).mapIso (th' κ f M) ≪≫ s.n f _
  nat {X Y} f M N φ := by
    change (s.a Y).map ((Ri κ Y).map _) ≫ (s.a Y).map _ ≫ _ = ((s.a Y).map _ ≫ _) ≫ (P.map f.toLoc).toFunctor.map ((s.a X).map _)
    rw [Category.assoc, ← s.nat, ← CategoryTheory.Functor.map_comp_assoc, th'_nat, CategoryTheory.Functor.map_comp_assoc]
  h1 X M := by
    change ((s.a X).map _ ≫ _) ≫ _ = (s.a X).map ((Ri κ X).map _)
    refine (Category.assoc _ _ _).trans ((congrArg ((s.a X).map _ ≫ ·) (s.h1 X _)).trans ?_)
    rw [← CategoryTheory.Functor.map_comp, th'_id]
  h2 {X Y Z} f g M := by
    change ((s.a Z).map _ ≫ _) ≫ _ = (s.a Z).map ((Ri κ Z).map _) ≫ ((s.a Z).map _ ≫ _) ≫
      (P.map g.toLoc).toFunctor.map ((s.a Y).map _ ≫ _)
    refine (Category.assoc _ _ _).trans ((congrArg ((s.a Z).map _ ≫ ·) (s.h2 f g _)).trans ?_)
    have h : (s.a Z).map (th' κ (f ≫ g) M).hom ≫ (s.a Z).map (eqToHom (by rw [S.map_comp]; rfl)) =
        (s.a Z).map ((Ri κ Z).map (eqToHom (by rw [T.map_comp]; rfl))) ≫
          (s.a Z).map (th' κ g ((T.map f).toFunctor.obj M)).hom ≫
            (s.a Z).map ((S.map g).toFunctor.map (th' κ f M).hom) := by
      rw [← (s.a Z).map_comp, th'_comp, (s.a Z).map_comp, (s.a Z).map_comp]
    rw [(P.map g.toLoc).toFunctor.map_comp, Category.assoc, ← reassoc_of% s.nat g]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    simp only [Category.assoc]

variable {W : Type (u+1)} [Category.{u} W]
lemma pm2 (M : W ⥤ Cat.{u, u+1}) {x y : LocallyDiscrete W} {f g : x ⟶ y} (h : f = g) :
    M.toPseudofunctor'.map₂ (eqToHom h) = eqToHom (by rw [h]) := by subst h; simp

lemma pmI (M : W ⥤ Cat.{u, u+1}) {x y : LocallyDiscrete W} {f g : x ⟶ y} (h : f = g) :
    M.toPseudofunctor'.map₂Iso (eqToIso h) = eqToIso (by rw [h]) := by
  subst h; apply Iso.ext; exact M.toPseudofunctor'.map₂_id f

lemma pmJ (M : W ⥤ Cat.{u, u+1}) {x y : LocallyDiscrete W} {f g : x ⟶ y} (h : f = g) {z}
    (h' : M.toPseudofunctor'.map g = z) :
    (M.toPseudofunctor'.map₂Iso (eqToIso h) ≪≫ eqToIso h').hom = eqToHom (by rw [h, h']) := by
  subst h h'; rw [pmI]; simp

lemma Sid (H : D ⥤ W) (M : W ⥤ Cat.{u, u+1}) (X : LocallyDiscrete D) :
    ((H.toPseudofunctor.comp M.toPseudofunctor').mapId X).hom =
      eqToHom (by change (H ⋙ M).map (𝟙 X.as) = _; rw [CategoryTheory.Functor.map_id]; rfl) := by
  simp
  exact pmJ M _ _

lemma Scomp (H : D ⥤ W) (M : W ⥤ Cat.{u, u+1}) {X Y Z : LocallyDiscrete D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((H.toPseudofunctor.comp M.toPseudofunctor').mapComp f g).hom =
      eqToHom (by change (H ⋙ M).map (f.as ≫ g.as) = _; rw [CategoryTheory.Functor.map_comp]; rfl) := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  simp
  exact pmJ M _ _

/-- the strong transformation -/
def ST.toStrong (H : D ⥤ W) (M : W ⥤ Cat.{u, u+1}) (s : ST P (H ⋙ M)) :
    Pseudofunctor.StrongTrans (H.toPseudofunctor.comp M.toPseudofunctor') P where
  app X := (s.a X.as).toCatHom
  naturality {X Y} f := Cat.Hom.isoMk (NatIso.ofComponents (fun N => s.n f.as N) (fun φ => s.nat f.as φ))
  naturality_naturality {X Y f g} w := by
    obtain rfl : f = g := by
      have := LocallyDiscrete.eq_of_hom w
      exact this
    obtain rfl : w = 𝟙 _ := Subsingleton.elim _ _
    ext N
    refine (congrArg (· ≫ _) (?_ : (s.a Y.as).map (((H.toPseudofunctor.comp M.toPseudofunctor').map₂ (𝟙 f)).toNatTrans.app N) = 𝟙 _)).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
        (?_ : 𝟙 _ = (P.map₂ (𝟙 f)).toNatTrans.app ((s.a X.as).obj N)))))
    · rw [(H.toPseudofunctor.comp M.toPseudofunctor').map₂_id]; exact (s.a Y.as).map_id _
    · rw [P.map₂_id]; rfl
  naturality_id X := by
    ext N
    refine (s.h1 X.as N).trans ?_
    change _ = (s.a X.as).map (((H.toPseudofunctor.comp M.toPseudofunctor').mapId X).hom.toNatTrans.app N) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Sid, eqh]
    exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
  naturality_comp {X Y Z} f g := by
    ext N
    refine (s.h2 f.as g.as N).trans ?_
    change _ = (s.a Z.as).map (((H.toPseudofunctor.comp M.toPseudofunctor').mapComp f g).hom.toNatTrans.app N) ≫ 𝟙 _ ≫
      (s.n g.as _).hom ≫ 𝟙 _ ≫ (P.map g).toFunctor.map (s.n f.as N).hom ≫ 𝟙 _
    rw [Scomp, eqh]
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine congrArg (_ ≫ ·) ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
end inv
end OMA.P_mo_72025

namespace OMA.P_mo_72025
section asm
variable {C0 : Type (u + 1)} [Category.{u} C0] (P : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{u, u + 1})
  (Qc : ∀ X : C0, Fi P X → Prop)

lemma eqToHom_φ {T : Tr C0} {M N : CM P Qc T} (h : M = N) {Z : C0} (a : T.A Z) :
    CM.Hom.φ (eqToHom h) a = eqToHom (by rw [h]) := by subst h; rfl

lemma pl_eq {T : Tr C0} (M : CM P Qc T) {Z Z' : C0} (g : Z' ⟶ Z) (a : T.A Z) (a' a'' : T.A Z') (h : T.r g a = a')
    (h' : T.r g a = a'') : (M.pl g a a' h).hom = (M.pl g a a'' h').hom ≫ eqToHom (by rw [← h, ← h']) := by
  subst h h'; simp

lemma fin_aux {K L : Type*} [Category K] [Category L] (G : L ⥤ K) {x : K} {y z : L} (c : x ⟶ G.obj y)
    (p : y ≅ z) {w v : K} (q : G.obj z ≅ w) (r : x ⟶ v) (t : v ⟶ w) (h : c ≫ G.map p.hom ≫ q.hom = r ≫ t) :
    c = r ≫ t ≫ q.inv ≫ G.map p.inv := by
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id]

abbrev cO : C0ᵒᵖ ⥤ (SimplicialObject C0)ᵒᵖ := (SimplicialObject.const C0).op

noncomputable def s0st : ST P (cO (C0 := C0) ⋙ FC P Qc) where
  a X := hsR (CM P Qc (tr ((SimplicialObject.const C0).obj X.unop))) ⋙ evC (P := P) (Qc := Qc) X.unop
  n {X Y} f M := (CM.pl (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as f.unop (𝟙 X.unop) (𝟙 Y.unop ≫ f.unop)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
  nat {X Y} f M N φ := by
    have := CM.Hom.hp (T := tr ((SimplicialObject.const C0).obj X.unop)) ((hsR _).map φ) f.unop (𝟙 X.unop) (𝟙 Y.unop ≫ f.unop)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    have e : (hsR (CM P Qc (tr ((SimplicialObject.const C0).obj Y.unop)))).map
        (((cO ⋙ FC P Qc).map f).toFunctor.map φ) = (CM.re (trf ((SimplicialObject.const C0).map f.unop))).map ((hsR _).map φ) :=
      (equivShrink _).symm_apply_apply _
    refine (congrArg (fun z => (evC (P := P) (Qc := Qc) Y.unop).map z ≫ _) e).trans ?_
    exact (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 this)).symm
  h1 X M := by
    rw [eqToHom_map]
    refine (Iso.inv_comp_eq _).2 ?_
    have e := CM.pl_id (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as (𝟙 X.unop) (𝟙 X.unop ≫ 𝟙 X.unop)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _).symm
    refine Eq.trans ?_ (congrArg (· ≫ _) e).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (eqToHom_trans _ _).symm)
    exact (Category.comp_id _).symm
  h2 {X Y Z} f g M := by
    rw [eqToHom_map]
    have h0 : g.unop ≫ (𝟙 Y.unop ≫ f.unop) = (𝟙 Z.unop ≫ g.unop) ≫ f.unop := by simp
    have e := CM.pl_comp (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as g.unop f.unop (g.unop ≫ f.unop) rfl
      (𝟙 X.unop) (𝟙 Y.unop ≫ f.unop) ((𝟙 Z.unop ≫ g.unop) ≫ f.unop)
      ((Category.comp_id _).trans (Category.id_comp _).symm) h0
      ((Category.comp_id _).trans (by simp))
    have e2 := pl_eq P Qc (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as (g.unop ≫ f.unop) (𝟙 X.unop)
      ((𝟙 Z.unop ≫ g.unop) ≫ f.unop) (𝟙 Z.unop ≫ (g.unop ≫ f.unop)) ((Category.comp_id _).trans (by simp))
      ((Category.comp_id _).trans (by simp))
    have e3 : (cI P g.unop f.unop (g.unop ≫ f.unop) rfl (CM.obj (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as (𝟙 X.unop))).hom =
        (P.mapComp f.toLoc g.toLoc).hom.toNatTrans.app _ := by
      exact congrArg (fun z : (P.map (f.toLoc ≫ g.toLoc) ≅ P.map f.toLoc ≫ P.map g.toLoc) => z.hom.toNatTrans.app
        (CM.obj (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as (𝟙 X.unop))) (P.mapComp'_eq_mapComp f.toLoc g.toLoc)
    refine (Iso.inv_comp_eq _).2 ?_
    have e4 := fin_aux (pb P g.unop) _
      (CM.pl (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as f.unop (𝟙 X.unop) (𝟙 Y.unop ≫ f.unop)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
      (CM.pl (T := tr ((SimplicialObject.const C0).obj X.unop)) M.as g.unop (𝟙 Y.unop ≫ f.unop)
        ((𝟙 Z.unop ≫ g.unop) ≫ f.unop) h0) _ _ (e.trans e2)
    exact e3.symm.trans e4

end asm
end OMA.P_mo_72025

namespace OMA.P_mo_72025
open OMA.S_mo_72025
section asm2
variable {C0 : Type (u + 1)} [Category.{u} C0] [CartesianMonoidalCategory C0] [HasFiniteProducts C0]
  (P : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{u, u + 1}) (Qc : ∀ X : C0, Fi P X → Prop)

/-- reindexing, seen through the strict functor -/
noncomputable def FCre {X Y : SimplicialObject C0} (f : X ⟶ Y) :
    ((FC P Qc).map f.op).toFunctor ⋙ hsR (CM P Qc (tr X)) ≅ hsR (CM P Qc (tr Y)) ⋙ CM.re (trf f) :=
  eqToIso (by
    change hsR _ ⋙ CM.re (trf f) ⋙ (hsS _ ⋙ hsR _) = _
    rw [hsSR]; rfl)

variable {S T : (SimplicialObject C0)ᵒᵖ ⥤ Cat.{u, u+1}} (κ : S ⟶ T) [hκ : ∀ X, (κ.app X).toFunctor.IsEquivalence]
noncomputable def thN {X Y : (SimplicialObject C0)ᵒᵖ} (f : X ⟶ Y) :
    (T.map f).toFunctor ⋙ Ri κ Y ≅ Ri κ X ⋙ (S.map f).toFunctor :=
  NatIso.ofComponents (fun M => th' κ f M) (fun φ => th'_nat κ f φ)

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma ess_eq {A B E : Type*} [Category A] [Category B] [Category E] (F : A ⥤ B) (G : B ⥤ E) [F.EssSurj] (N : E) :
    (F ⋙ G).essImage N ↔ G.essImage N := by
  constructor
  · rintro ⟨a, ⟨e⟩⟩; exact ⟨F.obj a, ⟨e⟩⟩
  · rintro ⟨b, ⟨e⟩⟩; exact ⟨F.objPreimage b, ⟨G.mapIso (F.objObjPreimageIso b) ≪≫ e⟩⟩

omit [CartesianMonoidalCategory C0] [HasFiniteProducts C0] in
lemma comp_props {A B C' E : Type*} [Category A] [Category B] [Category C'] [Category E] (R : A ⥤ B) (H : B ⥤ C')
    (G : C' ⥤ E) [R.IsEquivalence] [H.IsEquivalence] [G.Full] [G.Faithful] :
    (R ⋙ H ⋙ G).Full ∧ (R ⋙ H ⋙ G).Faithful ∧ ∀ N, (R ⋙ H ⋙ G).essImage N ↔ G.essImage N :=
  ⟨inferInstance, inferInstance, fun N => (ess_eq R (H ⋙ G) N).trans (ess_eq H G N)⟩

lemma comp_eqv {A B C' E : Type*} [Category A] [Category B] [Category C'] [Category E] (R : A ⥤ B) (H : B ⥤ C')
    (G : C' ⥤ E) [R.IsEquivalence] [H.IsEquivalence] [G.IsEquivalence] : (R ⋙ H ⋙ G).IsEquivalence := inferInstance

/-- the reduction of the statement to three geometric facts -/
theorem assembly [EssentiallySmall.{u} (SimplicialObject C0)]
    (hQc : ∀ {Z Z' : C0} (g : Z' ⟶ Z) (M : Fi P Z), Qc Z M → Qc Z' ((pb P g).obj M))
    (hiso : ∀ (Z : C0) (M N : Fi P Z), (M ≅ N) → Qc Z M → Qc Z N)
    (h1 : ∃ M, Qc (𝟙_ C0) M)
    (PB : ∀ (G X Y : C0) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (_ : act G X ≫ π = snd G X ≫ π), Prop)
    (hD : ∀ (G X Y : C0) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (h : act G X ≫ π = snd G X ≫ π), PB G X Y π h →
      (∀ M N, Qc Y M → Qc Y N → Function.Bijective
        (fun φ : M ⟶ N => (EquivariantObject.invariantPullback P π h).map φ)) ∧
      ∀ N : EquivariantObject P G X, Qc X N.obj → ∃ M, Qc Y M ∧
        Nonempty ((EquivariantObject.invariantPullback P π h).obj M ≅ N)) :
    ∃ (V : Type (u + 1)) (_ : Category.{u} V) (_ : ModelCategory V)
      (J : SimplicialObject C0 ⥤ V) (_ : J.Full) (_ : J.Faithful)
      (Mod : Pseudofunctor (LocallyDiscrete Vᵒᵖ) Cat.{u, u + 1})
      (e : Pseudofunctor.StrongTrans
        ((SimplicialObject.const C0 ⋙ J).op.toPseudofunctor.comp Mod) P),
      (∀ X : C0,
        (e.app (.mk (op X))).toFunctor.Full ∧ (e.app (.mk (op X))).toFunctor.Faithful ∧
        ∀ M, (e.app (.mk (op X))).toFunctor.essImage M ↔ Qc X M) ∧
      (∀ (G X : C0) [GrpObj G] [ModObj G X],
        ∃ E : Mod.obj (.mk (op (J.obj (actionSimplicial G X)))) ⥤ EquivariantObject P G X,
          E.Full ∧ E.Faithful ∧ (∀ M, E.essImage M ↔ Qc X M.obj) ∧
          Nonempty (E ⋙ EquivariantObject.forget P G X ≅
            (Mod.map (J.map (fromConst (G := G) (X := X))).op.toLoc).toFunctor ⋙
              (e.app (.mk (op X))).toFunctor) ∧
          ∀ (Y : C0) (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f),
            Nonempty ((Mod.map (J.map (augmentation f hf)).op.toLoc).toFunctor ⋙ E ≅
              (e.app (.mk (op Y))).toFunctor ⋙ EquivariantObject.invariantPullback P f hf)) ∧
      (∀ (G X Y : C0) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (h : act G X ≫ π = snd G X ≫ π), PB G X Y π h →
        WeakEquivalence (J.map (augmentation (G := G) π h))) ∧
      (∀ (A B : V) (f : A ⟶ B), WeakEquivalence f → (Mod.map f.op.toLoc).toFunctor.IsEquivalence) := by
  have hne : ∀ X : SimplicialObject C0, Nonempty (CM P Qc (tr X)) := by
    intro X
    obtain ⟨M, hM⟩ := h1
    have t : X ⟶ (SimplicialObject.const C0).obj (𝟙_ C0) :=
      { app := fun n => toUnit _, naturality := fun _ _ _ => toUnit_unique _ _ }
    exact ⟨(CM.re (trf t)).obj (CM.cst hQc _ M hM)⟩
  obtain ⟨V, _, _, J, _, _, M, κ, k1, k2, k3⟩ := formalC (FC P Qc) (FC_faith P Qc hne)
  let κ' : cO ⋙ FC P Qc ⟶ (SimplicialObject.const C0 ⋙ J).op ⋙ M := CategoryTheory.Functor.whiskerLeft cO κ
  haveI : ∀ X, (κ.app X).toFunctor.IsEquivalence := k1
  haveI : ∀ X, (κ'.app X).toFunctor.IsEquivalence := fun X => k1 _
  let s := ST.inv κ' (s0st P Qc)
  refine ⟨V, inferInstance, inferInstance, J, inferInstance, inferInstance, M.toPseudofunctor',
    ST.toStrong (SimplicialObject.const C0 ⋙ J).op M s, ?_, ?_, ?_, ?_⟩
  · intro X
    let K : ((FC P Qc).obj (op ((SimplicialObject.const C0).obj X)) : Type (u+1)) ⥤
      CM P Qc (tr ((SimplicialObject.const C0).obj X)) := hsR _
    haveI : K.IsEquivalence := (inferInstance : (hsR (CM P Qc (tr ((SimplicialObject.const C0).obj X)))).IsEquivalence)
    have c := comp_props (Ri κ (op ((SimplicialObject.const C0).obj X))) K (evC (P := P) (Qc := Qc) X)
    exact ⟨c.1, c.2.1, fun N => (c.2.2 N).trans (evC_essImage hQc hiso X N)⟩
  · intro G X _ _
    let K : ((FC P Qc).obj (op (actionSimplicial G X)) : Type (u+1)) ⥤ CM P Qc (tr (actionSimplicial G X)) := hsR _
    haveI : K.IsEquivalence := (inferInstance : (hsR (CM P Qc (tr (actionSimplicial G X)))).IsEquivalence)
    have c := comp_props (Ri κ (op (actionSimplicial G X))) K (toEq P Qc G X)
    refine ⟨Ri κ (op _) ⋙ hsR _ ⋙ toEq P Qc G X, c.1, c.2.1,
      fun N => (c.2.2 N).trans (toEq_essImage P Qc G X hQc hiso N), ⟨?_⟩, ?_⟩
    · exact (CategoryTheory.Functor.isoWhiskerLeft (Ri κ (op _) ⋙ hsR _) (toEqForget P Qc G X)) ≪≫
        CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.isoWhiskerLeft (Ri κ (op _))
          (FCre P Qc (fromConst (G := G) (X := X))).symm) (evC X) ≪≫
        CategoryTheory.Functor.isoWhiskerRight (thN κ (fromConst (G := G) (X := X)).op).symm (hsR _ ⋙ evC X)
    · intro Y f hf
      exact ⟨CategoryTheory.Functor.isoWhiskerRight (thN κ (augmentation f hf).op) (hsR _ ⋙ toEq P Qc G X) ≪≫
        CategoryTheory.Functor.isoWhiskerRight (CategoryTheory.Functor.isoWhiskerLeft (Ri κ (op _))
          (FCre P Qc (augmentation f hf))) (toEq P Qc G X) ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (Ri κ (op _) ⋙ hsR _) (toEqAug P Qc G X f hf).symm⟩
  · intro G X Y _ _ π h hπ
    obtain ⟨d1, d2⟩ := hD G X Y π h hπ
    apply k2
    let R := CM.re (P := P) (Qc := Qc) (trf (augmentation π h))
    have i := toEqAug P Qc G X π h
    haveI : (evC (P := P) (Qc := Qc) Y ⋙ EquivariantObject.invariantPullback P π h).Faithful :=
      ⟨fun {M N a b} hab => (evC Y).map_injective ((d1 _ _ (M.qc _) (N.qc _)).1 hab)⟩
    haveI : (evC (P := P) (Qc := Qc) Y ⋙ EquivariantObject.invariantPullback P π h).Full :=
      ⟨fun {M N} φ => by
        obtain ⟨a, ha⟩ := (d1 _ _ (M.qc _) (N.qc _)).2 φ
        exact ⟨(evC Y).preimage a, (congrArg (fun z => (EquivariantObject.invariantPullback P π h).map z)
          ((evC Y).map_preimage a)).trans ha⟩⟩
    haveI : (R ⋙ toEq P Qc G X).Faithful := CategoryTheory.Functor.Faithful.of_iso i
    haveI : (R ⋙ toEq P Qc G X).Full := CategoryTheory.Functor.Full.of_iso i
    haveI : R.Faithful := CategoryTheory.Functor.Faithful.of_comp R (toEq P Qc G X)
    haveI : R.Full := CategoryTheory.Functor.Full.of_comp_faithful R (toEq P Qc G X)
    haveI : R.EssSurj := ⟨fun N => by
      obtain ⟨L, hL, ⟨e⟩⟩ := d2 ((toEq P Qc G X).obj N) (N.qc _)
      obtain ⟨K, ⟨e'⟩⟩ := (evC_essImage hQc hiso Y L).2 hL
      exact ⟨K, ⟨(toEq P Qc G X).preimageIso ((i.app K).symm ≪≫
        (EquivariantObject.invariantPullback P π h).mapIso e' ≪≫ e)⟩⟩⟩
    haveI : R.IsEquivalence := { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }
    haveI : (hsS (CM P Qc (tr (actionSimplicial G X))) ⋙ hsR _).IsEquivalence := by rw [hsSR]; infer_instance
    haveI : (hsS (CM P Qc (tr (actionSimplicial G X)))).IsEquivalence :=
      CategoryTheory.Functor.isEquivalence_of_comp_right (hsS _) (hsR _)
    exact comp_eqv (hsR (CM P Qc (tr ((SimplicialObject.const C0).obj Y)))) R (hsS _)
  · intro A B f hf
    exact k3 A B f hf
end asm2
end OMA.P_mo_72025

namespace OMA.P_mo_72025
open OMA.S_mo_72025

lemma qcI (k : Type u) [Field k] (Z : Var k) (M N : Fi (modules k) Z) (e : M ≅ N) (h : IsQCoh Z M) : IsQCoh Z N :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent ((toScheme k).obj Z).ringCatSheaf)
    (X := (show SheafOfModules _ from M)) (Y := (show SheafOfModules _ from N)) e h

/-- the statement for one field, from the open geometric facts -/
theorem main_of (k : Type u) [Field k]
    (hS : EssentiallySmall.{u} (SimplicialObject (Var k)))
    (hQ : ∀ {Z Z' : Var k} (g : Z' ⟶ Z) (M : Fi (modules k) Z), IsQCoh Z M → IsQCoh Z' ((pb (modules k) g).obj M))
    (h1 : ∃ M, IsQCoh (𝟙_ (Var k)) M)
    (hD : ∀ (G X Y : Var k) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (h : IsPrincipalBundle (G := G) π),
      (∀ M N, IsQCoh Y M → IsQCoh Y N → Function.Bijective
        (fun φ : M ⟶ N => (EquivariantObject.invariantPullback (modules k) π h.invariant).map φ)) ∧
      ∀ N : EquivariantObject (modules k) G X, IsQCoh X N.obj → ∃ M, IsQCoh Y M ∧
        Nonempty ((EquivariantObject.invariantPullback (modules k) π h.invariant).obj M ≅ N)) :
    ∃ (V : Type (u + 1)) (_ : Category.{u} V) (_ : ModelCategory V)
      (J : SimplicialObject (Var k) ⥤ V) (_ : J.Full) (_ : J.Faithful)
      (Mod : Pseudofunctor (LocallyDiscrete Vᵒᵖ) Cat.{u, u + 1})
      (e : Pseudofunctor.StrongTrans
        ((SimplicialObject.const (Var k) ⋙ J).op.toPseudofunctor.comp Mod) (modules k)),
      (∀ X : Var k,
        (e.app (.mk (op X))).toFunctor.Full ∧ (e.app (.mk (op X))).toFunctor.Faithful ∧
        ∀ M, (e.app (.mk (op X))).toFunctor.essImage M ↔ IsQCoh X M) ∧
      (∀ (G X : Var k) [GrpObj G] [ModObj G X],
        ∃ E : Mod.obj (.mk (op (J.obj (actionSimplicial G X)))) ⥤ EquivariantObject (modules k) G X,
          E.Full ∧ E.Faithful ∧ (∀ M, E.essImage M ↔ IsQCoh X M.obj) ∧
          Nonempty (E ⋙ EquivariantObject.forget (modules k) G X ≅
            (Mod.map (J.map (fromConst (G := G) (X := X))).op.toLoc).toFunctor ⋙
              (e.app (.mk (op X))).toFunctor) ∧
          ∀ (Y : Var k) (f : X ⟶ Y) (hf : act G X ≫ f = snd G X ≫ f),
            Nonempty ((Mod.map (J.map (augmentation f hf)).op.toLoc).toFunctor ⋙ E ≅
              (e.app (.mk (op Y))).toFunctor ⋙ EquivariantObject.invariantPullback (modules k) f hf)) ∧
      (∀ (G X Y : Var k) [GrpObj G] [ModObj G X] (π : X ⟶ Y) (hπ : IsPrincipalBundle (G := G) π),
        WeakEquivalence (J.map (augmentation (G := G) π hπ.invariant))) ∧
      (∀ (A B : V) (f : A ⟶ B), WeakEquivalence f → (Mod.map f.op.toLoc).toFunctor.IsEquivalence) := by
  obtain ⟨V, i1, i2, J, i3, i4, Mod, e, a1, a2, a3, a4⟩ := assembly (modules k) (IsQCoh (k := k)) hQ (qcI k) h1
    (fun G X Y _ _ π _ => IsPrincipalBundle (G := G) π) (fun G X Y _ _ π h hπ => hD G X Y π hπ)
  exact ⟨V, i1, i2, J, i3, i4, Mod, e, a1, a2, fun G X Y _ _ π hπ => a3 G X Y π hπ.invariant hπ, a4⟩
end OMA.P_mo_72025
end RED

section MY
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
universe u
namespace OMA.P_mo_72025.W
section Co
open AlgebraicGeometry.Scheme.Modules
variable {X Y Z T : Scheme.{u}}

/-- morphisms of modules over a morphism of schemes -/
abbrev Co (f : X ⟶ Y) (B : Y.Modules) (A : X.Modules) := B ⟶ (pushforward f).obj A

noncomputable def cmp {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} (b : Co g C B) (a : Co f B A) : Co k C A :=
  b ≫ (pushforward g).map a ≫ (pushforwardComp f g).hom.app A ≫ (pushforwardCongr h).hom.app A

lemma cmp_app {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} (b : Co g C B) (a : Co f B A) (V : Z.Opens) :
    (cmp h b a).app V = b.app V ≫ a.app (g ⁻¹ᵁ V) ≫ A.presheaf.map (eqToHom (by subst h; rfl)).op := by
  simp only [cmp, Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app]
  erw [Category.id_comp]
  rfl

lemma cmp_app_rfl {f : X ⟶ Y} {g : Y ⟶ Z} {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} (b : Co g C B) (a : Co f B A) (V : Z.Opens) :
    (cmp rfl b a).app V = b.app V ≫ a.app (g ⁻¹ᵁ V) := by
  rw [cmp_app]
  have : A.presheaf.map (eqToHom (rfl : op (f ⁻¹ᵁ (g ⁻¹ᵁ V)) = _)) = 𝟙 _ := A.presheaf.map_id _
  erw [this, Category.comp_id]
  rfl

lemma cmp_assoc {f : X ⟶ Y} {g : Y ⟶ Z} {l : Z ⟶ T} {fg : X ⟶ Z} {gl : Y ⟶ T} {k : X ⟶ T}
    (h1 : f ≫ g = fg) (h2 : g ≫ l = gl) (h3 : fg ≫ l = k) (h4 : f ≫ gl = k)
    {D : T.Modules} {C : Z.Modules} {B : Y.Modules} {A : X.Modules} (c : Co l D C) (b : Co g C B) (a : Co f B A) :
    cmp h3 c (cmp h1 b a) = cmp h4 (cmp h2 c b) a := by
  subst h1 h2 h3
  refine hom_ext _ _ fun V => ?_
  have e1 : (cmp rfl c (cmp rfl b a)).app V = c.app V ≫ b.app (l ⁻¹ᵁ V) ≫ a.app (g ⁻¹ᵁ (l ⁻¹ᵁ V)) :=
    (cmp_app_rfl c (cmp rfl b a) V).trans (congrArg (c.app V ≫ ·) (cmp_app_rfl b a _))
  have e2 : (cmp h4 (cmp rfl c b) a).app V = (c.app V ≫ b.app (l ⁻¹ᵁ V)) ≫ a.app (g ⁻¹ᵁ (l ⁻¹ᵁ V)) ≫ 𝟙 _ :=
    (cmp_app h4 (cmp rfl c b) a V).trans (congrArg₂ (· ≫ ·) (cmp_app_rfl c b V)
      (congrArg (a.app (g ⁻¹ᵁ (l ⁻¹ᵁ V)) ≫ ·) (A.presheaf.map_id _)))
  exact e1.trans (Eq.trans (by ext x; rfl) e2.symm)

lemma pre_cmp {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C C' : Z.Modules} {B : Y.Modules}
    {A : X.Modules} (c : C' ⟶ C) (b : Co g C B) (a : Co f B A) :
    cmp h (c ≫ b : C' ⟶ _) a = c ≫ cmp h b a := Category.assoc _ _ _

lemma cmp_mid {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B B' : Y.Modules}
    {A : X.Modules} (b : Co g C B) (c : B ⟶ B') (a : Co f B' A) :
    cmp h (b ≫ (pushforward g).map c : C ⟶ _) a = cmp h b (c ≫ a : B ⟶ _) := by
  simp only [cmp, CategoryTheory.Functor.map_comp, Category.assoc]

/-- cocartesian morphisms -/
def Coc {g : Y ⟶ Z} {C : Z.Modules} {B : Y.Modules} (b : Co g C B) : Prop :=
  ∀ E : Y.Modules, Function.Bijective (fun a : B ⟶ E => (b ≫ (pushforward g).map a : C ⟶ _))

lemma Coc.uni {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} {b : Co g C B} (hb : Coc b) (d : Co k C A) : ∃ a : Co f B A, cmp h b a = d := by
  obtain ⟨a, ha⟩ := (hb _).2 (d ≫ (pushforwardCongr h).inv.app A ≫ (pushforwardComp f g).inv.app A)
  refine ⟨a, ?_⟩
  dsimp only at ha
  rw [cmp, ← Category.assoc, ha]
  simp

lemma Coc.can {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} {b : Co g C B} (hb : Coc b) {a a' : Co f B A} (e : cmp h b a = cmp h b a') : a = a' := by
  apply (hb _).1
  dsimp only
  rw [cmp, cmp, ← Category.assoc, ← Category.assoc b] at e
  exact (cancel_mono _).1 e

lemma cmp_post {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A A' : X.Modules} (b : Co g C B) (a : Co f B A) (c : A ⟶ A') :
    cmp h b (a ≫ (pushforward f).map c : B ⟶ _) = cmp h b a ≫ (pushforward k).map c := by
  have n1 := (pushforwardComp f g).hom.naturality c
  have n2 := (pushforwardCongr h).hom.naturality c
  simp only [Functor.comp_map] at n1
  simp only [cmp, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← n2, reassoc_of% n1]

lemma Coc.comp {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} {b : Co g C B} (hb : Coc b) {a : Co f B A} (ha : Coc a) : Coc (cmp h b a) := by
  intro E
  constructor
  · intro x y e
    dsimp only at e
    rw [← cmp_post, ← cmp_post] at e
    exact (ha _).1 (hb.can h e)
  · intro d
    obtain ⟨a1, h1⟩ := hb.uni h d
    obtain ⟨c, h2⟩ := (ha _).2 a1
    refine ⟨c, ?_⟩
    dsimp only at h2 ⊢
    rw [← cmp_post, h2, h1]

lemma Coc.of_comp {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (h : f ≫ g = k) {C : Z.Modules} {B : Y.Modules}
    {A : X.Modules} {b : Co g C B} (hb : Coc b) {a : Co f B A} (ha : Coc (cmp h b a)) : Coc a := by
  intro E
  constructor
  · intro x y e
    apply (ha _).1
    dsimp only at e ⊢
    rw [← cmp_post, ← cmp_post, e]
  · intro d
    obtain ⟨c, hc⟩ := (ha _).2 (cmp h b d)
    refine ⟨c, hb.can h ?_⟩
    dsimp only at hc ⊢
    rw [cmp_post, hc]

lemma Coc.iso {g : Y ⟶ Z} {C : Z.Modules} {B B' : Y.Modules} {b : Co g C B} (hb : Coc b) {b' : Co g C B'}
    (hb' : Coc b') : ∃ e : B ≅ B', b ≫ (pushforward g).map e.hom = b' := by
  obtain ⟨x, hx⟩ := (hb _).2 b'
  obtain ⟨y, hy⟩ := (hb' _).2 b
  dsimp only at hx hy
  refine ⟨⟨x, y, (hb _).1 ?_, (hb' _).1 ?_⟩, hx⟩
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hx, hy, CategoryTheory.Functor.map_id, Category.comp_id]
  · dsimp only
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hy, hx, CategoryTheory.Functor.map_id, Category.comp_id]

lemma Coc.isIso {g : Y ⟶ Z} {C : Z.Modules} {B B' : Y.Modules} {b : Co g C B} (hb : Coc b) {b' : Co g C B'}
    (hb' : Coc b') {x : B ⟶ B'} (hx : b ≫ (pushforward g).map x = b') : IsIso x := by
  obtain ⟨e, he⟩ := hb.iso hb'
  have : x = e.hom := (hb _).1 (hx.trans he.symm)
  rw [this]; infer_instance

lemma Coc.post {g : Y ⟶ Z} {C : Z.Modules} {B B' : Y.Modules} {b : Co g C B} (hb : Coc b) (x : B ⟶ B') [IsIso x] :
    Coc (b ≫ (pushforward g).map x : C ⟶ _) := by
  intro E
  have h1 : (fun a : B' ⟶ E => ((b ≫ (pushforward g).map x) ≫ (pushforward g).map a : C ⟶ _)) =
      (fun a : B ⟶ E => (b ≫ (pushforward g).map a : C ⟶ _)) ∘ (fun a : B' ⟶ E => x ≫ a) := by
    funext a; simp
  rw [h1]
  refine (hb E).comp ⟨fun a a' e => (cancel_epi x).1 e, fun a => ⟨inv x ≫ a, by simp⟩⟩

lemma Coc.pre {g : Y ⟶ Z} {C C' : Z.Modules} {B : Y.Modules} {b : Co g C B} (hb : Coc b) (x : C' ⟶ C) [IsIso x] :
    Coc (x ≫ b : C' ⟶ _) := by
  intro E
  have h1 : (fun a : B ⟶ E => ((x ≫ b) ≫ (pushforward g).map a : C' ⟶ _)) =
      (fun a : C ⟶ _ => x ≫ a) ∘ (fun a : B ⟶ E => (b ≫ (pushforward g).map a : C ⟶ _)) := by
    funext a; simp
  rw [h1]
  have h2 : Function.Bijective (fun a : C ⟶ (pushforward g).obj E => x ≫ a) :=
    ⟨fun a a' e => (cancel_epi x).1 e, fun a => ⟨inv x ≫ a, by simp⟩⟩
  exact h2.comp (hb E)

lemma coc_unit {g : Y ⟶ Z} {L : Z.Modules ⥤ Y.Modules} (adj : L ⊣ pushforward g) (C : Z.Modules) :
    Coc (g := g) (adj.homEquiv C (L.obj C) (𝟙 _)) := by
  intro E
  have h := (adj.homEquiv C E).bijective
  have h1 : ∀ a : L.obj C ⟶ E, adj.homEquiv C (L.obj C) (𝟙 _) ≫ (pushforward g).map a = adj.homEquiv C E a := by
    intro a
    rw [← Adjunction.homEquiv_naturality_right, Category.id_comp]
  constructor
  · intro a a' e
    apply h.1
    rw [← h1, ← h1]
    exact e
  · intro d
    obtain ⟨a, ha⟩ := h.2 d
    exact ⟨a, (h1 a).trans ha⟩

/-- the chosen pull back -/
noncomputable def pu (g : Y ⟶ Z) (C : Z.Modules) : Co g C ((Scheme.Modules.pullback g).obj C) :=
  (pullbackPushforwardAdjunction g).homEquiv _ _ (𝟙 _)

lemma coc_pu (g : Y ⟶ Z) (C : Z.Modules) : Coc (pu g C) := coc_unit _ C

noncomputable def rs (g : Y ⟶ Z) [IsOpenImmersion g] (C : Z.Modules) : Co g C (C.restrict g) :=
  (restrictAdjunction g).homEquiv _ _ (𝟙 _)

lemma rs_eq (g : Y ⟶ Z) [IsOpenImmersion g] (C : Z.Modules) : rs g C = (restrictAdjunction g).unit.app C :=
  Adjunction.homEquiv_id _ _

lemma coc_rs (g : Y ⟶ Z) [IsOpenImmersion g] (C : Z.Modules) : Coc (rs g C) := coc_unit _ C

lemma rs_nat (g : Y ⟶ Z) [IsOpenImmersion g] {C D : Z.Modules} (x : C ⟶ D) :
    x ≫ rs g D = rs g C ≫ (pushforward g).map ((restrictFunctor g).map x) := by
  rw [rs_eq, rs_eq]
  exact (restrictAdjunction g).unit.naturality x

lemma Coc.app_isIso {g : Y ⟶ Z} [IsOpenImmersion g] {C : Z.Modules} {B : Y.Modules} {b : Co g C B} (hb : Coc b)
    (V : Z.Opens) (hV : V ≤ g.opensRange) : IsIso (b.app V) := by
  obtain ⟨e, rfl⟩ := (coc_rs g C).iso hb
  rw [Hom.comp_app]
  have h1 : g ''ᵁ g ⁻¹ᵁ V = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact inf_eq_right.2 hV
  have : IsIso ((rs g C).app V) := by
    rw [rs_eq, restrictAdjunction_unit_app_app]
    have : homOfLE (g.image_preimage_le V) = eqToHom h1 := rfl
    rw [this]
    have : IsIso (eqToHom h1).op := inferInstance
    exact Functor.map_isIso _ _
  have : IsIso (((pushforward g).map e.hom).app V) := by
    exact Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso e.hom) _
  infer_instance

end Co
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section Co2
open AlgebraicGeometry.Scheme.Modules
variable {X Y Z T : Scheme.{u}}

lemma isIso_of_rs {M N : X.Modules} (φ : M ⟶ N) {ι : Type*} (W : ι → Scheme.{u}) (j : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (h : ∀ i, IsIso ((restrictFunctor (j i)).map φ)) : IsIso φ := by
  have h1 : IsIso ((toPresheaf X).map φ) := by
    let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
    let G : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
    let ψ : F ⟶ G := ⟨φ.mapPresheaf⟩
    have h2 : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map ψ.hom) := by
      intro x
      obtain ⟨i, y, rfl⟩ := hj x
      have := h i
      refine (NatIso.isIso_map_iff (restrictStalkNatIso (j i) y) φ).1 ?_
      have q1 : IsIso ((toPresheaf (W i)).map ((restrictFunctor (j i)).map φ)) := Functor.map_isIso _ _
      exact Functor.map_isIso (TopCat.Presheaf.stalkFunctor Ab.{u} y) _
    have h3 : IsIso ψ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψ
    exact (inferInstance : IsIso ((TopCat.Sheaf.forget Ab X).map ψ))
  exact isIso_of_reflects_iso φ (toPresheaf X)

/-- a morphism is an isomorphism if it is one after cocartesian lifts to an open cover -/
lemma isIso_local {M N : X.Modules} (φ : M ⟶ N) {ι : Type*} (W : ι → Scheme.{u}) (j : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (h : ∀ i, ∃ (B : (W i).Modules) (n : Co (j i) N B), Coc n ∧ Coc (g := j i) (φ ≫ n)) : IsIso φ := by
  refine isIso_of_rs φ W j hj fun i => ?_
  obtain ⟨B, n, h1, h2⟩ := h i
  obtain ⟨e, he⟩ := (coc_rs (j i) N).iso h1
  have h3 : rs (j i) M ≫ (pushforward (j i)).map ((restrictFunctor (j i)).map φ ≫ e.hom) = φ ≫ n := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← rs_nat, Category.assoc, he]
  have h4 := (coc_rs (j i) M).isIso h2 h3
  have h5 : (restrictFunctor (j i)).map φ = ((restrictFunctor (j i)).map φ ≫ e.hom) ≫ e.inv := by simp
  rw [h5]; infer_instance

lemma Coc.pre_iff_local {π : X ⟶ Y} {M : Y.Modules} {N : X.Modules} (e : Co π M N) {ι : Type*} (W : ι → Scheme.{u})
    (j : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (h : ∀ i, ∃ (B : (W i).Modules) (n : Co (j i) N B), Coc n ∧ Coc (cmp rfl e n)) : Coc e := by
  obtain ⟨a, ha⟩ := (coc_pu π M _).2 e
  dsimp only at ha
  have h1 : IsIso a := by
    refine isIso_local a W j hj fun i => ?_
    obtain ⟨B, n, h1, h2⟩ := h i
    refine ⟨B, n, h1, ?_⟩
    rw [← ha, cmp_mid] at h2
    exact (coc_pu π M).of_comp rfl h2
  rw [← ha]
  exact (coc_pu π M).post a

/-- base change for an open immersion -/
lemma bc_iso {U XU : Scheme.{u}} {f : X ⟶ Y} {i : U ⟶ Y} {j : XU ⟶ X} {fU : XU ⟶ U} [IsOpenImmersion i]
    [IsOpenImmersion j] (hr : ∀ x : X, f x ∈ i.opensRange → x ∈ j.opensRange) {w : XU ⟶ Y} (h1 : fU ≫ i = w)
    (h2 : j ≫ f = w) {N : X.Modules} {NU : XU.Modules} {KU : U.Modules} {κ : Co i ((pushforward f).obj N) KU}
    (hκ : Coc κ) {ν : Co j N NU} (hν : Coc ν) (ε : Co fU KU NU)
    (h : cmp h1 κ ε = cmp h2 (𝟙 _ : Co f ((pushforward f).obj N) N) ν) : IsIso ε := by
  rw [Hom.isIso_iff_isIso_app]
  intro V
  obtain ⟨V', hV', rfl⟩ : ∃ V' : Y.Opens, V' ≤ i.opensRange ∧ i ⁻¹ᵁ V' = V :=
    ⟨i ''ᵁ V, i.image_le_opensRange V, i.preimage_image_eq V⟩
  have a1 := hκ.app_isIso V' hV'
  have a2 := hν.app_isIso (f ⁻¹ᵁ V') (fun x hx => hr x (hV' hx))
  have e1 : (cmp h1 κ ε).app V' = (cmp h2 (𝟙 _ : Co f ((pushforward f).obj N) N) ν).app V' := by rw [h]
  rw [cmp_app, cmp_app] at e1
  have a3 : IsIso (NU.presheaf.map (eqToHom (by subst h1; rfl : w ⁻¹ᵁ V' = fU ⁻¹ᵁ (i ⁻¹ᵁ V'))).op) :=
    Functor.map_isIso _ _
  have a4 : IsIso (NU.presheaf.map (eqToHom (by subst h2; rfl : w ⁻¹ᵁ V' = j ⁻¹ᵁ (f ⁻¹ᵁ V'))).op) :=
    Functor.map_isIso _ _
  have a5 : IsIso (Hom.app (𝟙 ((pushforward f).obj N)) V') := by rw [Hom.id_app]; infer_instance
  have a6 : IsIso (κ.app V' ≫ ε.app (i ⁻¹ᵁ V') ≫ NU.presheaf.map (eqToHom (by subst h1; rfl : w ⁻¹ᵁ V' = fU ⁻¹ᵁ (i ⁻¹ᵁ V'))).op) := by
    refine Eq.mpr (congrArg (fun t => IsIso t) e1) ?_
    exact IsIso.comp_isIso' a5 (IsIso.comp_isIso' a2 a4)
  have a7 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ a1 a6
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ a3 a7

lemma rs_lim (g : Y ⟶ Z) [IsOpenImmersion g] : PreservesLimitsOfSize.{0, 0} (restrictFunctor g) := by
  have a1 : PreservesLimitsOfSize.{u, u} (toPresheaf Z) := inferInstance
  have a2 : PreservesLimitsOfSize.{u, u} (toPresheaf Y) := inferInstance
  have h1 : PreservesLimitsOfSize.{u, u} (restrictFunctor g ⋙ toPresheaf Y) := by
    have h2 : PreservesLimitsOfSize.{u, u} (toPresheaf Z ⋙ (Functor.whiskeringLeft _ _ Ab).obj g.opensFunctor.op) := by
      have a3 : PreservesLimitsOfSize.{u, u} ((Functor.whiskeringLeft Y.Opensᵒᵖ Z.Opensᵒᵖ Ab.{u}).obj g.opensFunctor.op) :=
        ⟨fun {J} _ => whiskeringLeft_preservesLimitsOfShape J _⟩
      exact comp_preservesLimits _ _
    exact h2
  have h3 : ReflectsLimitsOfSize.{u, u} (toPresheaf Y) := reflectsLimits_of_reflectsIsomorphisms
  have h4 : PreservesLimitsOfSize.{u, u} (restrictFunctor g) := preservesLimits_of_reflects_of_preserves _ (toPresheaf Y)
  exact preservesLimitsOfSize_shrink.{0, u, 0, u} _

end Co2
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section Desc
open AlgebraicGeometry.Scheme.Modules
variable {X Y GX : Scheme.{u}}

lemma coc_id0 (U : Scheme.{u}) (S : U.Modules) : Coc (g := 𝟙 U) ((pushforwardId U).inv.app S) := by
  intro E
  have h1 : ∀ a : S ⟶ E, (pushforwardId U).inv.app S ≫ (pushforward (𝟙 U)).map a = a ≫ (pushforwardId U).inv.app E :=
    fun a => ((pushforwardId U).inv.naturality a).symm
  constructor
  · intro a a' e
    dsimp only at e
    rw [h1, h1] at e
    exact (cancel_mono _).1 e
  · intro d
    exact ⟨d ≫ (pushforwardId U).hom.app E, by dsimp only; rw [h1]; simp⟩

lemma Coc.iso_of_id {U : Scheme.{u}} {S N : U.Modules} {x : Co (𝟙 U) S N} (hx : Coc x) : IsIso x := by
  obtain ⟨e, he⟩ := (coc_id0 U S).iso hx
  rw [← he]; infer_instance

variable {π : X ⟶ Y} {a p : GX ⟶ X} {ρ : GX ⟶ Y} (ha : a ≫ π = ρ) (hp : p ≫ π = ρ)
  {N : X.Modules} {P : GX.Modules} (ah : Co a N P) (ph : Co p N P)

/-- the invariant submodule of the push forward -/
noncomputable def EM : Y.Modules :=
  equalizer (cmp hp (𝟙 _ : Co π ((pushforward π).obj N) N) ph) (cmp ha (𝟙 _ : Co π ((pushforward π).obj N) N) ah)

noncomputable def e0 : Co π (EM ha hp ah ph) N := equalizer.ι _ _

lemma e0_eq : cmp hp (e0 ha hp ah ph) ph = cmp ha (e0 ha hp ah ph) ah := by
  have h := equalizer.condition (cmp hp (𝟙 _ : Co π ((pushforward π).obj N) N) ph)
    (cmp ha (𝟙 _ : Co π ((pushforward π).obj N) N) ah)
  rw [← pre_cmp, ← pre_cmp, Category.comp_id] at h
  exact h

lemma e0_univ {L : Y.Modules} (t : Co π L N) (h : cmp hp t ph = cmp ha t ah) :
    ∃ w : L ⟶ EM ha hp ah ph, w ≫ e0 ha hp ah ph = t := by
  refine ⟨equalizer.lift t ?_, equalizer.lift_ι _ _⟩
  rw [← pre_cmp, ← pre_cmp, Category.comp_id]
  exact h

/-- the restriction of the invariant submodule to an open subscheme has the same universal property -/
lemma eU_univ {U XU GXU : Scheme.{u}} {i : U ⟶ Y} {j : XU ⟶ X} {j' : GXU ⟶ GX} [IsOpenImmersion i]
    [IsOpenImmersion j] [IsOpenImmersion j'] {πU : XU ⟶ U} {ρU : GXU ⟶ U} {aU pU : GXU ⟶ XU}
    (hr1 : ∀ x : X, π x ∈ i.opensRange → x ∈ j.opensRange) (hr2 : ∀ x : GX, ρ x ∈ i.opensRange → x ∈ j'.opensRange)
    {w : XU ⟶ Y} (hw : πU ≫ i = w) (hw' : j ≫ π = w) {w2 : GXU ⟶ Y} (hw2 : ρU ≫ i = w2) (hw2' : j' ≫ ρ = w2)
    (haU : aU ≫ πU = ρU) (hpU : pU ≫ πU = ρU)
    {c1 c2 : GXU ⟶ X} (hc1 : aU ≫ j = c1) (hc1' : j' ≫ a = c1) (hc2 : pU ≫ j = c2) (hc2' : j' ≫ p = c2)
    {NU : XU.Modules} {PU : GXU.Modules} {ν : Co j N NU} (hν : Coc ν) {ψ : Co j' P PU} (hψ : Coc ψ)
    {aU' : Co aU NU PU} {pU' : Co pU NU PU} (ea : cmp hc1 ν aU' = cmp hc1' ah ψ) (ep : cmp hc2 ν pU' = cmp hc2' ph ψ) :
    ∃ (MU : U.Modules) (μ : Co i (EM ha hp ah ph) MU) (eU : Co πU MU NU), Coc μ ∧
      cmp hw μ eU = cmp hw' (e0 ha hp ah ph) ν ∧ Mono eU ∧
      ∀ (S : U.Modules) (t : Co πU S NU), cmp hpU t pU' = cmp haU t aU' → ∃ x : S ⟶ MU, x ≫ eU = t := by
  let K := (pushforward π).obj N
  let Q := (pushforward ρ).obj P
  let um : K ⟶ Q := cmp hp (𝟙 _ : Co π K N) ph
  let vm : K ⟶ Q := cmp ha (𝟙 _ : Co π K N) ah
  let R := restrictFunctor i
  have hR : PreservesLimitsOfSize.{0, 0} R := rs_lim i
  have hκ := coc_rs i K
  have hκQ := coc_rs i Q
  have hμ := coc_rs i (EM ha hp ah ph)
  obtain ⟨ε, hε⟩ := hκ.uni hw (cmp hw' (𝟙 _ : Co π K N) ν)
  obtain ⟨εQ, hεQ⟩ := hκQ.uni hw2 (cmp hw2' (𝟙 _ : Co ρ Q P) ψ)
  have iε : IsIso ε := bc_iso hr1 hw hw' hκ hν ε hε
  have iεQ : IsIso εQ := bc_iso hr2 hw2 hw2' hκQ hψ εQ hεQ
  let ι : EM ha hp ah ph ⟶ K := e0 ha hp ah ph
  have key : ∀ {b : GX ⟶ X} {bU : GXU ⟶ XU} (hb : b ≫ π = ρ) (hbU : bU ≫ πU = ρU) {c : GXU ⟶ X} (hc : bU ≫ j = c)
      (hc' : j' ≫ b = c) (bh : Co b N P) (bU' : Co bU NU PU) (_ : cmp hc ν bU' = cmp hc' bh ψ),
      R.map (cmp hb (𝟙 _ : Co π K N) bh : K ⟶ Q) ≫ εQ = cmp hbU ε bU' := by
    intro b bU hb hbU c hc hc' bh bU' eb
    have hcπ : c ≫ π = w2 := by rw [← hc', Category.assoc, hb, hw2']
    have hbw : bU ≫ w = w2 := by rw [← hw', ← Category.assoc, hc, hcπ]
    refine hκ.can hw2 ?_
    rw [← cmp_mid, ← rs_nat, pre_cmp, hεQ, ← pre_cmp, Category.comp_id,
      ← cmp_assoc hc' hb hcπ hw2', ← eb, cmp_assoc hc hw' hcπ hbw, ← hε, cmp_assoc hbU hw hw2 hbw]
  have hι : R.map ι ≫ ε = ((R.map ι ≫ ε : _ ⟶ (pushforward πU).obj NU)) := rfl
  let hl := isLimitForkMapOfIsLimit R (equalizer.condition um vm) (equalizerIsEqualizer um vm)
  have mι : Mono (R.map ι) := ⟨fun g h e => Fork.IsLimit.hom_ext hl e⟩
  refine ⟨_, rs i _, R.map ι ≫ ε, hμ, ?_, mono_comp _ _, ?_⟩
  · rw [← cmp_mid, ← rs_nat, pre_cmp, hε, ← pre_cmp, Category.comp_id]
  · intro S t ht
    have h1 : (t ≫ inv ε) ≫ ε = t := by simp
    have h2 : (t ≫ inv ε) ≫ R.map um = (t ≫ inv ε) ≫ R.map vm := by
      have k1 : R.map um ≫ εQ = cmp hpU ε pU' := key hp hpU hc2 hc2' ph pU' ep
      have k2 : R.map vm ≫ εQ = cmp haU ε aU' := key ha haU hc1 hc1' ah aU' ea
      rw [← cancel_mono εQ, Category.assoc (t ≫ inv ε), Category.assoc (t ≫ inv ε), k1, k2, ← pre_cmp, ← pre_cmp, h1, ht]
    obtain ⟨x, h3⟩ : ∃ x : S ⟶ R.obj (EM ha hp ah ph), x ≫ R.map ι = t ≫ inv ε :=
      ⟨Fork.IsLimit.lift hl (t ≫ inv ε) h2, Fork.IsLimit.lift_ι hl⟩
    refine ⟨x, ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ε) h3).trans h1)

/-- local descent along a trivialised action -/
theorem desc_local {U XU GXU GGX : Scheme.{u}} {i : U ⟶ Y} {j : XU ⟶ X} {j' : GXU ⟶ GX} [IsOpenImmersion i]
    [IsOpenImmersion j] [IsOpenImmersion j'] {πU : XU ⟶ U} {ρU : GXU ⟶ U} {aU pU : GXU ⟶ XU}
    (hr1 : ∀ x : X, π x ∈ i.opensRange → x ∈ j.opensRange) (hr2 : ∀ x : GX, ρ x ∈ i.opensRange → x ∈ j'.opensRange)
    (hw : πU ≫ i = j ≫ π) (hw2 : ρU ≫ i = j' ≫ ρ) (haU : aU ≫ πU = ρU) (hpU : pU ≫ πU = ρU)
    (hc1 : aU ≫ j = j' ≫ a) (hc2 : pU ≫ j = j' ≫ p) (hah : Coc ah) (hph : Coc ph)
    {m q r : GGX ⟶ GX} (hd1 : m ≫ p = r ≫ p) (hd2 : q ≫ p = r ≫ a) (hd3 : m ≫ a = q ≫ a)
    {K : GGX.Modules} {κm : Co m P K} {κr : Co r P K} {lam : Co q P K} (hκr : Coc κr)
    (e1 : cmp hd1 ph κm = cmp rfl ph κr) (e2 : cmp hd2 ph lam = cmp rfl ah κr) (e3 : cmp hd3 ah κm = cmp rfl ah lam)
    {s : U ⟶ X} {s' : U ⟶ XU} {γ : XU ⟶ GX} (hs : s ≫ π = i) (hs' : s' ≫ πU = 𝟙 U) (hγa : γ ≫ a = j)
    (hγp : γ ≫ p = πU ≫ s) {δ : GXU ⟶ GGX} (hδr : δ ≫ r = pU ≫ γ) (hδq : δ ≫ q = j') (hδm : δ ≫ m = aU ≫ γ) :
    (∃ (S : U.Modules) (σ : Co s N S), Coc σ ∧ Coc (cmp hs (e0 ha hp ah ph) σ)) ∧
      ∃ (NU : XU.Modules) (ν : Co j N NU), Coc ν ∧ Coc (cmp rfl (e0 ha hp ah ph) ν) := by
  have hσ := coc_pu s N
  have hν := coc_rs j N
  have hψ := coc_rs j' P
  obtain ⟨aU', haU'⟩ := hν.uni hc1 (cmp rfl ah (rs j' P))
  obtain ⟨pU', hpU'⟩ := hν.uni hc2 (cmp rfl ph (rs j' P))
  obtain ⟨τ, hτ⟩ := hah.uni hγa (rs j N)
  have cτ : Coc τ := hah.of_comp hγa (by rw [hτ]; exact hν)
  obtain ⟨t, ht⟩ := hσ.uni hγp.symm (cmp rfl ph τ)
  have ct : Coc t := hσ.of_comp hγp.symm (by rw [ht]; exact hph.comp rfl cτ)
  obtain ⟨χ, hχ⟩ := hκr.uni hδr (cmp rfl τ pU')
  have f1a : (pU ≫ γ) ≫ a = j' ≫ p := by rw [Category.assoc, hγa, hc2]
  have f2a : (aU ≫ γ) ≫ a = j' ≫ a := by rw [Category.assoc, hγa, hc1]
  have c1 : cmp hδq lam χ = rs j' P := by
    refine hph.can (rfl : j' ≫ p = _) ?_
    have q1 : δ ≫ r ≫ a = j' ≫ p := by rw [← hd2, ← Category.assoc, hδq]
    rw [cmp_assoc hδq hd2 rfl q1, e2, ← cmp_assoc hδr rfl f1a q1, hχ, cmp_assoc rfl hγa f1a hc2, hτ, hpU']
  have c2 : cmp hδm κm χ = cmp rfl τ aU' := by
    refine hah.can f2a ?_
    have q1 : δ ≫ q ≫ a = j' ≫ a := by rw [← Category.assoc, hδq]
    rw [cmp_assoc hδm hd3 f2a q1, e3, ← cmp_assoc hδq rfl rfl q1, c1, cmp_assoc rfl hγa f2a hc1, hτ, haU']
  have c3 : cmp hpU t pU' = cmp haU t aU' := by
    refine hσ.can (rfl : ρU ≫ s = _) ?_
    have q1 : pU ≫ γ ≫ p = ρU ≫ s := by rw [hγp, ← Category.assoc, hpU]
    have q2 : aU ≫ γ ≫ p = ρU ≫ s := by rw [hγp, ← Category.assoc, haU]
    have q3 : (pU ≫ γ) ≫ p = ρU ≫ s := by rw [Category.assoc, q1]
    have q4 : (aU ≫ γ) ≫ p = ρU ≫ s := by rw [Category.assoc, q2]
    have q5 : δ ≫ r ≫ p = ρU ≫ s := by rw [← Category.assoc, hδr, q3]
    rw [cmp_assoc hpU hγp.symm rfl q1, cmp_assoc haU hγp.symm rfl q2, ht, ← cmp_assoc rfl rfl q3 q1,
      ← cmp_assoc rfl rfl q4 q2, ← hχ, ← c2, cmp_assoc hδr rfl q3 q5, cmp_assoc hδm hd1 q4 q5, e1]
  obtain ⟨MU, μ, eU, hμ, heU, mU, univ⟩ := eU_univ ha hp ah ph hr1 hr2 hw rfl hw2 rfl haU hpU hc1 rfl hc2 rfl hν hψ
    haU' hpU'
  obtain ⟨x, hx⟩ := univ _ t c3
  obtain ⟨y, hy⟩ := (hμ _).2 (cmp hs (e0 ha hp ah ph) (pu s N))
  dsimp only at hy
  have hyt : y ≫ t = eU := by
    refine hμ.can hw ?_
    have q1 : (γ ≫ p) ≫ π = j ≫ π := by rw [hγp, Category.assoc, hs, hw]
    have q2 : γ ≫ ρ = j ≫ π := by rw [← ha, ← Category.assoc, hγa]
    rw [← cmp_mid, hy, ← cmp_assoc hγp.symm hs q1 hw, ht, cmp_assoc rfl hp q1 q2, e0_eq, ← cmp_assoc hγa ha rfl q2, hτ, heU]
  have hyx : y ≫ x = 𝟙 _ := by
    rw [← cancel_mono eU, Category.assoc, hx, hyt, Category.id_comp]
  have hxy : x ≫ y = 𝟙 _ := by
    have hz : (x ≫ y) ≫ t = t := by rw [Category.assoc, hyt, hx]
    have h1 : Coc (cmp hs' t (pu s' _)) := ct.comp hs' (coc_pu s' _)
    have h2 := h1.iso_of_id
    rw [← cancel_mono (cmp hs' t (pu s' _)), ← pre_cmp, hz, Category.id_comp]
  have iy : IsIso y := ⟨x, hyx, hxy⟩
  refine ⟨⟨_, _, hσ, ?_⟩, _, _, hν, ?_⟩
  · rw [← hy]; exact hμ.post y
  · rw [← heU, ← hyt]
    exact hμ.comp hw (ct.pre y)

end Desc
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section QC
open AlgebraicGeometry.Scheme.Modules

lemma final_map {X Y : Scheme.{u}} (f : X ⟶ Y) : (Opens.map f.base).Final := by
  refine ⟨fun d => ?_⟩
  have : HasTerminal (StructuredArrow d (Opens.map f.base)) := by
    refine IsTerminal.hasTerminal (X := StructuredArrow.mk (Y := (⊤ : Opens Y)) (homOfLE le_top : d ⟶ (Opens.map f.base).obj ⊤)) ?_
    exact IsTerminal.ofUniqueHom (fun A => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _))
      (fun A m => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
  exact isConnected_of_hasTerminal _

noncomputable def presIso' {X : Scheme.{u}} {M N : SheafOfModules.{u} X.ringCatSheaf} (a : M ⟶ N) (b : N ⟶ M)
    (h1 : a ≫ b = 𝟙 _) (h2 : b ≫ a = 𝟙 _) (P : M.Presentation) : N.Presentation :=
  haveI : IsIso a := ⟨b, h1, h2⟩
  SheafOfModules.Presentation.ofIsIso.{u, u, u} a P

noncomputable def presIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (P : SheafOfModules.Presentation M) :
    SheafOfModules.Presentation N :=
  presIso' (X := X) (M := M) (N := N) e.hom e.inv e.hom_inv_id e.inv_hom_id P

noncomputable def presMap {X Y : Scheme.{u}} (F : SheafOfModules.{u} Y.ringCatSheaf ⥤ SheafOfModules.{u} X.ringCatSheaf)
    (h : PreservesColimitsOfSize.{u, u} F) (η : SheafOfModules.unit X.ringCatSheaf ≅ F.obj (SheafOfModules.unit _))
    {M : SheafOfModules.{u} Y.ringCatSheaf} (P : M.Presentation) : (F.obj M).Presentation := P.map F η

noncomputable def presOver' {T : TopCat.{u}} (U : Opens T) (R : TopCat.Sheaf RingCat.{u} T)
    {M : SheafOfModules.{u} (U.sheafRestrict.obj R)} (P : M.Presentation) :
    ((U.sheafOfModulesEquivOver R).inverse.obj M).Presentation := by
  have h : PreservesColimitsOfSize.{u, u} (U.sheafOfModulesEquivOver R).inverse :=
    (U.sheafOfModulesEquivOver R).symm.toAdjunction.leftAdjoint_preservesColimits
  exact P.map (U.sheafOfModulesEquivOver R).inverse (Opens.sheafOfModulesEquivOverInverseUnit U R).symm

noncomputable def presOver {X : Scheme.{u}} (U : X.Opens) {M : SheafOfModules.{u} (U : Scheme.{u}).ringCatSheaf}
    (P : M.Presentation) : (((overEquiv U).inverse).obj M).Presentation :=
  presOver' (T := X.toPresheafedSpace.1) U X.ringCatSheaf P

noncomputable def overIso {X : Scheme.{u}} (U : X.Opens) (M : X.Modules) :
    (overEquiv U).inverse.obj (M.restrict U.ι) ≅ SheafOfModules.over (R := X.ringCatSheaf) M U :=
  ((overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M).symm) ≪≫ ((overEquiv U).unitIso.app _).symm

lemma ra {X Y : Scheme.{u}} (f : X ⟶ Y) : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
  exact (pullbackPushforwardAdjunction f).isRightAdjoint

noncomputable def unitPull {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf := by
  have h2 := final_map f
  have h3 := ra f
  have h4 : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := by
    apply +allowSynthFailures SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
  exact ⟨SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom, h4.out.choose, h4.out.choose_spec.1, h4.out.choose_spec.2⟩

noncomputable def presPull {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules} (P : SheafOfModules.Presentation M) :
    SheafOfModules.Presentation ((Scheme.Modules.pullback f).obj M) := by
  have h1 : PreservesColimitsOfSize.{u, u} (Scheme.Modules.pullback f) :=
    (pullbackPushforwardAdjunction f).leftAdjoint_preservesColimits
  exact presMap (X := X) (Y := Y) (Scheme.Modules.pullback f) h1 (unitPull f).symm P

lemma qc_of_opens {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) (hU : IsOpenCover U)
    (P : ∀ i, SheafOfModules.Presentation (M.restrict (U i).ι)) : M.IsQuasicoherent := by
  refine SheafOfModules.QuasicoherentData.isQuasicoherent (R := X.ringCatSheaf) (M := M)
    ({ I := ι, X := U, coversTop := ?_, presentation := fun i => ?_ } : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) M)
  · rw [Opens.coversTop_iff]; exact hU
  · exact SheafOfModules.Presentation.ofIsIso.{u, u, u} (overIso (U i) M).hom (presOver (U i) (P i))

lemma qc_of_cover {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (W : ι → Scheme.{u}) (j : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (P : ∀ i, Nonempty (SheafOfModules.Presentation (M.restrict (j i)))) : M.IsQuasicoherent := by
  refine qc_of_opens M (fun i => (j i).opensRange) ?_ fun i => ?_
  · rw [IsOpenCover, eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := hj x
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · exact presIso (((restrictFunctorComp (j i).isoOpensRange.inv (j i)).symm ≪≫
      restrictFunctorCongr (by simp)).app M) (presentationRestrict (j i).isoOpensRange.inv (P i).some)

lemma qc_local {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (W : ι → Scheme.{u}) (j : ∀ i, W i ⟶ X)
    [∀ i, IsOpenImmersion (j i)] (hj : ∀ x : X, ∃ i, x ∈ (j i).opensRange)
    (h : ∀ i, (M.restrict (j i)).IsQuasicoherent) : M.IsQuasicoherent := by
  have key := fun i => (haveI := h i; exists_affineOpenCover_presentation (M.restrict (j i)))
  choose 𝒰 h𝒰 using key
  refine qc_of_cover M (ι := Σ i, (𝒰 i).I₀) (fun a => _) (fun a => (𝒰 a.1).f a.2 ≫ j a.1) ?_ ?_
  · intro x
    obtain ⟨i, y, rfl⟩ := hj x
    obtain ⟨z, hz⟩ := (𝒰 i).covers y
    exact ⟨⟨i, (𝒰 i).idx y⟩, z, (congrArg (j i) hz : _)⟩
  · intro a
    exact ⟨presIso ((restrictFunctorComp _ _).app M).symm (h𝒰 a.1 a.2).some⟩

lemma qc_pull {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (h : M.IsQuasicoherent) :
    ((Scheme.Modules.pullback f).obj M).IsQuasicoherent := by
  obtain ⟨ι, U, P, hU, -⟩ := exists_isOpenCover_presentation M
  refine qc_of_opens _ (fun i => f ⁻¹ᵁ U i) ?_ fun i => ?_
  · rw [IsOpenCover, eq_top_iff]
    intro x _
    have : f x ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 this
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · let e : (Scheme.Modules.pullback (f ∣_ U i)).obj (M.restrict (U i).ι) ≅
        ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U i).ι :=
      (Scheme.Modules.pullback (f ∣_ U i)).mapIso ((restrictFunctorIsoPullback (U i).ι).app M) ≪≫
        (pullbackComp _ _).app M ≪≫ (pullbackCongr (morphismRestrict_ι f (U i))).app M ≪≫
        ((pullbackComp _ _).app M).symm ≪≫ ((restrictFunctorIsoPullback (f ⁻¹ᵁ U i).ι).app _).symm
    exact presIso e (presPull _ (P i))

lemma qc_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (X := (show SheafOfModules _ from M)) (Y := (show SheafOfModules _ from N)) e h

lemma qc_pt (R : CommRingCat.{u}) : ∃ M : (Spec R).Modules, M.IsQuasicoherent := ⟨tilde (ModuleCat.of R R), inferInstance⟩

end QC
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section Glob
open AlgebraicGeometry.Scheme.Modules
variable {X Y GX GGX : Scheme.{u}}

/-- a local trivialisation, as a diagram of schemes -/
structure LT (π : X ⟶ Y) (a p : GX ⟶ X) (ρ : GX ⟶ Y) (m q r : GGX ⟶ GX) where
  U : Scheme.{u}
  XU : Scheme.{u}
  GXU : Scheme.{u}
  i : U ⟶ Y
  j : XU ⟶ X
  j' : GXU ⟶ GX
  oi : IsOpenImmersion i
  oj : IsOpenImmersion j
  oj' : IsOpenImmersion j'
  πU : XU ⟶ U
  ρU : GXU ⟶ U
  aU : GXU ⟶ XU
  pU : GXU ⟶ XU
  s : U ⟶ X
  s' : U ⟶ XU
  gm : XU ⟶ GX
  dl : GXU ⟶ GGX
  hr1 : ∀ x : X, π x ∈ i.opensRange → x ∈ j.opensRange
  hr2 : ∀ x : GX, ρ x ∈ i.opensRange → x ∈ j'.opensRange
  hw : πU ≫ i = j ≫ π
  hw2 : ρU ≫ i = j' ≫ ρ
  haU : aU ≫ πU = ρU
  hpU : pU ≫ πU = ρU
  hc1 : aU ≫ j = j' ≫ a
  hc2 : pU ≫ j = j' ≫ p
  hs : s ≫ π = i
  hs' : s' ≫ πU = 𝟙 U
  hga : gm ≫ a = j
  hgp : gm ≫ p = πU ≫ s
  hdr : dl ≫ r = pU ≫ gm
  hdq : dl ≫ q = j'
  hdm : dl ≫ m = aU ≫ gm

variable {π : X ⟶ Y} {a p : GX ⟶ X} {ρ : GX ⟶ Y} (ha : a ≫ π = ρ) (hp : p ≫ π = ρ)
  {m q r : GGX ⟶ GX} (hd1 : m ≫ p = r ≫ p) (hd2 : q ≫ p = r ≫ a) (hd3 : m ≫ a = q ≫ a)
  {N : X.Modules} {P : GX.Modules} (ah : Co a N P) (ph : Co p N P)

/-- the cocycle condition -/
def Cocy : Prop := ∃ (K : GGX.Modules) (κm : Co m P K) (κr : Co r P K) (lam : Co q P K), Coc κr ∧
  cmp hd1 ph κm = cmp rfl ph κr ∧ cmp hd2 ph lam = cmp rfl ah κr ∧ cmp hd3 ah κm = cmp rfl ah lam

variable (hah : Coc ah) (hph : Coc ph) (hK : Cocy hd1 hd2 hd3 ah ph)
  (hL : ∀ y : Y, ∃ L : LT π a p ρ m q r, haveI := L.oi; y ∈ L.i.opensRange)

include hah hph hK in
lemma LT.loc (L : LT π a p ρ m q r) :
    (∃ (S : L.U.Modules) (σ : Co L.s N S), Coc σ ∧ Coc (cmp L.hs (e0 ha hp ah ph) σ)) ∧
      ∃ (NU : L.XU.Modules) (ν : Co L.j N NU), Coc ν ∧ Coc (cmp rfl (e0 ha hp ah ph) ν) := by
  haveI := L.oi
  haveI := L.oj
  haveI := L.oj'
  obtain ⟨K, κm, κr, lam, h1, h2, h3, h4⟩ := hK
  exact desc_local ha hp ah ph L.hr1 L.hr2 L.hw L.hw2 L.haU L.hpU L.hc1 L.hc2 hah hph hd1 hd2 hd3 h1 h2 h3 h4
    L.hs L.hs' L.hga L.hgp L.hdr L.hdq L.hdm

include hah hph hK hL in
theorem e0_coc : Coc (e0 ha hp ah ph) := by
  choose L hL using hL
  haveI := fun y => (L y).oi
  haveI := fun y => (L y).oj
  exact Coc.pre_iff_local _ (fun y : Y => (L y).XU) (fun y => (L y).j)
    (fun x => ⟨π x, (L (π x)).hr1 x (hL (π x))⟩)
    (fun y => ((L y).loc ha hp hd1 hd2 hd3 ah ph hah hph hK).2)

include hah hph hK hL in
theorem univ_of_coc {M : Y.Modules} {e : Co π M N} (he : Coc e) (heq : cmp hp e ph = cmp ha e ah) :
    (∀ (L : Y.Modules) (t : Co π L N), cmp hp t ph = cmp ha t ah → ∃ w : L ⟶ M, w ≫ e = t) ∧ Mono e := by
  obtain ⟨w1, hw1⟩ := e0_univ ha hp ah ph e heq
  have h1 : IsIso w1 := by
    choose L hL using hL
    haveI := fun y => (L y).oi
    refine isIso_local w1 (fun y : Y => (L y).U) (fun y => (L y).i) (fun y => ⟨y, hL y⟩) fun y => ?_
    obtain ⟨S, σ, h2, h3⟩ := ((L y).loc ha hp hd1 hd2 hd3 ah ph hah hph hK).1
    refine ⟨S, _, h3, ?_⟩
    rw [← pre_cmp, hw1]
    exact he.comp _ h2
  have h2 : Mono (e0 ha hp ah ph) := equalizer.ι_mono
  refine ⟨fun L t ht => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := e0_univ ha hp ah ph t ht
    exact ⟨w ≫ inv w1, by rw [← hw1, Category.assoc, IsIso.inv_hom_id_assoc, hw]⟩
  · rw [← hw1]; exact mono_comp _ _

include hah hph hK hL in
theorem e0_qc (hN : N.IsQuasicoherent) : (EM ha hp ah ph).IsQuasicoherent := by
  choose L hL using hL
  haveI := fun y => (L y).oi
  refine qc_local _ (ι := Y) (fun y => (L y).U) (fun y => (L y).i) (fun y => ⟨y, hL y⟩) fun y => ?_
  obtain ⟨S, σ, h2, h3⟩ := ((L y).loc ha hp hd1 hd2 hd3 ah ph hah hph hK).1
  obtain ⟨e1, -⟩ := (coc_pu (L y).s N).iso h2
  obtain ⟨e2, -⟩ := h3.iso (coc_rs (L y).i (EM ha hp ah ph))
  exact qc_iso (e1 ≪≫ e2) (qc_pull _ _ hN)

end Glob
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section Small

def LI : MorphismProperty Scheme.{u} := fun _ _ f => IsLocalIso f
def LF : MorphismProperty Scheme.{u} := fun _ _ f => LocallyOfFiniteType f

lemma LI_mul : (LI.{u}).IsMultiplicative :=
  (inferInstance : MorphismProperty.IsMultiplicative (C := Scheme.{u}) (fun _ _ f => IsLocalIso f))
lemma LI_loc : IsZariskiLocalAtSource LI.{u} :=
  (inferInstance : IsZariskiLocalAtSource (fun _ _ f => IsLocalIso f))
lemma LF_iso : (LF.{u}).RespectsIso :=
  MorphismProperty.RespectsIso.mk _ (fun e f hf => (haveI : LocallyOfFiniteType f := hf; inferInstance : LocallyOfFiniteType (e.hom ≫ f)))
    (fun e f hf => (haveI : LocallyOfFiniteType f := hf; inferInstance : LocallyOfFiniteType (f ≫ e.hom)))

/-- a presentation of a compact separated scheme over `S` by affine schemes -/
def Pres {S : Scheme.{u}} {A : Type u} [Category.{u} A] (F : A ⥤ Over S)
    (d : Σ (R U : A), (R ⟶ U) × (R ⟶ U)) (X : Over S) : Prop :=
  ∃ (p : (F.obj d.2.1).left ⟶ X.left) (_ : p ≫ X.hom = (F.obj d.2.1).hom)
    (w : (F.map d.2.2.1).left ≫ p = (F.map d.2.2.2).left ≫ p), Nonempty (IsColimit (Cofork.ofπ p w))

lemma Pres.iso {S : Scheme.{u}} {A : Type u} [Category.{u} A] {F : A ⥤ Over S}
    {d : Σ (R U : A), (R ⟶ U) × (R ⟶ U)} {X X' : Over S} (h : Pres F d X) (h' : Pres F d X') :
    Nonempty (X ≅ X') := by
  obtain ⟨p, hp, w, ⟨c⟩⟩ := h
  obtain ⟨p', hp', w', ⟨c'⟩⟩ := h'
  let e : X.left ≅ X'.left := c.coconePointUniqueUpToIso c'
  have he : p ≫ e.hom = p' := c.comp_coconePointUniqueUpToIso_hom c' WalkingParallelPair.one
  refine ⟨Over.isoMk e ?_⟩
  refine Cofork.IsColimit.hom_ext c ?_
  change p ≫ e.hom ≫ X'.hom = p ≫ X.hom
  rw [← Category.assoc, he, hp, hp']

def FL : MorphismProperty Scheme.{u} := fun _ _ f => Flat f

lemma FL_id : (FL.{u}).ContainsIdentities := ⟨fun X => (inferInstance : Flat (𝟙 X))⟩
lemma LF_id : (LF.{u}).ContainsIdentities := ⟨fun X => (inferInstance : LocallyOfFiniteType (𝟙 X))⟩
lemma FL_loc : IsZariskiLocalAtSource FL.{u} := by
  have h : HasRingHomProperty (FL.{u}) RingHom.Flat := (inferInstance : HasRingHomProperty (@Flat.{u}) RingHom.Flat)
  infer_instance
lemma LF_loc : IsZariskiLocalAtSource LF.{u} := by
  have h : HasRingHomProperty (LF.{u}) RingHom.FiniteType :=
    (inferInstance : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType)
  infer_instance

lemma li_flat {U X : Scheme.{u}} (p : U ⟶ X) (h : IsLocalIso p) : Flat p ∧ LocallyOfFiniteType p := by
  have i1 := FL_id.{u}
  have i2 := LF_id.{u}
  have i3 := FL_loc.{u}
  have i4 := LF_loc.{u}
  exact ⟨IsLocalIso.le_of_isZariskiLocalAtSource FL _ _ p h, IsLocalIso.le_of_isZariskiLocalAtSource LF _ _ p h⟩

lemma aff_hom {U X : Scheme.{u}} (p : U ⟶ X) [IsAffine U] [X.IsSeparated] : IsAffineHom p := by
  have h1 : IsAffineHom (p ≫ terminal.from X) := inferInstance
  have h2 : IsSeparated (terminal.from X) := inferInstance
  exact IsAffineHom.of_comp p (terminal.from X)

lemma aff_cov (X : Scheme.{u}) [CompactSpace X] [X.IsSeparated] : ∃ (U : Scheme.{u}) (p : U ⟶ X),
    IsAffine U ∧ IsAffine (pullback p p) ∧ EffectiveEpi p ∧ LocallyOfFiniteType p := by
  have i1 := LI_mul.{u}
  have i2 := LI_loc.{u}
  have i3 : (LI.{u}).ContainsIdentities := i1.toContainsIdentities
  obtain ⟨U, p, h1, h2, h3⟩ := X.exists_hom_isAffine_of_isZariskiLocalAtSource LI
  obtain ⟨h4, h5⟩ := li_flat p h2
  have h6 : IsAffineHom p := aff_hom p
  have h7 : QuasiCompact p := inferInstance
  exact ⟨U, p, h3, inferInstance, inferInstance, h5⟩

lemma pres_exists {S : Scheme.{u}} {A : Type u} [Category.{u} A] (F : A ⥤ Over S) [F.Full]
    (hF : ∀ {Y : Scheme.{u}} (y : Y ⟶ S), IsAffine Y → LocallyOfFiniteType y → ∃ a, Nonempty (F.obj a ≅ Over.mk y))
    {X : Scheme.{u}} (x : X ⟶ S) [CompactSpace X] [X.IsSeparated] [LocallyOfFiniteType x] : ∃ d, Pres F d (Over.mk x) := by
  obtain ⟨U, p, h1, h2, h3, h4⟩ := aff_cov X
  have hU : LocallyOfFiniteType (p ≫ x) := inferInstance
  have h5 : LocallyOfFiniteType (pullback.fst p p) := inferInstance
  have hR : LocallyOfFiniteType (pullback.fst p p ≫ p ≫ x) := inferInstance
  obtain ⟨a, ⟨ea⟩⟩ := hF (p ≫ x) h1 hU
  obtain ⟨b, ⟨eb⟩⟩ := hF (pullback.fst p p ≫ p ≫ x) h2 hR
  let f : Over.mk (pullback.fst p p ≫ p ≫ x) ⟶ Over.mk (p ≫ x) := Over.homMk (pullback.fst p p) rfl
  let g : Over.mk (pullback.fst p p ≫ p ≫ x) ⟶ Over.mk (p ≫ x) :=
    Over.homMk (pullback.snd p p) (by simp [← pullback.condition_assoc])
  obtain ⟨f', hf'⟩ := F.map_surjective (eb.hom ≫ f ≫ ea.inv)
  obtain ⟨g', hg'⟩ := F.map_surjective (eb.hom ≫ g ≫ ea.inv)
  have k1 : (F.map f').left ≫ ea.hom.left = eb.hom.left ≫ pullback.fst p p := by
    have : F.map f' ≫ ea.hom = eb.hom ≫ f := by rw [hf']; simp
    exact congrArg (fun t => t.left) this
  have k2 : (F.map g').left ≫ ea.hom.left = eb.hom.left ≫ pullback.snd p p := by
    have : F.map g' ≫ ea.hom = eb.hom ≫ g := by rw [hg']; simp
    exact congrArg (fun t => t.left) this
  let el : (F.obj a).left ≅ U := (Over.forget _).mapIso ea
  let er : (F.obj b).left ≅ pullback p p := (Over.forget _).mapIso eb
  have k1' : (F.map f').left ≫ el.hom = er.hom ≫ pullback.fst p p := k1
  have k2' : (F.map g').left ≫ el.hom = er.hom ≫ pullback.snd p p := k2
  have hw : (F.map f').left ≫ (el.hom ≫ p) = (F.map g').left ≫ (el.hom ≫ p) := by
    rw [← Category.assoc, k1', ← Category.assoc, k2', Category.assoc, Category.assoc, pullback.condition]
  have hc := isColimitCoforkOfEffectiveEpi p _ (pullback.isLimit p p)
  have hx : (el.hom ≫ p) ≫ x = (F.obj a).hom := by
    rw [Category.assoc]; exact Over.w ea.hom
  have j1 : pullback.fst p p ≫ el.inv = er.inv ≫ (F.map f').left := by
    rw [Iso.comp_inv_eq, Category.assoc, k1', Iso.inv_hom_id_assoc]
  have j2 : pullback.snd p p ≫ el.inv = er.inv ≫ (F.map g').left := by
    rw [Iso.comp_inv_eq, Category.assoc, k2', Iso.inv_hom_id_assoc]
  have hs : ∀ s : Cofork (F.map f').left (F.map g').left,
      pullback.fst p p ≫ el.inv ≫ s.π = pullback.snd p p ≫ el.inv ≫ s.π := by
    intro s
    rw [← Category.assoc, j1, ← Category.assoc, j2, Category.assoc, Category.assoc]
    exact congrArg (er.inv ≫ ·) s.condition
  have hd : ∀ s : Cofork (F.map f').left (F.map g').left, ∃ d : X ⟶ s.pt, p ≫ d = el.inv ≫ s.π := fun s =>
    ⟨hc.desc (Cofork.ofπ (el.inv ≫ s.π) (hs s)), hc.fac (Cofork.ofπ (el.inv ≫ s.π) (hs s)) WalkingParallelPair.one⟩
  choose d hd using hd
  refine ⟨⟨b, a, f', g'⟩, el.hom ≫ p, hx, hw, ⟨Cofork.IsColimit.mk _ d ?_ ?_⟩⟩
  · intro s
    change (el.hom ≫ p) ≫ d s = s.π
    rw [Category.assoc, hd]
    exact el.hom_inv_id_assoc _
  · intro s m hm
    have hm' : (el.hom ≫ p) ≫ m = s.π := hm
    have h9 : p ≫ m = p ≫ d s := by
      rw [hd, ← hm', Category.assoc, Iso.inv_hom_id_assoc]
    exact Cofork.IsColimit.hom_ext hc h9

/-- the affine objects of finite type -/
abbrev AF (S : Scheme.{u}) := (LF.{u}).CostructuredArrow ⊤ Scheme.Spec S

lemma small_full {S : Scheme.{u}} (hS : S.IsSeparated) (P : ObjectProperty (Over S))
    (hP : ∀ X, P X → CompactSpace X.left ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom) :
    EssentiallySmall.{u} P.FullSubcategory := by
  have i1 := LF_iso.{u}
  have : EssentiallySmall.{u} (AF S) := essentiallySmall_costructuredArrow_Spec _ (fun _ _ _ h => h)
  let F0 : AF S ⥤ Over S := MorphismProperty.CostructuredArrow.toOver LF Scheme.Spec S ⋙ MorphismProperty.Over.forget LF ⊤ S
  let F : SmallModel.{u} (AF S) ⥤ Over S := (equivSmallModel (AF S)).inverse ⋙ F0
  have hF0 : F0.Full := inferInstance
  have hFf : F.Full := inferInstance
  have hF : ∀ {Y : Scheme.{u}} (y : Y ⟶ S), IsAffine Y → LocallyOfFiniteType y → ∃ a, Nonempty (F.obj a ≅ Over.mk y) := by
    intro Y y h1 h2
    have h3 : LocallyOfFiniteType (Y.isoSpec.inv ≫ y) := inferInstance
    let a0 : AF S := MorphismProperty.CostructuredArrow.mk ⊤ (F := Scheme.Spec) (A := op Γ(Y, ⊤)) (Y.isoSpec.inv ≫ y) h3
    let e0 : F0.obj a0 ≅ Over.mk y := Over.isoMk Y.isoSpec.symm rfl
    exact ⟨(equivSmallModel (AF S)).functor.obj a0, ⟨F0.mapIso ((equivSmallModel (AF S)).unitIso.symm.app a0) ≪≫ e0⟩⟩
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have key : ∀ X : P.FullSubcategory, ∃ d, Pres F d X.obj := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hP _ X.property
    have h4 : Scheme.IsSeparated X.obj.left := by
      refine ⟨?_⟩
      rw [← terminal.comp_from X.obj.hom]
      infer_instance
    exact pres_exists F hF X.obj.hom
  choose d hd using key
  refine small_of_injective (β := Σ (R U : SmallModel.{u} (AF S)), (R ⟶ U) × (R ⟶ U))
    (f := fun s => d ((fromSkeleton _).obj s)) ?_
  intro s t hst
  have h1 := hd ((fromSkeleton _).obj s)
  have h2 := hd ((fromSkeleton _).obj t)
  dsimp only at hst
  rw [← hst] at h2
  obtain ⟨e⟩ := h1.iso h2
  rw [← toSkeleton_fromSkeleton_obj s, ← toSkeleton_fromSkeleton_obj t]
  exact congr_toSkeleton_of_iso (P.isoMk e)

lemma small_simp (C : Type (u + 1)) [Category.{u} C] [EssentiallySmall.{u} C] :
    EssentiallySmall.{u} (SimplicialObject C) :=
  EssentiallySmall.mk' (S := SimplexCategoryᵒᵖ ⥤ SmallModel.{u} C) ((equivSmallModel C).congrRight)

end Small
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section Alg
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G X U : C} [MonObj G]
  (ac : G ⊗ X ⟶ X) (φ : G ⊗ U ⟶ X)

/-- the unit section of the trivial bundle -/
def sec' : U ⟶ G ⊗ U := lift (toUnit _ ≫ η[G]) (𝟙 U)
def gam : G ⊗ U ⟶ G ⊗ X := lift (fst _ _) (snd _ _ ≫ sec' ≫ φ)
def del : G ⊗ (G ⊗ U) ⟶ G ⊗ (G ⊗ X) := lift (fst _ _) (snd _ _ ≫ gam φ)
def aU : G ⊗ (G ⊗ U) ⟶ G ⊗ U := (α_ G G U).inv ≫ μ[G] ▷ U

lemma sec'_snd : (sec' : U ⟶ G ⊗ U) ≫ snd _ _ = 𝟙 U := by simp [sec']
lemma aU_snd : (aU : G ⊗ (G ⊗ U) ⟶ G ⊗ U) ≫ snd _ _ = snd _ _ ≫ snd _ _ := by simp [aU]

lemma gam_eq : gam φ = lift (fst _ _) (snd _ _ ≫ sec') ≫ G ◁ φ := by
  ext <;> simp [gam]

lemma aU_unit : lift (fst _ _) (snd _ _ ≫ sec') ≫ (aU : G ⊗ (G ⊗ U) ⟶ G ⊗ U) = 𝟙 _ := by
  ext
  · have h : lift (fst _ _) (snd _ _ ≫ sec') ≫ (α_ G G U).inv ≫ fst _ _ = lift (fst G U) (toUnit _ ≫ η[G]) := by
      ext <;> simp [sec']
    simp only [aU, Category.assoc, whiskerRight_fst, Category.id_comp]
    rw [reassoc_of% h]
    exact MonObj.lift_comp_one_right _ _
  · simp [aU, sec']

variable (h : μ[G] ▷ U ≫ φ = (α_ G G U).hom ≫ G ◁ φ ≫ ac)
include h

lemma aU_φ : aU ≫ φ = G ◁ φ ≫ ac := by
  rw [aU, Category.assoc, h, Iso.inv_hom_id_assoc]

lemma gam_ac : gam φ ≫ ac = φ := by
  rw [gam_eq, Category.assoc, ← aU_φ ac φ h, ← Category.assoc, aU_unit, Category.id_comp]

omit h in
lemma gam_snd : gam φ ≫ snd _ _ = snd _ _ ≫ sec' ≫ φ := by simp [gam]

omit h in
lemma del_snd : del φ ≫ snd _ _ = snd _ _ ≫ gam φ := by simp [del]

lemma del_q : del φ ≫ G ◁ ac = G ◁ φ := by
  ext
  · simp [del]
  · simp only [del, Category.assoc, whiskerLeft_snd, lift_snd_assoc]
    rw [gam_ac ac φ h]

omit h in
lemma del_m : del φ ≫ (α_ G G X).inv ≫ μ[G] ▷ X = aU ≫ gam φ := by
  ext
  · have h1 : del φ ≫ (α_ G G X).inv ≫ fst _ _ = (α_ G G U).inv ≫ fst _ _ := by
      ext <;> simp [del, gam]
    simp only [Category.assoc, whiskerRight_fst, gam, lift_fst, aU]
    rw [reassoc_of% h1]
  · simp [del, gam, aU]

omit h [MonObj G] in
lemma pb_whisker {A B : C} (f : A ⟶ B) : IsPullback (G ◁ f) (snd _ _) (snd _ _) f := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst _ _) s.snd) ?_ ?_ ?_⟩⟩
  · intro s
    ext
    · simp
    · simpa using s.condition.symm
  · intro s; simp
  · intro s m h1 h2
    ext
    · simp [← h1]
    · simpa using h2

end Alg
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
section PuComp
open AlgebraicGeometry.Scheme.Modules
variable {X Y Z : Scheme.{u}}

lemma pu_eq (g : Y ⟶ Z) (C : Z.Modules) : pu g C = (pullbackPushforwardAdjunction g).unit.app C :=
  Adjunction.homEquiv_id _ _

lemma pu_nat (g : Y ⟶ Z) {C D : Z.Modules} (x : C ⟶ D) :
    x ≫ pu g D = pu g C ≫ (pushforward g).map ((Scheme.Modules.pullback g).map x) := by
  rw [pu_eq, pu_eq]
  exact (pullbackPushforwardAdjunction g).unit.naturality x

lemma pu_comp (f : X ⟶ Y) (g : Y ⟶ Z) (C : Z.Modules) :
    cmp rfl (pu g C) (pu f ((Scheme.Modules.pullback g).obj C)) =
      pu (f ≫ g) C ≫ (pushforward (f ≫ g)).map ((pullbackComp f g).inv.app C) := by
  have h := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
      (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv C
  rw [conjugateEquiv_pullbackComp_inv] at h
  rw [pu_eq, pu_eq, pu_eq, ← h, Adjunction.comp_unit_app]
  refine hom_ext _ _ fun V => ?_
  rw [cmp_app_rfl]
  rfl

end PuComp
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
open OMA.S_mo_72025
section Gen
open AlgebraicGeometry.Scheme.Modules
variable {X Y Z : Scheme.{u}}

lemma g_pre (g : Y ⟶ Z) {C C' : Z.Modules} {N : Y.Modules} (c : C' ⟶ C) (x : (Scheme.Modules.pullback g).obj C ⟶ N) :
    c ≫ pu g C ≫ (pushforward g).map x = pu g C' ≫ (pushforward g).map ((Scheme.Modules.pullback g).map c ≫ x) := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc, pu_nat]

lemma g_comp (f : X ⟶ Y) (g : Y ⟶ Z) {C : Z.Modules} {N : Y.Modules} {K : X.Modules}
    (x : (Scheme.Modules.pullback g).obj C ⟶ N) (y : (Scheme.Modules.pullback f).obj N ⟶ K) :
    cmp rfl (pu g C ≫ (pushforward g).map x : Co g C N) (pu f N ≫ (pushforward f).map y : Co f N K) =
      pu (f ≫ g) C ≫ (pushforward (f ≫ g)).map ((pullbackComp f g).inv.app C ≫ (Scheme.Modules.pullback f).map x ≫ y) := by
  refine (cmp_mid _ _ _ _).trans ?_
  refine (congrArg (cmp rfl (pu g C)) (g_pre f x y)).trans ?_
  refine (cmp_post _ _ _ _).trans ?_
  refine (congrArg (· ≫ (pushforward (f ≫ g)).map _) (pu_comp f g C)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (pu (f ≫ g) C ≫ ·) ((pushforward (f ≫ g)).map_comp _ _).symm

end Gen

section GenP
open Pseudofunctor.LocallyDiscreteOpToCat
variable {C0 : Type (u + 1)} [Category.{u} C0] (P : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{u, u + 1})

lemma gp1 {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (l : Z' ⟶ X) (h : g ≫ f = l) (M : Fi P X) :
    (cI P g f l h M).hom ≫ (pb P g).map (𝟙 ((pb P f).obj M)) ≫ (cI P g f l h M).inv = 𝟙 _ := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

lemma gp2 {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (l : Z' ⟶ X) (h : g ≫ f = l) (M : Fi P X) {K : Fi P Z'}
    (z : (pb P l).obj M ⟶ K) :
    (cI P g f l h M).hom ≫ (pb P g).map (𝟙 ((pb P f).obj M)) ≫ (cI P g f l h M).inv ≫ z = z := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]

lemma gp3 {Z' Z X : C0} (g : Z' ⟶ Z) (f : Z ⟶ X) (l : Z' ⟶ X) (h : g ≫ f = l) (M : Fi P X) :
    (cI P g f l h M).hom ≫ (pb P g).map (𝟙 ((pb P f).obj M)) ≫ 𝟙 _ = (cI P g f l h M).hom := by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

lemma gp4 {Z W : C0} {N : Fi P Z} {a p : W ⟶ Z} (θ : (pb P a).obj N ⟶ (pb P p).obj N) {V : C0} (g : V ⟶ W)
    (l1 l2 : V ⟶ Z) (h1 : g ≫ a = l1) (h2 : g ≫ p = l2) {K : Fi P V} (z : (pb P l2).obj N ⟶ K) :
    (cI P g a l1 h1 N).hom ≫ (pb P g).map θ ≫ (cI P g p l2 h2 N).inv ≫ z = pullHom θ g l1 l2 h1 h2 ≫ z := by
  have h : pullHom θ g l1 l2 h1 h2 = (cI P g a l1 h1 N).hom ≫ (pb P g).map θ ≫ (cI P g p l2 h2 N).inv := rfl
  rw [h, Category.assoc, Category.assoc]

lemma gp5 {Z W : C0} {N : Fi P Z} {a p : W ⟶ Z} (θ : (pb P a).obj N ⟶ (pb P p).obj N) {V : C0} (g : V ⟶ W)
    (l1 l2 : V ⟶ Z) (h1 : g ≫ a = l1) (h2 : g ≫ p = l2) :
    (cI P g a l1 h1 N).hom ≫ (pb P g).map θ ≫ (cI P g p l2 h2 N).inv = pullHom θ g l1 l2 h1 h2 := rfl

lemma iso_flip {K : Type*} [Category K] {A B C C' : K} (e : A ≅ B) (z : A ⟶ C') (v : C' ⟶ C) (w : B ⟶ C) :
    z ≫ v = e.hom ≫ w ↔ w = (e.inv ≫ z) ≫ v := by
  rw [Category.assoc, Iso.eq_inv_comp]; exact eq_comm

variable [CartesianMonoidalCategory C0] {G X : C0} [GrpObj G] [ModObj G X]
lemma inv_map {Y : C0} (π : X ⟶ Y) (hf : act G X ≫ π = CartesianMonoidalCategory.snd G X ≫ π) {M N : Fi P Y} (φ : M ⟶ N) :
    ((EquivariantObject.invariantPullback P π hf).map φ).hom = (pb P π).map φ := rfl
lemma inv_iso' {Y : C0} (π : X ⟶ Y) (hf : act G X ≫ π = CartesianMonoidalCategory.snd G X ≫ π) (M : Fi P Y) {K : Fi P (MonoidalCategoryStruct.tensorObj G X)}
    (z : (pb P (CartesianMonoidalCategory.snd G X)).obj ((pb P π).obj M) ⟶ K) :
    ((EquivariantObject.invariantPullback P π hf).obj M).iso.hom ≫ z =
      ((cI P (act G X) π (act G X ≫ π) rfl M).inv ≫ (cI P (CartesianMonoidalCategory.snd G X) π (act G X ≫ π) hf.symm M).hom) ≫ z := rfl
lemma eqv_ext {M N : EquivariantObject P G X} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  (EquivariantObject.Hom.mk.injEq _ _ _ _).mpr h

end GenP

section Ifc
open AlgebraicGeometry.Scheme.Modules
variable {k : Type u} [Field k]

/-- the scheme morphism of a morphism of varieties -/
noncomputable abbrev sm {Z' Z : Var k} (g : Z' ⟶ Z) : Z'.obj.left ⟶ Z.obj.left := g.hom.left

def oM {Z : Var k} (M : Fi (modules k) Z) : Z.obj.left.Modules := M
def oh {Z : Var k} {M N : Fi (modules k) Z} (x : M ⟶ N) : oM M ⟶ oM N := x
def ho {Z : Var k} {M N : Fi (modules k) Z} (x : oM M ⟶ oM N) : M ⟶ N := x

lemma oh_comp {Z : Var k} {M N K : Fi (modules k) Z} (x : M ⟶ N) (y : N ⟶ K) : oh (x ≫ y) = oh x ≫ oh y := rfl
lemma oh_id {Z : Var k} (M : Fi (modules k) Z) : oh (𝟙 M) = 𝟙 (oM M) := rfl

lemma oh_pb {Z' Z : Var k} (g : Z' ⟶ Z) {M N : Fi (modules k) Z} (x : M ⟶ N) :
    oh ((pb (modules k) g).map x) = (Scheme.Modules.pullback (sm g)).map (oh x) := rfl

lemma cI_oh {Z' Z X : Var k} (g : Z' ⟶ Z) (f : Z ⟶ X) (M : Fi (modules k) X) :
    oh (cI (modules k) g f (g ≫ f) rfl M).hom = (pullbackComp (sm g) (sm f)).inv.app (oM M) := by
  have h := (modules k).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc
  have h1 : (cI (modules k) g f (g ≫ f) rfl M).hom =
      ((modules k).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app M :=
    congrArg (fun t => t.hom.toNatTrans.app M) h
  rw [h1]
  exact Category.id_comp ((pullbackComp (sm g) (sm f)).inv.app (oM M))

/-- the adjoint transpose -/
noncomputable def T {Z' Z : Var k} (g : Z' ⟶ Z) {M : Fi (modules k) Z} {N : Fi (modules k) Z'}
    (x : (pb (modules k) g).obj M ⟶ N) : Co (sm g) (oM M) (oM N) :=
  pu (sm g) (oM M) ≫ (pushforward (sm g)).map (oh x)

lemma T_bij {Z' Z : Var k} (g : Z' ⟶ Z) (M : Fi (modules k) Z) (N : Fi (modules k) Z') :
    Function.Bijective (T g : ((pb (modules k) g).obj M ⟶ N) → Co (sm g) (oM M) (oM N)) :=
  coc_pu (sm g) (oM M) (oM N)

lemma T_coc {Z' Z : Var k} (g : Z' ⟶ Z) {M : Fi (modules k) Z} {N : Fi (modules k) Z'}
    (x : (pb (modules k) g).obj M ⟶ N) (h : IsIso x) : Coc (T g x) := by
  haveI : IsIso (C := Z'.obj.left.Modules) (X := (Scheme.Modules.pullback (sm g)).obj (oM M)) (Y := oM N) (oh x) := h
  exact Coc.post (coc_pu (sm g) (oM M)) (B' := oM N) (oh x)

lemma T_pre {Z' Z : Var k} (g : Z' ⟶ Z) {M M' : Fi (modules k) Z} {N : Fi (modules k) Z'}
    (c : M' ⟶ M) (x : (pb (modules k) g).obj M ⟶ N) :
    (oh c ≫ T g x : Co (sm g) (oM M') (oM N)) = T g ((pb (modules k) g).map c ≫ x) :=
  g_pre (sm g) (C := oM M) (C' := oM M') (N := oM N) (oh c) (oh x)

lemma T_comp {Z' Z X : Var k} (g : Z' ⟶ Z) (f : Z ⟶ X) (l : Z' ⟶ X) (h : g ≫ f = l)
    (h' : sm g ≫ sm f = sm l) {M : Fi (modules k) X} {N : Fi (modules k) Z} {K : Fi (modules k) Z'}
    (x : (pb (modules k) f).obj M ⟶ N) (y : (pb (modules k) g).obj N ⟶ K) (z : (pb (modules k) l).obj M ⟶ K)
    (hz : (cI (modules k) g f l h M).hom ≫ (pb (modules k) g).map x ≫ y = z) :
    cmp h' (T f x) (T g y) = T l z := by
  subst h
  subst hz
  refine (g_comp (sm g) (sm f) (C := oM M) (N := oM N) (K := oM K) (oh x) (oh y)).trans ?_
  exact congrArg (fun t : (Scheme.Modules.pullback (sm (g ≫ f))).obj (oM M) ⟶
      (Scheme.Modules.pullback (sm g)).obj ((Scheme.Modules.pullback (sm f)).obj (oM M)) =>
    pu (sm (g ≫ f)) (oM M) ≫ (pushforward (sm (g ≫ f))).map
      (t ≫ (Scheme.Modules.pullback (sm g)).map (Y := oM N) (oh x) ≫ (oh y : (Scheme.Modules.pullback (sm g)).obj (oM N) ⟶ oM K)))
    (cI_oh g f M).symm

end Ifc

section Alg2
open MonoidalCategory CartesianMonoidalCategory MonObj Pseudofunctor.LocallyDiscreteOpToCat
open AlgebraicGeometry.Scheme.Modules
variable {k : Type u} [Field k] {G X Y : Var k} [GrpObj G] [ModObj G X]

/-- the two cocartesian maps of an equivariant module -/
noncomputable def phN (N : EquivariantObject (modules k) G X) :
    Co (sm (snd G X)) (oM N.obj) (oM ((pb (modules k) (snd G X)).obj N.obj)) := T (snd G X) (𝟙 _)
noncomputable def ahN (N : EquivariantObject (modules k) G X) :
    Co (sm (act G X)) (oM N.obj) (oM ((pb (modules k) (snd G X)).obj N.obj)) := T (act G X) N.iso.hom

omit [GrpObj G] [ModObj G X] in
lemma cocy_core {V W Z : Var k} (a p : W ⟶ Z) (m q r : V ⟶ W) (k1 : m ≫ p = r ≫ p) (k2 : q ≫ p = r ≫ a)
    (k3 : m ≫ a = q ≫ a) {M : Fi (modules k) Z} (θ : (pb (modules k) a).obj M ⟶ (pb (modules k) p).obj M)
    (hc : pullHom θ m (q ≫ a) (r ≫ p) k3 k1 =
      pullHom θ q (q ≫ a) (r ≫ a) rfl k2 ≫ pullHom θ r (r ≫ a) (r ≫ p) rfl rfl)
    (h1 : sm m ≫ sm p = sm r ≫ sm p) (h2 : sm q ≫ sm p = sm r ≫ sm a) (h3 : sm m ≫ sm a = sm q ≫ sm a) :
    Cocy h1 h2 h3 (T a θ) (T p (𝟙 ((pb (modules k) p).obj M))) := by
  let θr := pullHom θ r (r ≫ a) (r ≫ p) rfl rfl
  let θm := pullHom θ m (q ≫ a) (r ≫ p) k3 k1
  refine ⟨oM ((pb (modules k) (r ≫ p)).obj M), T m (cI (modules k) m p (r ≫ p) k1 M).inv,
    T r (cI (modules k) r p (r ≫ p) rfl M).inv, T q ((cI (modules k) q p (r ≫ a) k2 M).inv ≫ θr),
    T_coc r _ (Iso.isIso_inv _), ?_, ?_, ?_⟩
  · exact (T_comp m p (r ≫ p) k1 h1 (𝟙 _) (cI (modules k) m p (r ≫ p) k1 M).inv (𝟙 _) (gp1 (modules k) m p (r ≫ p) k1 M)).trans
      (T_comp r p (r ≫ p) rfl rfl (𝟙 _) (cI (modules k) r p (r ≫ p) rfl M).inv (𝟙 _) (gp1 (modules k) r p (r ≫ p) rfl M)).symm
  · exact (T_comp q p (r ≫ a) k2 h2 (𝟙 _) ((cI (modules k) q p (r ≫ a) k2 M).inv ≫ θr) θr (gp2 (modules k) q p (r ≫ a) k2 M θr)).trans
      (T_comp r a (r ≫ a) rfl rfl θ (cI (modules k) r p (r ≫ p) rfl M).inv θr (gp5 (modules k) θ r (r ≫ a) (r ≫ p) rfl rfl)).symm
  · exact (T_comp m a (q ≫ a) k3 h3 θ (cI (modules k) m p (r ≫ p) k1 M).inv θm (gp5 (modules k) θ m (q ≫ a) (r ≫ p) k3 k1)).trans
      (T_comp q a (q ≫ a) rfl rfl θ ((cI (modules k) q p (r ≫ a) k2 M).inv ≫ θr) θm
        ((gp4 (modules k) θ q (q ≫ a) (r ≫ a) rfl k2 θr).trans hc.symm)).symm

lemma cocy_N (N : EquivariantObject (modules k) G X)
    (h1 : sm ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm (snd G X) = sm (snd G (G ⊗ X)) ≫ sm (snd G X))
    (h2 : sm (G ◁ act G X) ≫ sm (snd G X) = sm (snd G (G ⊗ X)) ≫ sm (act G X))
    (h3 : sm ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm (act G X) = sm (G ◁ act G X) ≫ sm (act G X)) :
    Cocy h1 h2 h3 (ahN N) (phN N) := by
  have k1 : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ snd G X = snd G (G ⊗ X) ≫ snd G X := by simp
  have k2 : G ◁ act G X ≫ snd G X = snd G (G ⊗ X) ≫ act G X := by simp
  have k3 : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ act G X = G ◁ act G X ≫ act G X := by simp [act]
  exact cocy_core (act G X) (snd G X) ((α_ G G X).inv ≫ μ[G] ▷ X) (G ◁ act G X) (snd G (G ⊗ X)) k1 k2 k3
    N.iso.hom N.cocycle h1 h2 h3

variable (π : X ⟶ Y) (hf : act G X ≫ π = snd G X ≫ π)

/-- the equivariant structure of `π^* M`, in terms of `cI` -/
lemma inv_iso (M : Fi (modules k) Y) :
    ((EquivariantObject.invariantPullback (modules k) π hf).obj M).iso.hom =
      (cI (modules k) (act G X) π (act G X ≫ π) rfl M).inv ≫ (cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom := rfl

lemma inv_eq (M : Fi (modules k) Y) (h1 : sm (snd G X) ≫ sm π = sm (act G X) ≫ sm π) :
    cmp h1 (T π (𝟙 ((pb (modules k) π).obj M))) (phN ((EquivariantObject.invariantPullback (modules k) π hf).obj M)) =
      cmp rfl (T π (𝟙 ((pb (modules k) π).obj M))) (ahN ((EquivariantObject.invariantPullback (modules k) π hf).obj M)) := by
  exact (T_comp (snd G X) π (act G X ≫ π) hf.symm h1 _ _ (cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom
      (gp3 (modules k) (snd G X) π (act G X ≫ π) hf.symm M)).trans
    (T_comp (act G X) π (act G X ≫ π) rfl rfl _ _ (cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom
      (gp2 (modules k) (act G X) π (act G X ≫ π) rfl M (cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom)).symm

/-- a morphism to an equivariant module is equivariant if its transpose is invariant -/
lemma comm_iff (M : Fi (modules k) Y) (N : EquivariantObject (modules k) G X)
    (h1 : sm (snd G X) ≫ sm π = sm (act G X) ≫ sm π) (c : (pb (modules k) π).obj M ⟶ N.obj) :
    cmp h1 (T π c) (phN N) = cmp rfl (T π c) (ahN N) ↔
      (pb (modules k) (act G X)).map c ≫ N.iso.hom =
        ((EquivariantObject.invariantPullback (modules k) π hf).obj M).iso.hom ≫ (pb (modules k) (snd G X)).map c := by
  have e1 : cmp h1 (T π c) (phN N) = T (act G X ≫ π)
      ((cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom ≫ (pb (modules k) (snd G X)).map c) :=
    T_comp (snd G X) π (act G X ≫ π) hf.symm h1 _ _ _ (congrArg (_ ≫ ·) (Category.comp_id _))
  have e2 : cmp rfl (T π c) (ahN N) = T (act G X ≫ π)
      ((cI (modules k) (act G X) π (act G X ≫ π) rfl M).hom ≫ (pb (modules k) (act G X)).map c ≫ N.iso.hom) :=
    T_comp (act G X) π (act G X ≫ π) rfl rfl _ _ _ rfl
  have e3 := iso_flip (cI (modules k) (act G X) π (act G X ≫ π) rfl M) (cI (modules k) (snd G X) π (act G X ≫ π) hf.symm M).hom
    ((pb (modules k) (snd G X)).map c) ((pb (modules k) (act G X)).map c ≫ N.iso.hom)
  have e4 := inv_iso' (modules k) π hf M ((pb (modules k) (snd G X)).map c)
  constructor
  · intro h
    exact (e3.1 ((T_bij _ _ _).1 (e1.symm.trans (h.trans e2)))).trans e4.symm
  · intro h
    have e5 := e3.2 (h.trans e4)
    exact e1.trans ((congrArg (T (act G X ≫ π)) e5).trans e2.symm)

variable (h1 : sm (snd G X) ≫ sm π = sm (act G X) ≫ sm π)
  (hL : ∀ y : Y.obj.left, ∃ L : LT (sm π) (sm (act G X)) (sm (snd G X)) (sm (act G X) ≫ sm π)
    (sm ((α_ G G X).inv ≫ μ[G] ▷ X)) (sm (G ◁ act G X)) (sm (snd G (G ⊗ X))), haveI := L.oi; y ∈ L.i.opensRange)
  (k1 : sm ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm (snd G X) = sm (snd G (G ⊗ X)) ≫ sm (snd G X))
  (k2 : sm (G ◁ act G X) ≫ sm (snd G X) = sm (snd G (G ⊗ X)) ≫ sm (act G X))
  (k3 : sm ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm (act G X) = sm (G ◁ act G X) ≫ sm (act G X))
include h1 hL k1 k2 k3

theorem ff_core (N : Fi (modules k) Y) :
    (∀ (L : Fi (modules k) Y) (t : Co (sm π) (oM L) (oM ((pb (modules k) π).obj N))),
      cmp h1 t (phN ((EquivariantObject.invariantPullback (modules k) π hf).obj N)) =
        cmp rfl t (ahN ((EquivariantObject.invariantPullback (modules k) π hf).obj N)) →
      ∃ w : oM L ⟶ oM N, w ≫ T π (𝟙 ((pb (modules k) π).obj N)) = t) ∧ Mono (T π (𝟙 ((pb (modules k) π).obj N))) := by
  let N1 := (EquivariantObject.invariantPullback (modules k) π hf).obj N
  have hc := cocy_N N1 k1 k2 k3
  obtain ⟨u1, u2⟩ := univ_of_coc (ha := rfl) (hp := h1) k1 k2 k3 (ahN N1) (phN N1) (T_coc _ _ (Iso.isIso_hom _))
    (T_coc _ _ (IsIso.id _)) hc hL (T_coc π (𝟙 ((pb (modules k) π).obj N)) (IsIso.id _)) (inv_eq π hf N h1)
  exact ⟨fun L t ht => u1 (oM L) t ht, u2⟩

omit h1 hL k1 k2 k3 in
lemma key_T {M N : Fi (modules k) Y} (φ : M ⟶ N) :
    (oh φ ≫ T π (𝟙 ((pb (modules k) π).obj N)) : Co (sm π) (oM M) _) = T π ((pb (modules k) π).map φ) :=
  (T_pre π φ _).trans (congrArg (T π) (Category.comp_id _))

theorem ff_core2 (M N : Fi (modules k) Y) :
    (∀ φ ψ : M ⟶ N, (pb (modules k) π).map φ = (pb (modules k) π).map ψ → φ = ψ) ∧
    ∀ c : (pb (modules k) π).obj M ⟶ (pb (modules k) π).obj N,
      (pb (modules k) (act G X)).map c ≫ ((EquivariantObject.invariantPullback (modules k) π hf).obj N).iso.hom =
        ((EquivariantObject.invariantPullback (modules k) π hf).obj M).iso.hom ≫ (pb (modules k) (snd G X)).map c →
      ∃ φ : M ⟶ N, (pb (modules k) π).map φ = c := by
  obtain ⟨u1, u2⟩ := ff_core π hf h1 hL k1 k2 k3 N
  refine ⟨fun φ ψ h => ?_, fun c hc => ?_⟩
  · exact u2.right_cancellation (oh φ) (oh ψ) ((key_T π φ).trans ((congrArg (T π) h).trans (key_T π ψ).symm))
  · obtain ⟨w, hw⟩ := u1 M (T π c)
      ((comm_iff π hf M ((EquivariantObject.invariantPullback (modules k) π hf).obj N) h1 c).2 hc)
    exact ⟨ho w, (T_bij π _ _).1 ((key_T π (ho w)).symm.trans hw)⟩

theorem hD_ff (M N : Fi (modules k) Y) : Function.Bijective
    (fun φ : M ⟶ N => (EquivariantObject.invariantPullback (modules k) π hf).map φ) := by
  obtain ⟨u1, u2⟩ := ff_core2 π hf h1 hL k1 k2 k3 M N
  constructor
  · intro φ ψ h
    exact u1 φ ψ (congrArg (fun t => t.hom) h)
  · intro f
    obtain ⟨φ, hφ⟩ := u2 f.hom f.comm
    exact ⟨φ, eqv_ext (modules k) ((inv_map (modules k) π hf φ).trans hφ)⟩

theorem es_core (N : EquivariantObject (modules k) G X) (hN : (oM N.obj).IsQuasicoherent) :
    ∃ (M : Fi (modules k) Y) (c : (pb (modules k) π).obj M ⟶ N.obj), (oM M).IsQuasicoherent ∧ IsIso c ∧
      cmp h1 (T π c) (phN N) = cmp rfl (T π c) (ahN N) := by
  have hc := cocy_N N k1 k2 k3
  have n1 : Coc (ahN N) := T_coc _ _ (Iso.isIso_hom _)
  have n2 : Coc (phN N) := T_coc _ _ (IsIso.id _)
  have c1 := e0_coc (ha := rfl) (hp := h1) k1 k2 k3 (ahN N) (phN N) n1 n2 hc hL
  have c2 := e0_qc (ha := rfl) (hp := h1) k1 k2 k3 (ahN N) (phN N) n1 n2 hc hL hN
  obtain ⟨c, h2⟩ := (T_bij π (EM rfl h1 (ahN N) (phN N)) N.obj).2 (e0 rfl h1 (ahN N) (phN N))
  have h3 := (coc_pu (sm π) (EM rfl h1 (ahN N) (phN N))).isIso c1 h2
  refine ⟨EM rfl h1 (ahN N) (phN N), c, c2, h3, ?_⟩
  have h4 := e0_eq rfl h1 (ahN N) (phN N)
  rw [← h2] at h4
  exact h4

theorem hD_es (N : EquivariantObject (modules k) G X) (hN : (oM N.obj).IsQuasicoherent) :
    ∃ M : Fi (modules k) Y, (oM M).IsQuasicoherent ∧
      Nonempty ((EquivariantObject.invariantPullback (modules k) π hf).obj M ≅ N) := by
  obtain ⟨M, c, c2, h4, h5⟩ := es_core π h1 hL k1 k2 k3 N hN
  exact ⟨M, c2, ⟨eqIso (modules k) G X (@asIso _ _ _ _ c h4) ((comm_iff π hf M N h1 c).1 h5)⟩⟩

end Alg2
end OMA.P_mo_72025.W
namespace OMA.P_mo_72025.W
open OMA.S_mo_72025
section Geo
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {k : Type u} [Field k] {G X Y : Var k} [GrpObj G] [ModObj G X]

/-- the underlying group object over the base -/
noncomputable def mG (G : Var k) [GrpObj G] : MonObj G.obj where
  one := η[G].hom
  mul := μ[G].hom
  one_mul := congrArg (fun t => t.hom) (MonObj.one_mul G)
  mul_one := congrArg (fun t => t.hom) (MonObj.mul_one G)
  mul_assoc := congrArg (fun t => t.hom) (MonObj.mul_assoc G)

lemma pb_left {S : Scheme.{u}} {A B C D : Over S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {i : C ⟶ D}
    (sq : IsPullback f g h i) : IsPullback f.left g.left h.left i.left := sq.map (Over.forget S)

lemma pb_range {P A B C : Scheme.{u}} {f : P ⟶ A} {g : P ⟶ B} {h : A ⟶ C} {i : B ⟶ C}
    (sq : IsPullback f g h i) (oi : IsOpenImmersion i) (oj : IsOpenImmersion f) (x : A) (hx : h x ∈ i.opensRange) :
    x ∈ f.opensRange := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
  exact ⟨z, hz⟩

lemma pb_open {P A B C : Scheme.{u}} {f : P ⟶ A} {g : P ⟶ B} {h : A ⟶ C} {i : B ⟶ C}
    (sq : IsPullback f g h i) (oi : IsOpenImmersion i) : IsOpenImmersion f :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip oi

theorem lt_exists (π : X ⟶ Y) (h : IsPrincipalBundle (G := G) π) (y : Y.obj.left) :
    ∃ L : LT (sm π) (sm (act G X)) (sm (snd G X)) (sm (act G X) ≫ sm π)
    (sm ((α_ G G X).inv ≫ μ[G] ▷ X)) (sm (G ◁ act G X)) (sm (snd G (G ⊗ X))), haveI := L.oi; y ∈ L.i.opensRange := by
  obtain ⟨U, hy, φ, sq, hφ⟩ := h.locallyTrivial y
  letI := mG G
  have hφ' : μ[G.obj] ▷ Over.mk (U.ι ≫ Y.obj.hom) ≫ φ =
        (α_ G.obj G.obj (Over.mk (U.ι ≫ Y.obj.hom))).hom ≫ G.obj ◁ φ ≫ (act G X).hom := hφ
  have sq2 := pb_whisker (G := G.obj) φ
  have o1 : IsOpenImmersion U.ι := inferInstance
  have o2 : IsOpenImmersion φ.left := pb_open (pb_left sq) o1
  have o3 : IsOpenImmersion (G.obj ◁ φ).left := pb_open (pb_left sq2) o2
  have hinv : sm (act G X) ≫ sm π = sm (snd G X) ≫ sm π := congrArg (fun t => t.hom.left) h.invariant
  have a1 := aU_snd (G := G.obj) (U := Over.mk (U.ι ≫ Y.obj.hom))
  have a2 := sec'_snd (G := G.obj) (U := Over.mk (U.ι ≫ Y.obj.hom))
  refine ⟨{ U := U, XU := (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom)).left
            GXU := (G.obj ⊗ (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom))).left
            i := U.ι, j := φ.left, j' := (G.obj ◁ φ).left, oi := o1, oj := o2, oj' := o3
            πU := (snd G.obj (Over.mk (U.ι ≫ Y.obj.hom))).left
            ρU := (snd G.obj (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom)) ≫ snd _ _).left
            aU := (aU : G.obj ⊗ (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom)) ⟶ _).left
            pU := (snd G.obj (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom))).left
            s := (sec' ≫ φ).left
            s' := (sec' : Over.mk (U.ι ≫ Y.obj.hom) ⟶ G.obj ⊗ _).left
            gm := (gam φ).left
            dl := (del φ).left
            hr1 := fun x hx => pb_range (pb_left sq) o1 o2 x hx
            hr2 := ?_
            hw := (pb_left sq).w.symm
            hw2 := ?_
            haU := congrArg (fun t => t.left) a1
            hpU := rfl
            hc1 := congrArg (fun t => t.left) (aU_φ (act G X).hom φ hφ')
            hc2 := (pb_left sq2).w.symm
            hs := ?_
            hs' := congrArg (fun t => t.left) a2
            hga := congrArg (fun t => t.left) (gam_ac (act G X).hom φ hφ')
            hgp := congrArg (fun t => t.left) (gam_snd φ)
            hdr := congrArg (fun t => t.left) (del_snd φ)
            hdq := congrArg (fun t => t.left) (del_q (act G X).hom φ hφ')
            hdm := congrArg (fun t => t.left) (del_m φ) }, ?_⟩
  · intro x hx
    rw [hinv] at hx
    have h2 : (sm (snd G X)) x ∈ φ.left.opensRange :=
      pb_range (pb_left sq) o1 o2 _ (by rw [Scheme.Hom.comp_apply] at hx; exact hx)
    exact pb_range (pb_left sq2) o2 o3 x h2
  · rw [hinv]
    have h1 := (pb_left sq).w
    have h2 := (pb_left sq2).w
    change ((snd G.obj (G.obj ⊗ Over.mk (U.ι ≫ Y.obj.hom))).left ≫ (snd G.obj (Over.mk (U.ι ≫ Y.obj.hom))).left) ≫ U.ι =
      (G.obj ◁ φ).left ≫ (snd G.obj X.obj).left ≫ sm π
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) h1.symm).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ sm π) h2.symm
  · change ((sec' : Over.mk (U.ι ≫ Y.obj.hom) ⟶ G.obj ⊗ _).left ≫ φ.left) ≫ sm π = U.ι
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) (pb_left sq).w).trans ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (congrArg (fun t => t.left) (sec'_snd (G := G.obj) (U := Over.mk (U.ι ≫ Y.obj.hom))))).trans ?_
    exact Category.id_comp _
  · change y ∈ U.ι.opensRange
    rw [Scheme.Opens.opensRange_ι]; exact hy

theorem hD_all (π : X ⟶ Y) (h : IsPrincipalBundle (G := G) π) :
    (∀ M N, IsQCoh Y M → IsQCoh Y N → Function.Bijective
      (fun φ : M ⟶ N => (EquivariantObject.invariantPullback (modules k) π h.invariant).map φ)) ∧
    ∀ N : EquivariantObject (modules k) G X, IsQCoh X N.obj → ∃ M, IsQCoh Y M ∧
      Nonempty ((EquivariantObject.invariantPullback (modules k) π h.invariant).obj M ≅ N) := by
  have k1 : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ snd G X = snd G (G ⊗ X) ≫ snd G X := by simp
  have k2 : G ◁ act G X ≫ snd G X = snd G (G ⊗ X) ≫ act G X := by simp
  have k3 : ((α_ G G X).inv ≫ μ[G] ▷ X) ≫ act G X = G ◁ act G X ≫ act G X := by simp [act]
  have l1 := congrArg (fun t => t.hom.left) k1
  have l2 := congrArg (fun t => t.hom.left) k2
  have l3 := congrArg (fun t => t.hom.left) k3
  have l0 := congrArg (fun t => t.hom.left) h.invariant.symm
  exact ⟨fun M N _ _ => hD_ff π h.invariant l0 (lt_exists π h) l1 l2 l3 M N,
    fun N hN => hD_es π h.invariant l0 (lt_exists π h) l1 l2 l3 N hN⟩

lemma hQ_all {Z Z' : Var k} (g : Z' ⟶ Z) (M : Fi (modules k) Z) (h : IsQCoh Z M) :
    IsQCoh Z' ((pb (modules k) g).obj M) := qc_pull (sm g) (oM M) h

variable (k) in
lemma h1_all : ∃ M, IsQCoh (𝟙_ (Var k)) M := qc_pt (.of k)

variable (k) in
lemma hS_all : EssentiallySmall.{u} (SimplicialObject (Var k)) := by
  have h : EssentiallySmall.{u} (isVariety k).FullSubcategory := by
    refine small_full (S := Spec (.of k)) inferInstance (isVariety k) ?_
    rintro X ⟨h1, h2, h3, -⟩
    exact ⟨QuasiCompact.compactSpace_of_compactSpace X.hom, h1, h2⟩
  exact small_simp (Var k)

end Geo
end OMA.P_mo_72025.W
end MY

theorem OMA.solution : type_of% @OMA.S_mo_72025.main := by
  intro k _
  exact OMA.P_mo_72025.main_of k (OMA.P_mo_72025.W.hS_all k) (fun g M h => OMA.P_mo_72025.W.hQ_all g M h)
    (OMA.P_mo_72025.W.h1_all k) (fun G X Y _ _ π h => OMA.P_mo_72025.W.hD_all π h)
