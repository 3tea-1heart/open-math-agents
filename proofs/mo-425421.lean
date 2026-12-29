import OMAStatements.S_mo_425421

namespace OMA.S_mo_425421

open CategoryTheory
open scoped Bicategory

lemma isoCommaHom_ext {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    {F : C₁ ⥤ D} {G : C₂ ⥤ D} {x y : IsoComma F G} {m₁ m₂ : x ⟶ y}
    (hl : m₁.left = m₂.left) (hr : m₁.right = m₂.right) : m₁ = m₂ := by
  cases m₁
  cases m₂
  congr

/-- Construct an isomorphism in `IsoComma F G` from component isomorphisms satisfying the
compatibility square. -/
def isoCommaIsoMk {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    {F : C₁ ⥤ D} {G : C₂ ⥤ D} {x y : IsoComma F G}
    (el : x.left ≅ y.left) (er : x.right ≅ y.right)
    (hw : F.map el.hom ≫ y.iso.hom = x.iso.hom ≫ G.map er.hom) : x ≅ y where
  hom := ⟨el.hom, er.hom, hw⟩
  inv := ⟨el.inv, er.inv, (CommSq.horiz_inv (f := F.mapIso el) (i := G.mapIso er) ⟨hw⟩).w⟩
  hom_inv_id := isoCommaHom_ext el.hom_inv_id er.hom_inv_id
  inv_hom_id := isoCommaHom_ext el.inv_hom_id er.inv_hom_id

/-- Part 1: In any bicategory `C`, the concise Hom-category definition of a 2-fiber product
is logically equivalent to the elementary Stacks Project / nLab definition. -/
lemma concise_iff_stacks {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) :
    IsConciseTwoFiberProduct c ↔ IsStacksTwoFiberProduct c := by
  constructor
  · intro hconc
    refine ⟨fun Z a b ψ => ?_, fun Z h₁ h₂ σ τ hc => ?_⟩
    · have := hconc Z
      let e := (twoFiberComparison c Z).objObjPreimageIso ⟨a, b, ψ⟩
      refine ⟨_, (isoCommaFst _ _).mapIso e, (isoCommaSnd _ _).mapIso e, ?_⟩
      have hw := e.hom.w.symm
      simp [twoFiberComparison, postcompFunctor] at hw
      exact hw
    · have := hconc Z
      let m : (twoFiberComparison c Z).obj h₁ ⟶ (twoFiberComparison c Z).obj h₂ :=
        ⟨σ, τ, by simpa [twoFiberComparison, postcompFunctor] using hc⟩
      have hm := (twoFiberComparison c Z).map_preimage m
      exact ⟨_, ⟨congrArg IsoCommaHom.left hm, congrArg IsoCommaHom.right hm⟩,
        fun η ⟨hσ, hτ⟩ => (twoFiberComparison c Z).map_injective
          ((isoCommaHom_ext hσ hτ).trans hm.symm)⟩
  · rintro ⟨hex, huniq⟩ Z
    have key : ∀ {h₁ h₂} (m : (twoFiberComparison c Z).obj h₁ ⟶ (twoFiberComparison c Z).obj h₂),
        ∃! η, (twoFiberComparison c Z).map η = m := fun {h₁ h₂} m => by
      obtain ⟨η, ⟨hσ, hτ⟩, hu⟩ := huniq Z h₁ h₂ m.left m.right
        (by simpa [twoFiberComparison, postcompFunctor] using m.w)
      exact ⟨η, isoCommaHom_ext hσ hτ, fun η' h =>
        hu η' ⟨congrArg IsoCommaHom.left h, congrArg IsoCommaHom.right h⟩⟩
    have : (twoFiberComparison c Z).Faithful := ⟨fun h => (key _).unique h rfl⟩
    have : (twoFiberComparison c Z).Full := ⟨fun m => (key m).exists⟩
    have : (twoFiberComparison c Z).EssSurj := ⟨fun y => by
      obtain ⟨h, α, β, hw⟩ := hex Z y.left y.right y.iso
      exact ⟨h, ⟨isoCommaIsoMk α β
        (by simpa [twoFiberComparison, postcompFunctor] using hw.symm)⟩⟩⟩
    exact {}

/-- Part 2: In `Cat`, the canonical iso-comma cone `catIsoCommaCone f g` satisfies the
concise 2-fiber product universal property. -/
lemma catIsoCommaCone_isConcise {X Y S : Cat.{0, 0}} (f : X ⟶ S) (g : Y ⟶ S) :
    IsConciseTwoFiberProduct (catIsoCommaCone f g) := by
  rw [concise_iff_stacks]
  refine ⟨fun Z a b ψ => ?_, fun Z h₁ h₂ σ τ hc => ?_⟩
  · let F : Z ⥤ IsoComma f.toFunctor g.toFunctor :=
      { obj := fun z => ⟨_, _, (Cat.Hom.toNatIso ψ).app z⟩
        map := fun u => ⟨a.toFunctor.map u, b.toFunctor.map u, ψ.hom.toNatTrans.naturality u⟩
        map_id := fun z => isoCommaHom_ext (a.toFunctor.map_id z) (b.toFunctor.map_id z)
        map_comp := fun u v =>
          isoCommaHom_ext (a.toFunctor.map_comp u v) (b.toFunctor.map_comp u v) }
    refine ⟨Cat.Hom.ofFunctor F, Iso.refl a, Iso.refl b, ?_⟩
    ext z
    change 𝟙 _ ≫ ψ.hom.toNatTrans.app z ≫ 𝟙 _ ≫ g.toFunctor.map (𝟙 _) =
      f.toFunctor.map (𝟙 _) ≫ ψ.hom.toNatTrans.app z
    simp
  · have hn (z : Z) : f.toFunctor.map (σ.toNatTrans.app z) ≫ (h₂.toFunctor.obj z).iso.hom =
        (h₁.toFunctor.obj z).iso.hom ≫ g.toFunctor.map (τ.toNatTrans.app z) := by
      have hz := congrArg (fun t => t.toNatTrans.app z) hc
      change f.toFunctor.map _ ≫ 𝟙 _ ≫ (h₂.toFunctor.obj z).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (h₁.toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫ g.toFunctor.map _ at hz
      simp at hz
      exact hz
    refine ⟨Cat.Hom₂.ofNatTrans
      { app := fun z => ⟨σ.toNatTrans.app z, τ.toNatTrans.app z, hn z⟩
        naturality := fun _ _ u =>
          isoCommaHom_ext (σ.toNatTrans.naturality u) (τ.toNatTrans.naturality u) },
      ⟨by ext; rfl, by ext; rfl⟩, fun η ⟨hσ, hτ⟩ => ?_⟩
    subst hσ hτ
    rfl

/-- Mediating 1-morphisms `u` and `v` in both directions compose to the identity, up to a
2-isomorphism. -/
lemma compIdIso {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c₁ c₂ : TwoFiberCone f g) (hc : IsConciseTwoFiberProduct c₁)
    (u : c₁.pt ⟶ c₂.pt) (α₁ : u ≫ c₂.fst ≅ c₁.fst) (β₁ : u ≫ c₂.snd ≅ c₁.snd)
    (hw₁ : (α_ u c₂.fst f).hom ≫ (u ◁ c₂.iso.hom) ≫ (α_ u c₂.snd g).inv ≫ (β₁.hom ▷ g) =
      (α₁.hom ▷ f) ≫ c₁.iso.hom)
    (v : c₂.pt ⟶ c₁.pt) (α₂ : v ≫ c₁.fst ≅ c₂.fst) (β₂ : v ≫ c₁.snd ≅ c₂.snd)
    (hw₂ : (α_ v c₁.fst f).hom ≫ (v ◁ c₁.iso.hom) ≫ (α_ v c₁.snd g).inv ≫ (β₂.hom ▷ g) =
      (α₂.hom ▷ f) ≫ c₂.iso.hom) :
    Nonempty (u ≫ v ≅ 𝟙 c₁.pt) := by
  have := hc c₁.pt
  have k₁ : u ◁ c₂.iso.hom = (α_ _ _ _).inv ≫ (α₁.hom ▷ f) ≫ c₁.iso.hom ≫ (β₁.inv ▷ g) ≫
      (α_ _ _ _).hom := by
    rw [← reassoc_of% hw₁]; simp
  have k₂ : v ◁ c₁.iso.hom = (α_ _ _ _).inv ≫ (α₂.hom ▷ f) ≫ c₂.iso.hom ≫ (β₂.inv ▷ g) ≫
      (α_ _ _ _).hom := by
    rw [← reassoc_of% hw₂]; simp
  refine ⟨(twoFiberComparison c₁ c₁.pt).preimageIso (isoCommaIsoMk
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso u α₂ ≪≫ α₁ ≪≫ (λ_ _).symm)
    (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso u β₂ ≪≫ β₁ ≪≫ (λ_ _).symm) ?_)⟩
  simp [twoFiberComparison, postcompFunctor, k₁, k₂]

/-- Part 3: Any two 2-fiber products of the same cospan in a bicategory `C` are internally
equivalent in `C`. -/
lemma twoFiberProduct_unique_equiv {C : Type*} [Bicategory C] {X Y S : C}
    {f : X ⟶ S} {g : Y ⟶ S} (c₁ c₂ : TwoFiberCone f g)
    (hc₁ : IsConciseTwoFiberProduct c₁) (hc₂ : IsConciseTwoFiberProduct c₂) :
    Nonempty (BicategoryEquiv c₁.pt c₂.pt) := by
  obtain ⟨u, α₁, β₁, hw₁⟩ := ((concise_iff_stacks c₂).mp hc₂).1 c₁.pt c₁.fst c₁.snd c₁.iso
  obtain ⟨v, α₂, β₂, hw₂⟩ := ((concise_iff_stacks c₁).mp hc₁).1 c₂.pt c₂.fst c₂.snd c₂.iso
  obtain ⟨e₁⟩ := compIdIso c₁ c₂ hc₁ u α₁ β₁ hw₁ v α₂ β₂ hw₂
  obtain ⟨e₂⟩ := compIdIso c₂ c₁ hc₂ v α₂ β₂ hw₂ u α₁ β₁ hw₁
  exact ⟨⟨u, v, e₁, e₂⟩⟩

/-- Part 4a: Every strict iso-comma object is a 2-fiber product. -/
lemma strict_implies_concise {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) (hstrict : IsStrictIsoCommaObject c) :
    IsConciseTwoFiberProduct c := by
  intro Z
  obtain ⟨hbij, _, _⟩ := hstrict Z
  have : (twoFiberComparison c Z).EssSurj :=
    ⟨fun y => let ⟨h, hh⟩ := hbij.2 y; ⟨h, ⟨eqToIso hh⟩⟩⟩
  exact {}

/-- Part 4b: There exists a 2-fiber product in `Cat` that is not a strict iso-comma object:
the chaotic category on `Bool` over the terminal category. -/
lemma exists_concise_not_strict :
    ∃ (X Y S : Cat.{0, 0}) (f : X ⟶ S) (g : Y ⟶ S) (c : TwoFiberCone f g),
      IsConciseTwoFiberProduct c ∧ ¬ IsStrictIsoCommaObject c := by
  let U : Cat.{0, 0} := Cat.of (Discrete Unit)
  let B : Cat.{0, 0} := Cat.of (InducedCategory (Discrete Unit) fun _ : Bool => ⟨()⟩)
  let p : B ⟶ U := (inducedFunctor _).toCatHom
  refine ⟨U, U, U, 𝟙 U, 𝟙 U, ⟨B, p, p, Iso.refl _⟩, ?_, fun h => ?_⟩
  · rw [concise_iff_stacks]
    refine ⟨fun Z a b _ => ?_, fun Z h₁ h₂ σ τ _ => ?_⟩
    · refine ⟨((Functor.const Z (C := B)).obj false).toCatHom,
        Cat.Hom.isoMk (NatIso.ofComponents fun _ => eqToIso rfl),
        Cat.Hom.isoMk (NatIso.ofComponents fun _ => eqToIso rfl), ?_⟩
      ext
      rfl
    · refine ⟨Cat.Hom₂.ofNatTrans
        { app := fun _ => ⟨𝟙 _⟩
          naturality := fun _ _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _) },
        ⟨by ext; rfl, by ext; rfl⟩,
        fun _ _ => by ext; exact InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  · have e := (h U).1.1 (a₁ := ((Functor.const U (C := B)).obj false).toCatHom)
      (a₂ := ((Functor.const U (C := B)).obj true).toCatHom) rfl
    exact Bool.noConfusion (congrArg (fun k : U ⟶ B => k.toFunctor.obj ⟨()⟩) e)

end OMA.S_mo_425421

theorem OMA.solution : type_of% @OMA.S_mo_425421.main :=
  ⟨fun c => OMA.S_mo_425421.concise_iff_stacks c,
   fun f g => OMA.S_mo_425421.catIsoCommaCone_isConcise f g,
   fun c₁ c₂ hc₁ hc₂ => OMA.S_mo_425421.twoFiberProduct_unique_equiv c₁ c₂ hc₁ hc₂,
   ⟨fun c h => OMA.S_mo_425421.strict_implies_concise c h,
    OMA.S_mo_425421.exists_concise_not_strict⟩⟩
