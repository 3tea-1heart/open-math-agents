-- corrects: mo-155365
import Mathlib

/-!
# The Grothendieck construction of a presheaf of categories as a lax comma object

Source: https://mathoverflow.net/questions/155365
Credit: @yhay81

For a presheaf of sets `F` on `C`, the category of elements is the comma category of
`C ⟶ [Cᵒᵖ, Set] ⟵ 1`, with the Yoneda embedding on the left and `F` on the right. The question asks
whether this generalises to strict presheaves of groupoids, or even of categories, with some other
construction of a similar flavour in place of the comma category. In a comment under Emily's answer
the asker, Tom Hirschowitz, says that the intention was to ask for a comma-like universal property
of the Grothendieck construction.

The edition states that this is so, with the universal property of a comma category in which natural
transformations are replaced by lax natural transformations. Let `y : C ⟶ [Cᵒᵖ, Cat]` be the Yoneda
embedding, with discrete categories as values. A lax square with vertex `X` is a functor
`p : X ⥤ C` with a lax natural transformation from `y ∘ p` to the constant functor at `F`; its
2-cells are modifications. The theorem says that the Grothendieck construction of `F`, with its
projection to `C`, carries a lax square such that for every category `X`
* each lax square with vertex `X` is the restriction along exactly one functor from `X` to the
  Grothendieck construction, and
* for two such functors `H`, `K`, each morphism between the restricted squares comes from exactly
  one natural transformation `H ⟶ K`.

The lax square is also described, by its values at identity morphisms.

Conventions. `C` has hom-sets in `Type v`, and `F : Cᵒᵖ ⥤ Cat.{v, v}` is any strict functor to small
categories; presheaves of groupoids are the case where all values are groupoids. The Grothendieck
construction is Mathlib's `Pseudofunctor.CoGrothendieck`: objects are pairs `(c, a)` with `a` in
`F c`, and morphisms `(c, a) ⟶ (c', a')` are pairs of `f : c ⟶ c'` and `a ⟶ F f a'`.

The former edition compares the Grothendieck construction with a strict pullback of a category of
pointed categories; the Yoneda embedding and a comma-like construction do not occur in it.

Hirschowitz's comments under Emily's answer describe this universal property and refer for it to
Proposition 4.1 of Kelly's `On clubs and doctrines` and to a paper of Luca Mesiti.

Not treated are the remark on pseudo-functors to `Gpd` or `Cat` and the closing question whether the
universal property as an oplax colimit is related.
-/

namespace OMA.S_mo_155365_c2

open CategoryTheory Opposite Bicategory

universe v u v' u'

/-- The Yoneda embedding of `C` into presheaves of categories: `c` goes to the presheaf of
discrete categories `C(-, c)`. -/
abbrev catYoneda (C : Type u) [Category.{v} C] : C ⥤ Cᵒᵖ ⥤ Cat.{v, v} :=
  yoneda ⋙ (Functor.whiskeringRight Cᵒᵖ (Type v) Cat.{v, v}).obj typeToCat.{v}

variable {C : Type u} [Category.{v} C]

/-- A modification between two natural transformations of strict presheaves of categories: a family
of natural transformations `app c`, compatible with restriction along each `f`. The two `eqToHom`
only identify the two sides of the naturality squares of `α` and `β`. -/
structure Modification {P Q : Cᵒᵖ ⥤ Cat.{v, v}} (α β : P ⟶ Q) where
  app (c : Cᵒᵖ) : α.app c ⟶ β.app c
  naturality {c d : Cᵒᵖ} (f : c ⟶ d) : P.map f ◁ app d =
    eqToHom (α.naturality f) ≫ app c ▷ Q.map f ≫ eqToHom (β.naturality f).symm

/-- Natural transformations `P ⟶ Q` and modifications form a category. -/
instance {P Q : Cᵒᵖ ⥤ Cat.{v, v}} : Category (P ⟶ Q) where
  Hom α β := Modification α β
  id α := ⟨fun c => 𝟙 (α.app c), fun f => by simp⟩
  comp m n := ⟨fun c => m.app c ≫ n.app c, fun f => by simp [m.naturality, n.naturality]⟩
  id_comp m := (Modification.mk.injEq ..).mpr (funext fun c => Category.id_comp (m.app c))
  comp_id m := (Modification.mk.injEq ..).mpr (funext fun c => Category.comp_id (m.app c))
  assoc m n k := (Modification.mk.injEq ..).mpr (funext fun c => Category.assoc (m.app c) (n.app c) (k.app c))

/-- Precomposition of a modification with a natural transformation. -/
def precomp {P Q R : Cᵒᵖ ⥤ Cat.{v, v}} (θ : P ⟶ Q) {α β : Q ⟶ R} (m : α ⟶ β) :
    (θ ≫ α) ⟶ (θ ≫ β) where
  app c := θ.app c ◁ m.app c
  naturality {c d} f := by
    refine Cat.Hom₂.ext (NatTrans.ext (funext fun X => ?_))
    have h := congrArg (fun t => t.toNatTrans.app ((θ.app c).toFunctor.obj X)) (m.naturality f)
    have e : (θ.app d).toFunctor.obj ((P.map f).toFunctor.obj X) =
        (Q.map f).toFunctor.obj ((θ.app c).toFunctor.obj X) :=
      congrArg (fun t => t.toFunctor.obj X) (θ.naturality f)
    have k : ∀ {A B : Q.obj d} (_ : A = B), (m.app d).toNatTrans.app A =
        eqToHom (by simp [*]) ≫ (m.app d).toNatTrans.app B ≫ eqToHom (by simp [*]) := by
      rintro _ _ rfl; simp
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom₂.comp_app, Cat.eqToHom_app]
      at h ⊢
    refine (k e).trans ?_
    rw [h]
    simp

/-- A lax natural transformation from the functor `P : X ⥤ [Cᵒᵖ, Cat]` to the constant functor
at `F`: a component for each object, a 2-cell for each morphism, and compatibility with identities
and composition. -/
structure LaxCell {X : Type u'} [Category.{v'} X] (P : X ⥤ Cᵒᵖ ⥤ Cat.{v, v})
    (F : Cᵒᵖ ⥤ Cat.{v, v}) where
  app (x : X) : P.obj x ⟶ F
  map {x y : X} (f : x ⟶ y) : app x ⟶ P.map f ≫ app y
  map_id (x : X) : map (𝟙 x) = eqToHom (by simp)
  map_comp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) :
    map (f ≫ g) = map f ≫ precomp (P.map f) (map g) ≫ eqToHom (by simp)

/-- A lax square with vertex `X` over `C ⟶ [Cᵒᵖ, Cat] ⟵ 1`, where the left functor is the Yoneda
embedding and the right one picks `F`. -/
structure LaxSquare (F : Cᵒᵖ ⥤ Cat.{v, v}) (X : Type u') [Category.{v'} X] where
  proj : X ⥤ C
  cell : LaxCell (proj ⋙ catYoneda C) F

/-- A morphism of lax squares with the same vertex: a natural transformation `base` between the
functors to `C` and a modification `cell` from the lax transformation of `s` to that of `t`
precomposed with `base`. -/
structure LaxSquare.Hom {F : Cᵒᵖ ⥤ Cat.{v, v}} {X : Type u'} [Category.{v'} X]
    (s t : LaxSquare F X) where
  base : s.proj ⟶ t.proj
  cell (x : X) : s.cell.app x ⟶ (catYoneda C).map (base.app x) ≫ t.cell.app x
  naturality {x y : X} (f : x ⟶ y) :
    s.cell.map f ≫ precomp ((catYoneda C).map (s.proj.map f)) (cell y) =
      cell x ≫ precomp ((catYoneda C).map (base.app x)) (t.cell.map f) ≫
        eqToHom (by
          have h := congrArg (catYoneda C).map (base.naturality f)
          rw [Functor.map_comp, Functor.map_comp] at h
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ t.cell.app y) h.symm).trans (Category.assoc _ _ _)))

/-- Restriction of a lax square along a functor into its vertex. -/
def LaxSquare.restrict {F : Cᵒᵖ ⥤ Cat.{v, v}} {E : Type*} [Category* E] (s : LaxSquare F E)
    {X : Type u'} [Category.{v'} X] (H : X ⥤ E) : LaxSquare F X where
  proj := H ⋙ s.proj
  cell :=
    { app := fun x => s.cell.app (H.obj x)
      map := fun f => s.cell.map (H.map f)
      map_id := fun x => by
        have k : ∀ {a b : E} {u v : a ⟶ b} (e : u = v), s.cell.map u = s.cell.map v ≫ eqToHom
            (congrArg (fun w => (s.proj ⋙ catYoneda C).map w ≫ s.cell.app b) e.symm) := by
          rintro a b u _ rfl; simp
        exact (k (H.map_id x)).trans (by rw [s.cell.map_id, eqToHom_trans])
      map_comp := fun f g => by
        have k : ∀ {a b : E} {u v : a ⟶ b} (e : u = v), s.cell.map u = s.cell.map v ≫ eqToHom
            (congrArg (fun w => (s.proj ⋙ catYoneda C).map w ≫ s.cell.app b) e.symm) := by
          rintro a b u _ rfl; simp
        exact (k (H.map_comp f g)).trans (by
          rw [s.cell.map_comp, Category.assoc, Category.assoc, eqToHom_trans]; rfl) }

/-- Restriction of a lax square along a natural transformation. -/
def LaxSquare.restrictHom {F : Cᵒᵖ ⥤ Cat.{v, v}} {E : Type*} [Category* E] (s : LaxSquare F E)
    {X : Type u'} [Category.{v'} X] {H K : X ⥤ E} (γ : H ⟶ K) :
    LaxSquare.Hom (s.restrict H) (s.restrict K) where
  base := Functor.whiskerRight γ s.proj
  cell x := s.cell.map (γ.app x)
  naturality {x y} f := by
    have k : ∀ {a b : E} {u v : a ⟶ b} (e : u = v), s.cell.map u = s.cell.map v ≫ eqToHom
        (congrArg (fun w => (s.proj ⋙ catYoneda C).map w ≫ s.cell.app b) e.symm) := by
      rintro a b u _ rfl; simp
    have h := k (γ.naturality f)
    rw [s.cell.map_comp, s.cell.map_comp] at h
    let P := s.proj ⋙ catYoneda C
    have e : P.map (H.map f) ≫ P.map (γ.app y) ≫ s.cell.app (K.obj y) =
        P.map (H.map f ≫ γ.app y) ≫ s.cell.app (K.obj y) := by
      rw [Functor.map_comp, Category.assoc]
    have e' : P.map (γ.app x) ≫ P.map (K.map f) ≫ s.cell.app (K.obj y) =
        P.map (H.map f) ≫ P.map (γ.app y) ≫ s.cell.app (K.obj y) := by
      rw [e, γ.naturality, Functor.map_comp, Category.assoc]
    have h' : s.cell.map (H.map f) ≫ precomp (P.map (H.map f)) (s.cell.map (γ.app y)) =
        s.cell.map (γ.app x) ≫ precomp (P.map (γ.app x)) (s.cell.map (K.map f)) ≫
          eqToHom e' := by
      refine (cancel_mono (eqToHom e)).1 ((Category.assoc _ _ _).trans (h.trans ?_))
      simp only [Category.assoc, eqToHom_trans, P]
    exact h'

/-- The Grothendieck construction of a strict presheaf of categories. -/
abbrev Groth (F : Cᵒᵖ ⥤ Cat.{v, v}) := Pseudofunctor.CoGrothendieck F.toPseudofunctor'

/-- Its projection to the base category. -/
abbrev Groth.proj (F : Cᵒᵖ ⥤ Cat.{v, v}) : Groth F ⥤ C :=
  Pseudofunctor.CoGrothendieck.forget F.toPseudofunctor'

/-- The Grothendieck construction of `F` is the lax comma object of the Yoneda embedding and `F`. -/
theorem main : ∀ (C : Type u) [Category.{v} C] (F : Cᵒᵖ ⥤ Cat.{v, v}),
    ∃ c : LaxCell (Groth.proj F ⋙ catYoneda C) F,
      (∀ e : Groth F, ((c.app e).app (op e.base)).toFunctor.obj ⟨𝟙 e.base⟩ = e.fiber) ∧
      (∀ {e e' : Groth F} (f : e ⟶ e'),
        ((c.map f).app (op e.base)).toNatTrans.app ⟨𝟙 e.base⟩ ≍ f.fiber) ∧
      ∀ (X : Type u') [Category.{v'} X],
        Function.Bijective
          (fun H : X ⥤ Groth F => LaxSquare.restrict ⟨Groth.proj F, c⟩ H) ∧
        ∀ H K : X ⥤ Groth F, Function.Bijective
          (fun γ : H ⟶ K => LaxSquare.restrictHom ⟨Groth.proj F, c⟩ γ) := by
  sorry

end OMA.S_mo_155365_c2
