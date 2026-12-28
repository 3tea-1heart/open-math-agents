-- corrects: mo-409060
import Mathlib

/-!
# Internal groups in Set and ordinary groups: equivalent, isomorphic or equal?

Source: https://mathoverflow.net/questions/409060
Credit: @yhay81

The question: is the category of internal groups in Set equivalent to the category of groups,
or isomorphic to it, or are they equal? The asker does not fix the product of a set with itself:
any product diagram may serve, for example one with domain of multiplication `{0,1,2,3}` over the
underlying set `{0,1}`.

The former edition states only an equivalence (compatible with the forgetful functors), for internal
groups formed with one fixed choice of products. It does not
treat isomorphism or equality, nor the freedom in the product.

Conventions. Sets are the sets of ZFC (`ZFSet`), so that it makes sense to ask whether two objects
are equal. An internal group carries its own product diagram `X ← P → X` and its own terminal object
`I`; its axioms are stated for generalized elements `T ⟶ X`. An ordinary group is a set with a group
structure on its elements. The comparison functor `ofGroup` equips an ordinary group with the set of
ordered pairs `X × X` and the one-point set `{∅}`.

The answer stated below, in this order.
* Equivalent: `ofGroup` is an equivalence of categories.
* Not equal: `ofGroup` is injective on objects, and its image consists exactly of the internal
  groups whose product is the set of ordered pairs with its coordinate functions and whose terminal
  object is `{∅}`; internal groups as in the asker's example, with domain `{0,1,2,3}` and underlying
  set `{0,1}`, exist and are not in the image.
* Isomorphic: there are nevertheless mutually inverse functors between the two categories.

The equivalence and the example are the asker's own observations. The mutually inverse functors come
from the axiom of choice, by matching the objects inside each isomorphism class; they are not
canonical.

Not treated: the asker's further question why it is said everywhere that an internal group in Set is
just a group, and whether authors have this identification in mind. In the comments Dmitri Pavlov
notes that the question concerns the difference between constructions of the Cartesian product rather
than the concept of an internal group, and Simon Henry that the answer mostly depends on technical
details of the definition.
-/

open CategoryTheory CategoryTheory.Limits

universe v w u

namespace OMA.S_mo_409060_c2

/-- An internal group in a category `C`, with an arbitrary product diagram `X ← P → X` and an
arbitrary terminal object `I`. -/
structure InternalGroup (C : Type w) [Category.{v} C] where
  /-- the underlying object -/
  X : C
  /-- the domain of the multiplication -/
  P : C
  /-- the domain of the unit -/
  I : C
  fst : P ⟶ X
  snd : P ⟶ X
  isProduct : IsLimit (BinaryFan.mk fst snd)
  isTerminal : IsTerminal I
  mul : P ⟶ X
  one : I ⟶ X
  inv : X ⟶ X
  mul_assoc : ∀ {T : C} (a b c : T ⟶ X),
    isProduct.lift (BinaryFan.mk (isProduct.lift (BinaryFan.mk a b) ≫ mul) c) ≫ mul =
      isProduct.lift (BinaryFan.mk a (isProduct.lift (BinaryFan.mk b c) ≫ mul)) ≫ mul
  one_mul : ∀ {T : C} (a : T ⟶ X),
    isProduct.lift (BinaryFan.mk (isTerminal.from T ≫ one) a) ≫ mul = a
  mul_one : ∀ {T : C} (a : T ⟶ X),
    isProduct.lift (BinaryFan.mk a (isTerminal.from T ≫ one)) ≫ mul = a
  inv_mul : ∀ {T : C} (a : T ⟶ X),
    isProduct.lift (BinaryFan.mk (a ≫ inv) a) ≫ mul = isTerminal.from T ≫ one
  mul_inv : ∀ {T : C} (a : T ⟶ X),
    isProduct.lift (BinaryFan.mk a (a ≫ inv)) ≫ mul = isTerminal.from T ≫ one

/-- A morphism of internal groups: a morphism of the underlying objects that commutes with the
multiplications. -/
structure InternalGroup.Hom {C : Type w} [Category.{v} C] (A B : InternalGroup C) where
  hom : A.X ⟶ B.X
  mul_hom : A.mul ≫ hom =
    B.isProduct.lift (BinaryFan.mk (A.fst ≫ hom) (A.snd ≫ hom)) ≫ B.mul

/-- The category of internal groups in `C`. -/
instance {C : Type w} [Category.{v} C] : Category.{v} (InternalGroup C) where
  Hom A B := InternalGroup.Hom A B
  id A := ⟨𝟙 A.X, by
    have h : A.isProduct.lift (BinaryFan.mk (A.fst ≫ 𝟙 A.X) (A.snd ≫ 𝟙 A.X)) = 𝟙 A.P :=
      BinaryFan.IsLimit.hom_ext A.isProduct
        ((A.isProduct.fac _ ⟨WalkingPair.left⟩).trans (by simp))
        ((A.isProduct.fac _ ⟨WalkingPair.right⟩).trans (by simp))
    rw [h]
    exact (Category.comp_id A.mul).trans (Category.id_comp A.mul).symm⟩
  comp {A B D} f g := ⟨f.hom ≫ g.hom, by
    have h : B.isProduct.lift (BinaryFan.mk (A.fst ≫ f.hom) (A.snd ≫ f.hom)) ≫
        D.isProduct.lift (BinaryFan.mk (B.fst ≫ g.hom) (B.snd ≫ g.hom)) =
        D.isProduct.lift (BinaryFan.mk (A.fst ≫ f.hom ≫ g.hom) (A.snd ≫ f.hom ≫ g.hom)) := by
      have h1 := B.isProduct.fac (BinaryFan.mk (A.fst ≫ f.hom) (A.snd ≫ f.hom))
      have h2 := D.isProduct.fac (BinaryFan.mk (B.fst ≫ g.hom) (B.snd ≫ g.hom))
      have h3 := D.isProduct.fac
        (BinaryFan.mk (A.fst ≫ f.hom ≫ g.hom) (A.snd ≫ f.hom ≫ g.hom))
      refine BinaryFan.IsLimit.hom_ext D.isProduct ?_ ?_
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h3 ⟨WalkingPair.left⟩).symm)
        refine (congrArg (_ ≫ ·) (h2 ⟨WalkingPair.left⟩)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ g.hom) (h1 ⟨WalkingPair.left⟩)).trans (Category.assoc _ _ _)
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (h3 ⟨WalkingPair.right⟩).symm)
        refine (congrArg (_ ≫ ·) (h2 ⟨WalkingPair.right⟩)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ g.hom) (h1 ⟨WalkingPair.right⟩)).trans (Category.assoc _ _ _)
    rw [← Category.assoc, f.mul_hom, Category.assoc, g.mul_hom, ← Category.assoc, h]⟩
  id_comp f := (InternalGroup.Hom.mk.injEq _ _ _ _).mpr (Category.id_comp f.hom)
  comp_id f := (InternalGroup.Hom.mk.injEq _ _ _ _).mpr (Category.comp_id f.hom)
  assoc f g h := (InternalGroup.Hom.mk.injEq _ _ _ _).mpr (Category.assoc f.hom g.hom h.hom)

/-- The sets of ZFC, as objects of the category of sets. -/
structure ZSet : Type (u + 1) where
  set : ZFSet.{u}

/-- The category of sets: morphisms are the functions between the types of elements. -/
instance : Category.{u + 1} ZSet.{u} where
  Hom X Y := X.set → Y.set
  id _ := fun x => x
  comp f g := fun x => g (f x)

/-- An ordinary group: a set together with a group structure on its elements. -/
structure ZGroup : Type (u + 1) where
  set : ZFSet.{u}
  group : Group set

instance (G : ZGroup.{u}) : Group G.set := G.group

/-- The category of ordinary groups and group homomorphisms. -/
instance : Category.{u + 1} ZGroup.{u} where
  Hom G H := G.set →* H.set
  id G := MonoidHom.id G.set
  comp f g := g.comp f

/-- The set `x × x` of ordered pairs of ZFC, compared with the type of pairs: the element
`(a, b)` of `x × x` corresponds to the pair with components `a` and `b`. -/
noncomputable def pairs (x : ZFSet.{u}) : (x.prod x : ZFSet.{u}) ≃ x × x :=
  (Equiv.ofBijective
    (fun q : x × x => (⟨ZFSet.pair q.1 q.2, ZFSet.pair_mem_prod.2 ⟨q.1.2, q.2.2⟩⟩ :
      (x.prod x : ZFSet.{u})))
    ⟨fun _ _ h => Prod.ext (Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val h)).1)
        (Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val h)).2),
      fun p => by
        obtain ⟨a, ha, b, hb, h⟩ := ZFSet.mem_prod.1 p.2
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext h.symm⟩⟩).symm

/-- The set of ordered pairs, with its two coordinate functions, is a product in the category of
sets. -/
noncomputable def pairsIsProduct (x : ZFSet.{u}) :
    IsLimit (BinaryFan.mk (C := ZSet.{u}) (P := ⟨x.prod x⟩) (X := ⟨x⟩) (Y := ⟨x⟩)
      (fun p => (pairs x p).1) (fun p => (pairs x p).2)) :=
  BinaryFan.IsLimit.mk _ (fun f g t => (pairs x).symm (f t, g t))
    (fun f g => funext fun t => congrArg Prod.fst ((pairs x).apply_symm_apply (f t, g t)))
    (fun f g => funext fun t => congrArg Prod.snd ((pairs x).apply_symm_apply (f t, g t)))
    (fun f g m hf hg => funext fun t => (pairs x).injective (by
      subst hf hg
      exact ((pairs x).apply_symm_apply _).symm))

/-- The set `{∅}` is terminal in the category of sets. -/
def pointIsTerminal : IsTerminal (⟨{∅}⟩ : ZSet.{u}) :=
  IsTerminal.ofUniqueHom (fun _ _ => ⟨∅, ZFSet.mem_singleton.2 rfl⟩)
    (fun _ _ => funext fun _ => Subtype.ext (ZFSet.mem_singleton.1 (Subtype.property _)))

/-- The comparison functor: an ordinary group, viewed as an internal group with the set of ordered
pairs as the domain of its multiplication and `{∅}` as the domain of its unit. -/
noncomputable def ofGroup : ZGroup.{u} ⥤ InternalGroup ZSet.{u} where
  obj G :=
    { X := ⟨G.set⟩
      P := ⟨G.set.prod G.set⟩
      I := ⟨{∅}⟩
      fst := fun p => (pairs G.set p).1
      snd := fun p => (pairs G.set p).2
      isProduct := pairsIsProduct G.set
      isTerminal := pointIsTerminal
      mul := fun p => (pairs G.set p).1 * (pairs G.set p).2
      one := fun _ => 1
      inv := fun x => x⁻¹
      mul_assoc := fun a b c => funext fun t => by
        have h := (pairs G.set).apply_symm_apply
        change (pairs G.set ((pairs G.set).symm ((pairs G.set ((pairs G.set).symm (a t, b t))).1 *
          (pairs G.set ((pairs G.set).symm (a t, b t))).2, c t))).1 * (pairs G.set
          ((pairs G.set).symm (_, c t))).2 = (pairs G.set ((pairs G.set).symm (a t, _))).1 *
          (pairs G.set ((pairs G.set).symm (a t, (pairs G.set ((pairs G.set).symm (b t, c t))).1 *
          (pairs G.set ((pairs G.set).symm (b t, c t))).2))).2
        simp only [h, _root_.mul_assoc]
      one_mul := fun a => funext fun t => by
        change (pairs G.set ((pairs G.set).symm (1, a t))).1 *
          (pairs G.set ((pairs G.set).symm (1, a t))).2 = a t
        simp only [Equiv.apply_symm_apply, _root_.one_mul]
      mul_one := fun a => funext fun t => by
        change (pairs G.set ((pairs G.set).symm (a t, 1))).1 *
          (pairs G.set ((pairs G.set).symm (a t, 1))).2 = a t
        simp only [Equiv.apply_symm_apply, _root_.mul_one]
      inv_mul := fun a => funext fun t => by
        change (pairs G.set ((pairs G.set).symm ((a t)⁻¹, a t))).1 *
          (pairs G.set ((pairs G.set).symm ((a t)⁻¹, a t))).2 = 1
        simp only [Equiv.apply_symm_apply, inv_mul_cancel]
      mul_inv := fun a => funext fun t => by
        change (pairs G.set ((pairs G.set).symm (a t, (a t)⁻¹))).1 *
          (pairs G.set ((pairs G.set).symm (a t, (a t)⁻¹))).2 = 1
        simp only [Equiv.apply_symm_apply, mul_inv_cancel] }
  map {G H} (f : G.set →* H.set) :=
    { hom := fun x => f x
      mul_hom := funext fun p => by
        change f ((pairs G.set p).1 * (pairs G.set p).2) =
          (pairs H.set ((pairs H.set).symm (f (pairs G.set p).1,
            f (pairs G.set p).2))).1 *
          (pairs H.set ((pairs H.set).symm (f (pairs G.set p).1,
            f (pairs G.set p).2))).2
        simp only [Equiv.apply_symm_apply]
        exact map_mul f _ _ }

/-- `A` is formed with the set of ordered pairs and its coordinate functions as the product, and
with `{∅}` as the terminal object. -/
def IsStandard (A : InternalGroup ZSet.{u}) : Prop :=
  A.P.set = A.X.set.prod A.X.set ∧
    (∀ p : A.P.set, (p : ZFSet) = ZFSet.pair (A.fst p) (A.snd p)) ∧ A.I.set = {∅}

/-- The set `{0,1}`, with `0 = ∅` and `1 = {∅}`. -/
def two : ZFSet.{u} := {∅, {∅}}

/-- The set `{0,1,2,3}`, with `0 = ∅`, `1 = {0}`, `2 = {0,1}` and `3 = {0,1,2}`. -/
def four : ZFSet.{u} := {∅, {∅}, two, {∅, {∅}, two}}

theorem main :
    ofGroup.{u}.IsEquivalence ∧
    (Function.Injective ofGroup.{u}.obj ∧
      (∀ A, A ∈ Set.range ofGroup.{u}.obj ↔ IsStandard A) ∧
      (∃ A : InternalGroup ZSet.{u}, A.X.set = two ∧ A.P.set = four) ∧
      (∀ A : InternalGroup ZSet.{u}, A.X.set = two → A.P.set = four →
        A ∉ Set.range ofGroup.{u}.obj)) ∧
    (∃ (F : ZGroup.{u} ⥤ InternalGroup ZSet.{u}) (E : InternalGroup ZSet.{u} ⥤ ZGroup.{u}),
      F ⋙ E = 𝟭 ZGroup.{u} ∧ E ⋙ F = 𝟭 (InternalGroup ZSet.{u})) := by
  sorry

end OMA.S_mo_409060_c2
