import Mathlib

/-!
# Construction of QCoh in SAG and Issues of Presentability

Source: https://mathoverflow.net/questions/486813/construction-of-qcoh-in-sag-and-issues-of-presentability

This question investigates Lurie's construction of `QCoh` in Spectral Algebraic Geometry
(Proposition 6.2.3.4) as a right Kan extension along the Yoneda embedding, asking:
1. How right Kan extensions factor through limit-closed subcategories (e.g., stable
   categories with colimit-preserving functors) and why `QC⁻¹(C₀)` is closed under small
   colimits when `C₀` is closed under small limits.
2. Why one cannot simply pass to a larger universe and declare `C` to consist of
   presentable categories to conclude `QC(X)` is always presentable (and whether
   presentability in the larger universe disagrees with presentability in the base
   universe).

We formalize four core categorical theorems directly answering these questions:
1. **Pointwise right Kan extension factorization**: If `(R₀, α₀)` is a pointwise right Kan
   extension of `F₀ : A ⥤ C` along `i : A ⥤ B` and `U : C ⥤ D` preserves limits of shape
   `StructuredArrow b i` for every `b : B`, then `(R₀ ⋙ U, whiskerRight α₀ U)` is a
   pointwise (and global) right Kan extension of `F₀ ⋙ U` along `i`; consequently, every
   right Kan extension `(R, α)` of `F₀ ⋙ U` along `i` factors through `U` up to natural
   isomorphism (`Nonempty (R ≅ R₀ ⋙ U)`).
2. **Colimit closure of preimages under limit-preserving contravariant functors**: If
   `Q : Eᵒᵖ ⥤ D` preserves limits of shape `Jᵒᵖ` and a property `P : D → Prop` is closed
   under `Jᵒᵖ`-limits, then `{X : E | P (Q.obj (Opposite.op X))}` is closed under all
   `J`-colimits in `E`.
3. **Freyd's large-(co)completeness obstruction**: Any `Type 0`-locally-small category
   (`Category.{0, 1}`) admitting all `Type 1`-indexed products or all `Type 1`-indexed
   coproducts must be thin (a preorder). Hence no non-thin `Type 0`-locally-small category
   (such as `Set` or `Mod_R`) can be cocomplete—let alone presentable—in the larger universe.
4. **Failure of small-presentability under large limits**: The `Type 1`-large product
   category `Π (i : Type 0), Type 0` of copies of `Set` is neither `Type 0`-locally-small
   nor admits any `Type 0`-small separating family of generators.
-/

namespace OMA.S_mo_486813

open CategoryTheory CategoryTheory.Limits

/-- Global universal property of a right Kan extension `(R, α)` of `F : A ⥤ D` along `i : A ⥤ B`. -/
def IsRightKan {A B D : Type*} [Category A] [Category B] [Category D]
    (i : A ⥤ B) (F : A ⥤ D) (R : B ⥤ D) (α : i ⋙ R ⟶ F) : Prop :=
  ∀ (R' : B ⥤ D) (β : i ⋙ R' ⟶ F), ∃! τ : R' ⟶ R, Functor.whiskerLeft i τ ≫ α = β

/-- The canonical cone with vertex `R.obj b` over the comma diagram `StructuredArrow.proj b i ⋙ F`. -/
def pointwiseCone {A B D : Type*} [Category A] [Category B] [Category D]
    (i : A ⥤ B) (F : A ⥤ D) (R : B ⥤ D) (α : i ⋙ R ⟶ F) (b : B) :
    Cone (StructuredArrow.proj b i ⋙ F) where
  pt := R.obj b
  π :=
    { app := fun f => R.map f.hom ≫ α.app f.right
      naturality := by
        intro f g h
        change 𝟙 (R.obj b) ≫ (R.map g.hom ≫ α.app g.right) =
          (R.map f.hom ≫ α.app f.right) ≫ F.map h.right
        rw [Category.id_comp, Category.assoc]
        have hnat : α.app f.right ≫ F.map h.right = R.map (i.map h.right) ≫ α.app g.right :=
          (α.naturality h.right).symm
        rw [hnat, ← Category.assoc, ← R.map_comp]
        have hw : f.hom ≫ i.map h.right = g.hom := by
          simpa using h.w
        rw [hw] }

/-- Pointwise right Kan extension condition: for every `b : B`, `pointwiseCone i F R α b` is a limit cone. -/
def IsPointwiseRightKan {A B D : Type*} [Category A] [Category B] [Category D]
    (i : A ⥤ B) (F : A ⥤ D) (R : B ⥤ D) (α : i ⋙ R ⟶ F) : Prop :=
  ∀ b : B, Nonempty (IsLimit (pointwiseCone i F R α b))

/-- A category `C` admits all `J`-indexed products (expressed directly via product cones). -/
def HasProductsOfType (C : Type 1) [Category.{0, 1} C] (J : Type 1) : Prop :=
  ∀ f : J → C, ∃ (P : C) (π : ∀ j, P ⟶ f j),
    ∀ (X : C) (g : ∀ j, X ⟶ f j), ∃! u : X ⟶ P, ∀ j, u ≫ π j = g j

/-- A category `C` admits all `J`-indexed coproducts (expressed directly via coproduct cocones). -/
def HasCoproductsOfType (C : Type 1) [Category.{0, 1} C] (J : Type 1) : Prop :=
  ∀ f : J → C, ∃ (S : C) (ι : ∀ j, f j ⟶ S),
    ∀ (X : C) (g : ∀ j, f j ⟶ X), ∃! u : S ⟶ X, ∀ j, ι j ≫ u = g j

/-- Objects of the `Type 1`-large product category `∏_{i : Type 0} Type 0`. -/
abbrev LargeSetProd : Type 1 := Type 0 → Type 0

/-- Morphisms in `∏_{i : Type 0} Type 0` are coordinatewise functions. -/
abbrev LargeSetProdHom (X Y : LargeSetProd) : Type 1 := ∀ i : Type 0, X i → Y i

/-- A `Type 0`-small family `{G_a}_{a : A}` of objects in `∏_{i : Type 0} Type 0` is separating
    (generating) if distinct parallel morphisms can always be distinguished by precomposition
    with a morphism from some `G_a`. -/
def IsSeparatingFamily (A : Type 0) (G : A → LargeSetProd) : Prop :=
  ∀ (X Y : LargeSetProd) (f g : LargeSetProdHom X Y),
    (∀ (a : A) (h : LargeSetProdHom (G a) X),
      (fun i x => f i (h i x)) = (fun i x => g i (h i x))) → f = g

theorem main :
    (∀ (A B C D : Type) [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
      (i : A ⥤ B) (F₀ : A ⥤ C) (U : C ⥤ D) (R₀ : B ⥤ C) (α₀ : i ⋙ R₀ ⟶ F₀),
      IsPointwiseRightKan i F₀ R₀ α₀ →
      (∀ b : B, PreservesLimitsOfShape (StructuredArrow b i) U) →
      IsPointwiseRightKan i (F₀ ⋙ U) (R₀ ⋙ U) (Functor.whiskerRight α₀ U) ∧
      IsRightKan i (F₀ ⋙ U) (R₀ ⋙ U) (Functor.whiskerRight α₀ U) ∧
      (∀ (R : B ⥤ D) (α : i ⋙ R ⟶ F₀ ⋙ U),
        IsRightKan i (F₀ ⋙ U) R α → Nonempty (R ≅ R₀ ⋙ U))) ∧
    (∀ (J E D : Type) [SmallCategory J] [SmallCategory E] [SmallCategory D]
      (Q : Eᵒᵖ ⥤ D) [PreservesLimitsOfShape Jᵒᵖ Q]
      (P : D → Prop),
      (∀ (K : Jᵒᵖ ⥤ D) (c : Cone K), IsLimit c → (∀ j, P (K.obj j)) → P c.pt) →
      ∀ (K : J ⥤ E) (c : Cocone K), IsColimit c →
        (∀ j, P (Q.obj (Opposite.op (K.obj j)))) → P (Q.obj (Opposite.op c.pt))) ∧
    (∀ (C : Type 1) [Category.{0, 1} C],
      (HasProductsOfType C (Type 0) ∨ HasCoproductsOfType C (Type 0)) →
      ∀ (X Y : C), Subsingleton (X ⟶ Y)) ∧
    ((∃ X Y : LargeSetProd, ¬ Small.{0} (LargeSetProdHom X Y)) ∧
      (∀ (A : Type 0) (G : A → LargeSetProd), ¬ IsSeparatingFamily A G)) := by
  sorry

end OMA.S_mo_486813
