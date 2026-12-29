-- corrects: mo-424268
import Mathlib

/-!
# No horizontal composition makes cochain complexes and cochain homotopies a 2-category

Source: https://mathoverflow.net/questions/424268
Credit: @yhay81

The question: for an additive category `V`, is there any formula for the horizontal composition of
cochain homotopies in `CoCh(V)` that yields a cochain homotopy and respects all axioms of a
2-category, or can there be no such formula?

The former edition only said that the two composites built from the usual whiskerings do not always
agree for complexes of abelian groups. Here the horizontal composition is an arbitrary operation.

Conventions. An additive category is a preadditive category with finite biproducts.
Objects are the `ℤ`-indexed cochain complexes over `V`, 1-cells are cochain maps,
2-cells `f ⟹ f'` are the cochain homotopies themselves (Mathlib's `Homotopy f f'`, not homotopy
classes), and vertical composition is addition (`Homotopy.trans`), as in the source.
`HorizontalComposition V` is any operation on 2-cells, with no naturality or formula assumed, that
satisfies the axioms listed in the source: associativity, the identity 2-cells of the identity
1-cells as units, preservation of vertical units, and middle four interchange. Associativity and
the unit laws compare the underlying families of maps `A.X i ⟶ B.X j`, because the 1-cells on the
two sides agree only up to a propositional equality.

The theorem: such an operation exists only in the degenerate case where every object of `V` is zero.
So for every additive category with a nonzero object the answer to the question is negative. This
includes the one-parameter family of formulas in the update of the source.

Idea of the proof: for a contractible complex `A`, interchange with a homotopy from `𝟙 A` to `0`
shows that a 2-cell `0 ⟹ 0 : X ⟶ A` is unchanged by whiskering with `0 : A ⟶ A`, which factors
through the zero complex and so sends it to the zero homotopy; but some such 2-cell is nonzero.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_424268_c2

universe v u

/-- A horizontal composition of cochain homotopies which, together with composition of cochain maps
and addition of homotopies as vertical composition, satisfies the axioms of a 2-category. -/
structure HorizontalComposition (V : Type u) [Category.{v} V] [Preadditive V] where
  /-- The horizontal composite of `α : f ⟹ f'` and `β : g ⟹ g'`, a homotopy `gf ⟹ g'f'`. -/
  hcomp : ∀ {A B C : CochainComplex V ℤ} {f f' : A ⟶ B} {g g' : B ⟶ C},
    Homotopy f f' → Homotopy g g' → Homotopy (f ≫ g) (f' ≫ g')
  /-- Horizontal composition is associative. -/
  assoc : ∀ {A B C D : CochainComplex V ℤ} {f f' : A ⟶ B} {g g' : B ⟶ C} {h h' : C ⟶ D}
    (α : Homotopy f f') (β : Homotopy g g') (γ : Homotopy h h'),
    (hcomp (hcomp α β) γ).hom = (hcomp α (hcomp β γ)).hom
  /-- The identity 2-cell of `𝟙 A` is a unit on one side. -/
  id_hcomp : ∀ {A B : CochainComplex V ℤ} {f f' : A ⟶ B} (α : Homotopy f f'),
    (hcomp (Homotopy.refl (𝟙 A)) α).hom = α.hom
  /-- The identity 2-cell of `𝟙 B` is a unit on the other side. -/
  hcomp_id : ∀ {A B : CochainComplex V ℤ} {f f' : A ⟶ B} (α : Homotopy f f'),
    (hcomp α (Homotopy.refl (𝟙 B))).hom = α.hom
  /-- Horizontal composition preserves vertical units. -/
  hcomp_refl : ∀ {A B C : CochainComplex V ℤ} (f : A ⟶ B) (g : B ⟶ C),
    hcomp (Homotopy.refl f) (Homotopy.refl g) = Homotopy.refl (f ≫ g)
  /-- The middle four interchange law. -/
  interchange : ∀ {A B C : CochainComplex V ℤ} {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ C}
    (α : Homotopy f f') (α' : Homotopy f' f'') (β : Homotopy g g') (β' : Homotopy g' g''),
    hcomp (α.trans α') (β.trans β') = (hcomp α β).trans (hcomp α' β')

theorem main : ∀ (V : Type u) [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V],
    Nonempty (HorizontalComposition V) ↔ ∀ X : V, IsZero X := by
  sorry

end OMA.S_mo_424268_c2
