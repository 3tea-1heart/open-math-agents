import Mathlib

namespace OMA.S_mo_442996

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

/-- 在同伦范畴层面用环对象 A 和 E 表示两种上同调，次数和扭转可吸收到测试对象 X 中。
取值于 G 不变类的变换保持自然性、单位和外积，当且仅当它由唯一的 G 不变环态射诱导，
且满射性有如下三角判据。令 F 为所有群作用差值组成的态射的纤维，D 为环态射的余纤维。
在每个 X 上，满射性等价于复合 F ⟶ E.X ⟶ D 在 Hom(X, -) 上诱导零映射。 -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [HasZeroObject C]
      [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
      [Pretriangulated C] (A E : Mon C) (G : Type) [Group G] (ρ : G →* End E)
      [HasProduct (fun _ : G => E.X)]
      (c : ∀ X : C, (X ⟶ A.X) → {y : X ⟶ E.X // ∀ g : G, y ≫ (ρ g).hom = y}),
    ((∀ (X Y : C) (f : X ⟶ Y) (a : Y ⟶ A.X), (c X (f ≫ a)).1 = f ≫ (c Y a).1) ∧
      (c (𝟙_ C) η[A.X]).1 = η[E.X] ∧
      (∀ (X Y : C) (a : X ⟶ A.X) (b : Y ⟶ A.X),
        (c (X ⊗ Y) ((a ⊗ₘ b) ≫ μ[A.X])).1 = ((c X a).1 ⊗ₘ (c Y b).1) ≫ μ[E.X])) ↔
    ∃! cl : A ⟶ E,
      (∀ g : G, cl ≫ ρ g = cl) ∧
      (∀ (X : C) (a : X ⟶ A.X), (c X a).1 = a ≫ cl.hom) ∧
      ∃ (F D : C) (i : F ⟶ E.X) (q : E.X ⟶ D)
        (s : (∏ᶜ fun _ : G => E.X) ⟶ F⟦(1 : ℤ)⟧) (t : D ⟶ A.X⟦(1 : ℤ)⟧),
        Triangle.mk i (Pi.lift (f := fun _ : G => E.X) (fun g => (ρ g).hom - 𝟙 E.X)) s
          ∈ distTriang C ∧
        Triangle.mk cl.hom q t ∈ distTriang C ∧
        ∀ X : C, Function.Surjective (c X) ↔ ∀ u : X ⟶ F, u ≫ i ≫ q = 0 := by sorry

end OMA.S_mo_442996
