import Mathlib

namespace OMA.S_mo_348596

open CategoryTheory CategoryTheory.Limits DerivedCategory

/-- 对忠实正合函子（例如凝聚层到所有模层的嵌入），有界导出比较函子为满函子
当且仅当它诱导到上同调有界且逐次属于原函子本质像的全子范畴的等价。 -/
theorem main :
    ∀ (A B : Type 1) [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
      [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B]
      (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [F.Faithful],
      let G : Bounded A ⥤ DerivedCategory B := Bounded.ι ⋙ F.mapDerivedCategory
      let P : ObjectProperty (DerivedCategory B) := fun X =>
        DerivedCategory.TStructure.t.bounded X ∧
          ∀ i : ℤ, F.essImage ((homologyFunctor B i).obj X)
      G.Full ↔ ∃ E : Bounded A ≌ P.FullSubcategory, Nonempty (E.functor ⋙ P.ι ≅ G) := by sorry

end OMA.S_mo_348596
