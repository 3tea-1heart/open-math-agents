import Mathlib

namespace OMA.S_mo_379162

open CategoryTheory AlgebraicGeometry

/-- 仿射概形上的拟凝聚模层。 -/
abbrev QCoh (R : CommRingCat.{0}) :=
  (SheafOfModules.isQuasicoherent.{0} (Spec R).ringCatSheaf).FullSubcategory

/-- Noetherian 仿射概形上的凝聚层采用仿射刻画，即全局截面有限生成的拟凝聚层。 -/
abbrev Coh (R : CommRingCat.{0}) :=
  ((ModuleCat.isFG.{0} R).inverseImage
    ((SheafOfModules.isQuasicoherent.{0} (Spec R).ringCatSheaf).ι ⋙
      moduleSpecΓFunctor (R := R))).FullSubcategory

/-- 有界导出范畴三角等价，且无界导出范畴的标准 t-结构以 D 为心。 -/
def DerivedComparison (C D : Type 1) [Category.{0} C] [Category.{0} D] [Abelian D] : Prop :=
  ∃ a : Abelian C,
    letI : Abelian C := a
    letI := HasDerivedCategory.standard C
    letI := HasDerivedCategory.standard D
    (∃ (E : DerivedCategory.Bounded C ≌ DerivedCategory.Bounded D)
        (_ : E.functor.CommShift ℤ), E.functor.IsTriangulated) ∧
    Nonempty ((DerivedCategory.TStructure.t (C := C)).Heart D)

theorem main : ∀ (R : CommRingCat.{0}),
    DerivedComparison (QCoh R) (ModuleCat.{0} R) ∧
    ∀ [IsNoetherianRing R], DerivedComparison (Coh R) (FGModuleCat.{0} R) := by sorry

end OMA.S_mo_379162
