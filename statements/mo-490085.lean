import Mathlib

namespace OMA.S_mo_490085

open CategoryTheory CategoryTheory.Limits DerivedCategory

/-- 在仿射模型 D(Mod A) 中，导出全局截面的第 n 次上同调自然同构于
原复形第 n 次上同调的底层阿贝尔群。集中在零次的模在其他次数的上同调均为零。
若 A 在 ℤ 上平坦，则导出全局截面有左伴随，其在上同调上的作用为标量扩张。 -/
theorem main :
    ∀ (A : Type) [CommRing A] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
      [HasDerivedCategory.{1} AddCommGrpCat.{0}],
    let U := forget₂ (ModuleCat.{0} A) AddCommGrpCat.{0}
    let Γ := U.mapDerivedCategory
    (∀ n : ℤ, Nonempty (Γ ⋙ homologyFunctor AddCommGrpCat n ≅
      homologyFunctor (ModuleCat A) n ⋙ U)) ∧
    Nonempty (singleFunctor (ModuleCat A) 0 ⋙ Γ ⋙ homologyFunctor AddCommGrpCat 0 ≅ U) ∧
    (∀ (M : ModuleCat.{0} A) (n : ℤ), n ≠ 0 →
      IsZero ((homologyFunctor AddCommGrpCat n).obj
        (Γ.obj ((singleFunctor (ModuleCat A) 0).obj M)))) ∧
    ((algebraMap ℤ A).Flat →
      ∃ L : DerivedCategory AddCommGrpCat.{0} ⥤ DerivedCategory (ModuleCat.{0} A),
        Nonempty (L ⊣ Γ) ∧
        ∀ n : ℤ, Nonempty (L ⋙ homologyFunctor (ModuleCat A) n ≅
          homologyFunctor AddCommGrpCat n ⋙ (forget₂ (ModuleCat ℤ) AddCommGrpCat).inv ⋙
            ModuleCat.extendScalars (algebraMap ℤ A))) := by sorry

end OMA.S_mo_490085
