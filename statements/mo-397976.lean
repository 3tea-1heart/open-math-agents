import Mathlib

namespace OMA.S_mo_397976

open AlgebraicGeometry CategoryTheory

/-- 原帖 Type II 在额外直线对应的点不属于交曲线时的正规性障碍。
取 X 为未被整体收缩的整分支，f 为收缩在该分支上的限制。
前两个条件用泛点和函数域表述双有理性。 -/
theorem main :
    ∀ (X Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
      (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f],
      f (genericPoint X) = genericPoint Y →
      IsIso (f.stalkMap (genericPoint X)) →
      ∀ (q : Y) (C : Set X) (p : X),
        IsClosed C → C.Nonempty → p ∉ C → f ⁻¹' {q} = insert p C →
        ¬ IsIntegrallyClosed (Y.presheaf.stalk q) := by sorry

end OMA.S_mo_397976
