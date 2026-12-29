import Mathlib

namespace OMA.S_mo_496254

open CategoryTheory

/-- 取全子范畴，故单调映射无须保持最小元。 -/
def hasLeast : ObjectProperty PartOrd.{0} := fun P => ∃ p : P, IsBot p

/-- 同样，单调映射无须保持最大元。 -/
def hasGreatest : ObjectProperty PartOrd.{0} := fun P => ∃ p : P, IsTop p

/-- 偏序集视为小范畴时，可逆自然变换只能连接相等的函子。
两个全子范畴的普通范畴由对偶给出等价。保留全部自然变换后，
两边各有一个对象，使得以它为靶的任何 Hom 范畴都无法在另一边匹配。 -/
theorem main :
    (∀ (P Q : PartOrd.{0}) (F G : P ⥤ Q),
      Subsingleton (F ⟶ G) ∧ (Nonempty (F ≅ G) ↔ F = G)) ∧
    (∃ e : hasLeast.FullSubcategory ≌ hasGreatest.FullSubcategory,
      e.functor ⋙ hasGreatest.ι = hasLeast.ι ⋙ PartOrd.dual) ∧
    (∃ A : hasLeast.FullSubcategory,
      ∀ (B : hasLeast.FullSubcategory) (X Y : hasGreatest.FullSubcategory),
        ¬ Nonempty ((B.obj ⥤ A.obj) ≌ (X.obj ⥤ Y.obj))) ∧
    (∃ X : hasGreatest.FullSubcategory,
      ∀ (Y : hasGreatest.FullSubcategory) (A B : hasLeast.FullSubcategory),
        ¬ Nonempty ((Y.obj ⥤ X.obj) ≌ (A.obj ⥤ B.obj))) := by sorry

end OMA.S_mo_496254
