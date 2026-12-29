import Mathlib

namespace OMA.S_mo_4296

open CategoryTheory

/-- 沿区间的平行移动为 g 时，B 端的自同构群为 B ∩ gKg⁻¹。 -/
def isotropy {G : Type} [Group G] (B K : Subgroup G) (g : G) : Subgroup G :=
  B ⊓ K.comap (MulAut.conj g).symm.toMonoidHom

/-- 群 H 对自身的共轭作用群胚。 -/
abbrev Conjugation (H : Type) [Group H] := ActionCategory (ConjAct H) H

/-- 离散群模型中，带 K、B 两端约化的区间群胚是 BK → BG ← BB 的逗号范畴。
从圆周群胚 Bℤ 到它的函子描述圆柱。按区间双陪集分解后，各分支是相应
自同构群的共轭作用群胚，绕行 n 次的两端平行移动由同一元素的 n 次幂决定。 -/
theorem main :
    ∀ (G : Type) [Group G] (B K : Subgroup G),
      ∃ e : (Σ q : DoubleCoset.Quotient (B : Set G) K, Conjugation (isotropy B K q.out)) ≌
          (SingleObj (Multiplicative ℤ) ⥤ Comma K.subtype.toFunctor B.subtype.toFunctor),
        ∀ X, let F := e.functor.obj X
             (F.obj (SingleObj.star _)).hom = X.1.out ∧
             ∀ n : Multiplicative ℤ,
               let u := F.map (SingleObj.toEnd (Multiplicative ℤ) n)
               let b := (X.2.back : G) ^ n.toAdd
               (u.right : B).val = b ∧ (u.left : K).val = X.1.out⁻¹ * b * X.1.out := by sorry

end OMA.S_mo_4296
