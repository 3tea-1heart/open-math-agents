import Mathlib

namespace OMA.S_mo_515044

open CategoryTheory CategoryTheory.Limits

/-- 取 T 为 d 次悬挂时，power T n 即 nd 次悬挂。 -/
def power {C : Type*} [Category* C] (T : C ⥤ C) : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => power T n ⋙ T

/-- 把源对象和态射一起记录，允许逐项比较两种不同分组的迭代。
第 n 项是从 TⁿD 出发，经过悬挂后的 f 和 n 次 v，再接 g 的复合。 -/
def entry {C : Type*} [Category* C] (T : C ⥤ C) {X B : C}
    (v : T.obj X ⟶ X) (g : X ⟶ B) :
    ℕ → {D : C} → (D ⟶ X) → (Σ Y : C, Y ⟶ B)
  | 0, D, f => ⟨D, f ≫ g⟩
  | n + 1, _, f => entry T v g n (T.map f ≫ v)

/-- 从第 0 项编号的严格非零族。应用中 A 为起始维数的球谱，B 为零维球谱。 -/
def StrictFamily {C : Type*} [Category* C] [HasZeroMorphisms C]
    (T : C ⥤ C) (A B : C) (e : ℕ → (Σ Y : C, Y ⟶ B)) : Prop :=
  (∀ n, (e n).2 ≠ 0) ∧
  ∃ (X : C) (v : T.obj X ⟶ X) (f : A ⟶ X) (g : X ⟶ B),
    ∀ n, entry T v g n f = e n

/-- 严格周期族的交错判据。按模 k 分组后，各组可采用不同的中间对象和自映射。
反过来，这些组能交错成由同一个自映射生成的族，并逐项保留给定的态射。 -/
theorem main :
    ∀ (C : Type*) [Category* C] [HasZeroMorphisms C]
      [HasFiniteProducts C] [HasFiniteCoproducts C]
      (T : C ⥤ C) [T.IsEquivalence] (A B : C) (k : ℕ), 0 < k →
      ∀ e : ℕ → (Σ Y : C, Y ⟶ B),
        StrictFamily T A B e ↔
          ∀ i : Fin k, StrictFamily (power T k) ((power T i.val).obj A) B
            (fun n => e (k * n + i.val)) := by sorry

end OMA.S_mo_515044
