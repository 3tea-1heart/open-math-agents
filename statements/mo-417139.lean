import Mathlib

namespace OMA.S_mo_417139

open CategoryTheory LowerSet

/-- 离散空间 X 的扩充 Ran 空间的开集是有限子集偏序中的下集。
这里用任意开覆盖的余等化子泛性质表述集合值余层条件。 -/
def IsCosheaf {X : Type} (F : LowerSet (Finset X) ⥤ Type) : Prop :=
  ∀ (U : LowerSet (Finset X)) (ι : Type) (V : ι → LowerSet (Finset X))
    (inc : ∀ i, V i ≤ U), (∀ s ∈ U, ∃ i, s ∈ V i) →
    ∀ (Z : Type) (g : ∀ i, F.obj (V i) → Z),
      (∀ i j (W : LowerSet (Finset X)) (p : W ≤ V i) (q : W ≤ V j) (z : F.obj W),
        g i (F.map (homOfLE p) z) = g j (F.map (homOfLE q) z)) →
      ∃! k : F.obj U → Z, ∀ i z, k (F.map (homOfLE (inc i)) z) = g i z

/-- 各点的带基点集合给出的标记模型。标记在某个属于 U 的有限配置外均为基点。 -/
def labels {X : Type} (A : X → Type) (e : ∀ x, A x) : LowerSet (Finset X) ⥤ Type where
  obj U := {f : ∀ x, A x // ∃ s ∈ U, ∀ x, x ∉ s → f x = e x}
  map h := TypeCat.ofHom fun f => ⟨f.val, by
    obtain ⟨s, hs, he⟩ := f.property
    exact ⟨s, h.le hs, he⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
/-- 零维离散情形下，忘掉额外乘法结构后的本质像判据。
只需在主开集上检验有限乘积分解和沿包含映射插入单位的相容性。 -/
theorem main :
    ∀ (X : Type) (A : X → Type) (e : ∀ x, A x) (F : LowerSet (Finset X) ⥤ Type),
      Nonempty (F ≅ labels A e) ↔
        IsCosheaf F ∧
        ∃ b : ∀ s : Finset X, F.obj (Iic s) ≃ (∀ x : ↥s, A x.val),
          ∀ (s t : Finset X) (h : s ≤ t) (z : F.obj (Iic s)) (x : ↥t),
            b t (F.map (homOfLE (Iic_le.mpr (mem_Iic_iff.mpr h))) z) x =
              if hx : x.val ∈ s then b s z ⟨x.val, hx⟩ else e x.val := by sorry

end OMA.S_mo_417139
