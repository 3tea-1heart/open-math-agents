import Mathlib

namespace OMA.S_mo_402035

open CategoryTheory CategoryTheory.Limits TopologicalSpace

/-- 在余切丛模型中，i 是局部检验函数的芽，p i 是检验点处的微分，
μ i 取相应的局部 Morse 复形。一个余切向量可以对应多个检验。 -/
def microsupport {P : Type*} [TopologicalSpace P] {I : Type*}
    {C D : Type*} [Category* C] [Category* D]
    (p : I → P) (μ : I → C ⥤ D) (F : C) : Set P :=
  closure (p '' {i | ¬ IsZero ((μ i).obj F)})

/-- 在开集 U 上做微局部化时应当消去的对象。 -/
def invisible {P : Type*} [TopologicalSpace P] {I : Type*}
    {C D : Type*} [Category* C] [Category* D]
    (p : I → P) (μ : I → C ⥤ D) (U : Opens P) : ObjectProperty C :=
  fun F => microsupport p μ F ⊆ (U : Set P)ᶜ

/-- 微局部层的 Verdier 商预层。在任意正合检验族下，商范畴给出严格的限制函子，
开覆盖上的限制联合检测同构，且对象在各邻域商中的非消失性恢复其微支撑。
这里处理层化之前的构造。 -/
theorem main :
    ∀ (P : Type*) [TopologicalSpace P] (I : Type*) (p : I → P)
      (C : Type*) [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
      (D : Type*) [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
      [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
      (μ : I → C ⥤ D) [∀ i, (μ i).CommShift ℤ] [∀ i, (μ i).IsTriangulated],
    let W := fun U : Opens P => (invisible p μ U).trW
    (∀ U, (invisible p μ U).IsTriangulated) ∧
    (∀ (U : Opens P) (F G : C) (f : F ⟶ G),
      IsIso ((W U).Q.map f) ↔ ∀ i, p i ∈ U → IsIso ((μ i).map f)) ∧
    (∀ (F : C) (x : P), x ∈ microsupport p μ F ↔
      ∀ U : Opens P, x ∈ U → ¬ IsZero ((W U).Q.obj F)) ∧
    ∃ res : ∀ U V : Opens P, V ≤ U → (W U).Localization ⥤ (W V).Localization,
      (∀ U V h, (W U).Q ⋙ res U V h = (W V).Q) ∧
      (∀ U, res U U le_rfl = 𝟭 _) ∧
      (∀ U V B h k, res U V h ⋙ res V B k = res U B (le_trans k h)) ∧
      ∀ (J : Type*) (V : J → Opens P) (X Y : (W (iSup V)).Localization) (a : X ⟶ Y),
        IsIso a ↔ ∀ j, IsIso ((res (iSup V) (V j) (le_iSup V j)).map a) := by sorry

end OMA.S_mo_402035
