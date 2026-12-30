import Mathlib

namespace OMA.S_mo_260006

open CategoryTheory

/-- 第一问的上同调模型。给定指数短正合列 ℤ → 𝒪 → 𝒪ˣ，以连接映射
δ : H²(𝒪ˣ) → H³(ℤ) 的核表示拓扑平凡的类。用坐标 u 把 H²(𝒪)
写成有限维实向量空间 V，P 是整周期的像。指数映射诱导 V/P 到该核
的加法同构。若周期群有有限 ℤ-基，则商拓扑为 Hausdorff 当且仅当
这组基在 ℝ 上仍线性无关。这里仅使用指数列的短正合性。 -/
theorem main :
    ∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C)
      [HasSheafify J AddCommGrpCat.{0}] [HasExt.{0} (Sheaf J AddCommGrpCat.{0})],
    let Z := (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ))
    ∀ (O U : Sheaf J AddCommGrpCat.{0}) (ι : Z ⟶ O) (exp : O ⟶ U)
      (h₀ : ι ≫ exp = 0) (hs : (ShortComplex.mk ι exp h₀).ShortExact)
      (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (u : O.H 2 ≃+ V),
    let δ : U.H 2 →+ Z.H 3 := hs.extClass.postcomp Z (show 2 + 1 = 3 from rfl)
    let P := (u.toAddMonoidHom.comp (Sheaf.H.map ι 2)).range
    (∃ e : (V ⧸ P) ≃+ δ.ker,
      ∀ x : O.H 2, (e (QuotientAddGroup.mk (u x))).val = Sheaf.H.map exp 2 x) ∧
    (∀ (n : ℕ) (p : Fin n → V), LinearIndependent ℤ p →
      (Submodule.span ℤ (Set.range p)).toAddSubgroup = P →
      (T2Space (V ⧸ P) ↔ LinearIndependent ℝ p)) := by sorry

end OMA.S_mo_260006
