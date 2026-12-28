import Mathlib

namespace OMA.S_mo_197907

open CategoryTheory Simplicial MorphismProperty

/-- n-平凡分层单纯集。顶点不标记，退化单形及维数高于 n 的单形均标记。 -/
structure Strat (n : ℕ) where
  obj : SSet.{0}
  thin : ∀ k : ℕ, Set (obj _⦋k⦌)
  vertices : thin 0 = ∅
  degen : ∀ k, obj.degenerate k ⊆ thin k
  high : ∀ k, n < k → ∀ x, x ∈ thin k

/-- 态射为保持标记的单纯映射。 -/
instance (n : ℕ) : Category.{0} (Strat n) where
  Hom X Y := { f : X.obj ⟶ Y.obj // ∀ k, ∀ x ∈ X.thin k, f.app _ x ∈ Y.thin k }
  id X := ⟨𝟙 X.obj, fun _ _ hx ↦ hx⟩
  comp f g := ⟨f.1 ≫ g.1, fun k x hx ↦ g.2 k _ (f.2 k x hx)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- 原问题建议的余纤维化类。 -/
def cof (n : ℕ) : MorphismProperty (Strat n) :=
  fun _ _ i ↦ Mono i.1

/-- 底层映射对每个标准单形的边界包含有右提升性质，且映射反射标记。 -/
def trivFib (n : ℕ) : MorphismProperty (Strat n) :=
  fun X Y p ↦ SSet.modelCategoryQuillen.I.rlp p.1 ∧
    ∀ k, ∀ x : X.obj _⦋k⦌, p.1.app _ x ∈ Y.thin k → x ∈ X.thin k

/-- 对每个 n，底层单射恰为单态射。它们与上述右类构成弱分解系统，
该系统有函子性分解，且可由各维边界包含和第 1 至 n 维的标记扩张生成。 -/
theorem main : ∀ n : ℕ,
    cof n = monomorphisms (Strat n) ∧
    IsWeakFactorizationSystem (cof n) (trivFib n) ∧
    HasFunctorialFactorization (cof n) (trivFib n) ∧
    ∃ J : ℕ ⊕ Fin n → Arrow (Strat n),
      (ofHoms (fun k ↦ (J k).hom)).rlp = trivFib n := by sorry

end OMA.S_mo_197907
