import Mathlib

namespace OMA.S_mo_463296

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set

/-- 模型中对象 y 的序数部分。E 表示隶属关系，o 给出标准序数在模型中的编码。 -/
def ordTrace {L : FirstOrder.Language.{0, 0}} {M : Type 1} [L.Structure M]
    (E : L.Relations 2) (o : Ordinal.{0} ↪ M) (y : M) : Set Ordinal.{0} :=
  {α | RelMap E ![o α, y]}

/-- Friedman–Honzik 定义 2.4(i) 中的相邻嵌入对外部覆盖的限制。
假定序数的成员正确，F 按递增顺序枚举每个对象的序数部分。
若外部有连续严格递增的临界点序列 κ，则对任意无限基数 μ 及下界 ν，
都有 μ 个临界点组成的集合，覆盖它的每个模型对象都含有超过 ν 个序数。
特别地，取不可数的 μ 和 ν = μ 即排除外部的同基数覆盖。 -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (M : Type 1) [L.Structure M]
      (E : L.Relations 2) (F : L.Functions 2) (o : Ordinal.{0} ↪ M),
    (∀ (x : M) (α : Ordinal.{0}), RelMap E ![x, o α] ↔ ∃ β < α, x = o β) →
    (∀ y : M, ∃ δ : Ordinal.{0}, ∃ e : Iio δ ≃o ordTrace E o y,
      ∀ i : Iio δ, funMap F ![y, o i.val] = o (e i).val) →
    ∀ κ : Ordinal.{0} → Ordinal.{0}, Order.IsNormal κ →
    (∀ i, ∃ j : M ↪ₑ[L] M, (∀ α < κ i, j (o α) = o α) ∧
      j (o (κ i)) = o (κ (i + 1))) →
    ∀ μ ν : Cardinal.{0}, ℵ₀ ≤ μ →
      ∃ X : Set Ordinal.{0}, X ⊆ range κ ∧ #X = lift.{1} μ ∧
        ∀ y : M, X ⊆ ordTrace E o y → lift.{1} ν < #(ordTrace E o y) := by sorry

end OMA.S_mo_463296
