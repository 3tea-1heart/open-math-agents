import Mathlib

namespace OMA.S_mo_304740

open Cardinal Set

/-- ℵ₂ 个节点，前驱良序，且每条链至多有 ℵ₁ 个节点。
若所有反链也至多有 ℵ₁ 个节点，则各层同样小，树高必为 ω₂。 -/
def TreeWithoutLongChains (T : Type) [PartialOrder T] : Prop :=
  #T = Order.succ ℵ₁ ∧
  WellFounded ((· < ·) : T → T → Prop) ∧
  (∀ t : T, IsChain (· ≤ ·) (Iic t)) ∧
  ∀ B : Set T, IsChain (· ≤ ·) B → #B ≤ ℵ₁

/-- 用 ℵ₁ 种颜色给 S 着色，使每个颜色类都是反链。 -/
def Special {T : Type} [PartialOrder T] (S : Set T) : Prop :=
  ∃ c : T → (ℵ₁ : Cardinal.{0}).out, ∀ x ∈ S, ∀ y ∈ S, x < y → c x ≠ c y

/-- ℵ₂-Souslin 假设等价于以下分解性质。
任一非特殊子集 S 都有相对向下封闭的非特殊部分 K，余集在 S 中特殊。
K 内每个节点的严格上锥仍非特殊，且删去任一特殊集后仍含 ℵ₂ 元反链。 -/
theorem main :
    (∀ (T : Type) [PartialOrder T], TreeWithoutLongChains T →
      ∃ A : Set T, IsAntichain (· ≤ ·) A ∧ #A = Order.succ ℵ₁) ↔
    (∀ (T : Type) [PartialOrder T], TreeWithoutLongChains T →
      ∀ S : Set T, ¬ Special S →
        ∃ K ⊆ S, ¬ Special K ∧ Special (S \ K) ∧
          (∀ x ∈ S, ∀ y ∈ K, x ≤ y → x ∈ K) ∧
          ∀ x ∈ K, ¬ Special (K ∩ Ioi x) ∧
            ∀ D : Set T, Special D →
              ∃ A ⊆ (K ∩ Ioi x) \ D, IsAntichain (· ≤ ·) A ∧ #A = Order.succ ℵ₁) := by
  sorry

end OMA.S_mo_304740
