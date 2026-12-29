import Mathlib

namespace OMA.S_mo_378475

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct

/-- 分类栈反例的谱序列障碍。对正维阿贝尔簇 A，考虑点到 BA 的
Leray 谱序列，H 和 F 分别表示 BA 和 A 的几何上同调，d 为纤维
的最高非零上同调次数。假设第二页有张量积分解，且正总次数的项
最终消失。则每 d + 1 个连续次数中都有非零的 H，因而忘掉分次
和群作用后，总直和仍无法嵌入任何有限维向量空间。

这里将几何谱序列作为输入，参见 Sun, L-series of Artin stacks over
finite fields, Theorem 4.8 和 Remark 4.8.1 (arXiv:1008.3689)。 -/
theorem main :
    ∀ (K : Type) [Field K] (H F : ℕ → ModuleCat.{0} K) (d : ℕ)
      (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} K)),
      0 < d → Nontrivial (H 0) → Nontrivial (F d) →
      (∀ q, d < q → Subsingleton (F q)) →
      (∀ p q : ℕ, Nonempty ((E.page 2).X (p, q) ≅ ModuleCat.of K (H p ⊗[K] F q))) →
      (∀ p q : ℕ, 0 < p + q → ∃ (r : ℤ) (hr : 2 ≤ r), IsZero ((E.page r hr).X (p, q))) →
      (∀ n : ℕ, ∃ p, n ≤ p ∧ p ≤ n + d ∧ Nontrivial (H p)) ∧
      ∀ (V : ModuleCat.{0} K) [FiniteDimensional K V]
        (f : (⨁ p : ℕ, (H p : Type)) →ₗ[K] V), ¬ Function.Injective f := by sorry

end OMA.S_mo_378475
