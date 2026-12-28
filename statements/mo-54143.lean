import Mathlib

namespace OMA.S_mo_54143

/-- 通用 ℝ⁴ 的候选 Kirby 图在有限个 4-手柄情形下的关联障碍。
Hᵢ 是各维手柄的指标集，dᵢ 是域 K 上手柄边界矩阵的列。假设 3-手柄有无穷多个，
且第 2 至 4 维同调消失。任意边界线性无关的 2-手柄族 S 都可扩充到 B，
使 B 的边界构成边界像的基。除与 4-手柄配对的有限多个以外，3-手柄可沿非零
关联系数单射地配给 B 外的 2-手柄，且其边界限制到 B 外后构成一组基。
取 K = ZMod 2 时配对要求关联系数为奇数。这里的配对仅指代数关联。 -/
theorem main :
    ∀ (K : Type) [Field K] (H₁ H₂ H₃ H₄ : Type) [Infinite H₃] [Finite H₄]
      (d₂ : H₂ → H₁ →₀ K) (d₃ : H₃ → H₂ →₀ K) (d₄ : H₄ → H₃ →₀ K),
      LinearIndependent K d₄ →
      Submodule.span K (Set.range d₄) = LinearMap.ker (Finsupp.linearCombination K d₃) →
      Submodule.span K (Set.range d₃) = LinearMap.ker (Finsupp.linearCombination K d₂) →
      ∀ S : Set H₂, LinearIndepOn K d₂ S →
        ∃ (B : Set H₂) (T : Set H₃),
          S ⊆ B ∧ LinearIndepOn K d₂ B ∧
          Submodule.span K (d₂ '' B) = Submodule.span K (Set.range d₂) ∧
          T.Infinite ∧ (Bᶜ : Set H₂).Infinite ∧
          Function.Bijective (Finsupp.linearCombination K
            (fun i : T => (d₃ i.val).subtypeDomain (fun j => j ∉ B))) ∧
          ∃ (p₄ : H₄ ≃ ↥(Tᶜ : Set H₃)) (p₃ : T ↪ ↥(Bᶜ : Set H₂)) (p₂ : B ↪ H₁),
            (∀ i, d₄ i (p₄ i).val ≠ 0) ∧
            (∀ i : T, d₃ i.val (p₃ i).val ≠ 0) ∧
            (∀ i : B, d₂ i.val (p₂ i) ≠ 0) := by sorry

end OMA.S_mo_54143
