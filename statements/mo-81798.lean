import Mathlib

namespace OMA.S_mo_81798

/-- 恰好在模 q 的互素剩余类中，素数满足严格的 Paris–Harrington 性质。
    对正整数初段的所有 d 元子集着色，要求同色集 H 的大小严格大于其最小元素。 -/
theorem main :
    ∀ (q a : ℕ), 0 < q →
      (a.Coprime q ↔
        ∀ (d r m : ℕ), 0 < r → ∃ N : ℕ,
          ∀ c : ↥((Finset.Icc 1 N).powersetCard d) → Fin r,
            ∃ (H : Finset ℕ) (hH : H.Nonempty),
              H ⊆ Finset.Icc 1 N ∧
              (∀ p ∈ H, Nat.Prime p ∧ p ≡ a [MOD q]) ∧
              max d m ≤ H.card ∧ H.min' hH < H.card ∧
              ∃ i : Fin r, ∀ s : ↥((Finset.Icc 1 N).powersetCard d), s.val ⊆ H → c s = i) := by
  sorry

end OMA.S_mo_81798
