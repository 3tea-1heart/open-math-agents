import Mathlib

namespace OMA.S_marton_polynomial_freiman_ruzsa_constant

open scoped Pointwise

/-- Marton 覆盖指数的下界。对任意大的倍增参数 K，存在一个二元 Hamming 球，
使得每个大小至多为球大小的子空间都需要超过 K^1.46601 个陪集才能覆盖该球。 -/
theorem main :
    ∀ K₀ : ℝ, ∃ m : ℕ, 0 < m ∧ ∃ K : ℝ, max 1 K₀ < K ∧
      let A := Finset.univ.filter
        (fun x : Fin (1264 * m) → ZMod 2 => hammingNorm x ≤ 119 * m)
      A.Nonempty ∧ ((A + A).card : ℝ) ≤ K * A.card ∧
      ∀ H : Submodule (ZMod 2) (Fin (1264 * m) → ZMod 2), Nat.card H ≤ A.card →
        ∀ T : Finset (Fin (1264 * m) → ZMod 2),
          (∀ x ∈ A, ∃ t ∈ T, x - t ∈ H) → K ^ (1.46601 : ℝ) < T.card := by
  sorry

end OMA.S_marton_polynomial_freiman_ruzsa_constant
