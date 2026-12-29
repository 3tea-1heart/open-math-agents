-- corrects: oeis-a338095
import Mathlib.Data.Nat.Basic

/- Zhi-Wei Sun, OEIS A338095, https://oeis.org/A338095
   This adds the second claim omitted from the first edition by @JeremyDevs. -/

namespace OMA.S_oeis_a338095_c2

theorem main :
    (∀ n : ℕ, ∃ x y z w j : ℕ, x ≤ y ∧ 0 < j ∧ x + y + 2 * z = 2 ^ j ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ∧
    (∀ m : ℕ, 10840 < m → m % 8 ≠ 0 → m % 8 ≠ 2 →
      ∃ x y z w k : ℕ, 0 < k ∧ x + y + 2 * z = 4 ^ k ∧
        m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  sorry

end OMA.S_oeis_a338095_c2
