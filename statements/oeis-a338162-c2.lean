-- corrects: oeis-a338162
import Mathlib.Data.Nat.Basic

/- Zhi-Wei Sun, OEIS A338162, https://oeis.org/A338162
   This adds the second claim omitted from the first edition by @JeremyDevs. -/

namespace OMA.S_oeis_a338162_c2

theorem main :
    (∀ n : ℕ, ∃ x y z w k : ℕ, z ≤ w ∧ x ^ 2 + 7 * y ^ 2 = 2 ^ k ∧
      4 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ∧
    (∀ m a b : ℕ, 1 < m → m = 2 ^ a * (2 * b + 1) →
      ((0 < a ∧ a % 2 = 0) ∨ b % 2 = 0) →
      ∃ x y z w k : ℕ, 0 < k ∧ x ^ 2 + 7 * y ^ 2 = 2 ^ k ∧
        m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  sorry

end OMA.S_oeis_a338162_c2
