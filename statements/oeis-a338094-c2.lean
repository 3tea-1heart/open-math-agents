-- corrects: oeis-a338094
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A338094, https://oeis.org/A338094
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a338094_c2

theorem main :
    (∀ n : ℕ, 0 < n → ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ∧
    (∀ m : ℕ, 1987 < m → m % 8 ≠ 0 → m % 8 ≠ 6 →
      ∃ x y z w k : ℕ, 0 < k ∧ x + y = 4 ^ k ∧ m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  sorry

end OMA.S_oeis_a338094_c2
