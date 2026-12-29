-- corrects: oeis-a337082
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A337082, https://oeis.org/A337082
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a337082_c2

theorem main :
    (∀ n : ℕ, 0 < n → ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (2 * x ^ 2 + 4 * y ^ 2 - 7 * x * y : ℤ) = 2 ^ k) ∧
    (∀ n : ℕ, 0 < n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ x y z w k : ℕ, 0 < k ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (2 * x ^ 2 + 4 * y ^ 2 - 7 * x * y : ℤ) = 4 ^ k) := by
  sorry

end OMA.S_oeis_a337082_c2
