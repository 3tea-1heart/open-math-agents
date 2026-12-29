-- corrects: oeis-a338139
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A338139, https://oeis.org/A338139
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a338139_c2

theorem main :
    (∀ n : ℕ, 0 < n → ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k) ∧
    (∀ n : ℕ, 0 < n → (n % 4 = 1 ∨ n % 4 = 2) →
      ∃ x y z w k : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 4 ^ k) := by
  sorry

end OMA.S_oeis_a338139_c2
