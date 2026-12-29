-- corrects: oeis-a233204
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A233204, https://oeis.org/A233204
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a233204_c2

theorem main :
    (∀ n : ℕ, 3 < n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧
      (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime) ∧
    (∀ n : ℕ, 2 < n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = n ∧
      (2 ^ k * Nat.nth Nat.Prime (m - 1) - 3).Prime) := by
  sorry

end OMA.S_oeis_a233204_c2
