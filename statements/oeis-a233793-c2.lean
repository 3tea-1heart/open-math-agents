-- corrects: oeis-a233793
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/- Zhi-Wei Sun, OEIS A233793, https://oeis.org/A233793
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a233793_c2

theorem main :
    (∀ n : ℕ, 1 < n → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n) ∧
    (∀ n : ℕ, 180 < n → n ∉ ({284, 293, 371, 542, 788, 1274} : Finset ℕ) →
      ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ p + ArithmeticFunction.sigma 1 (m ^ 2) = 2 * n) := by
  sorry

end OMA.S_oeis_a233793_c2
