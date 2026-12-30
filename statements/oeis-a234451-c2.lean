-- corrects: oeis-a234451
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A234451, https://oeis.org/A234451
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a234451_c2

theorem main :
    (∀ n : ℕ, 9 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime) ∧
    (∀ n : ℕ, 13 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e - 3).Prime) := by
  sorry

end OMA.S_oeis_a234451_c2
