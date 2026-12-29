-- corrects: oeis-a230261
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A230261, https://oeis.org/A230261
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a230261_c2

theorem main :
    (∀ n : ℕ, 3 < n → ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧
      p + q = 2 * n - 1) ∧
    (∀ m : ℕ, 6 < m → Odd m →
      ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 2 + 1).Prime ∧ p + q = m) := by
  sorry

end OMA.S_oeis_a230261_c2
