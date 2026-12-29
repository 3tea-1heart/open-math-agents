-- corrects: oeis-a232443
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A232443, https://oeis.org/A232443
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a232443_c2

theorem main :
    (∀ n : ℕ, 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ n = p + (q - Nat.primeCounting q)) ∧
    (∀ n : ℕ, 6 ≤ n → ∃ p q : ℕ, p.Prime ∧ (p + 6).Prime ∧ q.Prime ∧
      n + Nat.primeCounting q = p + q) := by
  sorry

end OMA.S_oeis_a232443_c2
