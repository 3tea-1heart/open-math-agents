-- corrects: oeis-a291455
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A291455, https://oeis.org/A291455
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a291455_c2

def HigherPrimes (x y z w : ℕ) : Prop :=
  (x ^ 3 + 3 * y ^ 3 + 5 * z ^ 3 + 7 * w ^ 3).Prime ∧
  (x ^ 7 + 3 * y ^ 7 + 5 * z ^ 7 + 7 * w ^ 7).Prime

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (x + 3 * y + 5 * z + 7 * w).Prime ∧ HigherPrimes x y z w

theorem main :
    (∀ n : ℕ, (∃ t, Represents n t) ∧
      ((∃! t, Represents n t) →
        n ∈ ({3, 4, 7, 17, 23, 34, 39, 51, 66, 69, 99, 109, 115, 171, 191} : Finset ℕ))) ∧
    (∀ n : ℕ, 1 < n → Nat.gcd n 42 = 1 →
      ∃ x y z w : ℕ, n = x + 3 * y + 5 * z + 7 * w ∧ HigherPrimes x y z w) := by
  sorry

end OMA.S_oeis_a291455_c2
