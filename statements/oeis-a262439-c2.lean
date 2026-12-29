-- corrects: oeis-a262439
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- OEIS A262439, https://oeis.org/A262439
   Retains the first edition by @JeremyDevs and adds the omitted claims. -/

namespace OMA.S_oeis_a262439_c2

def a (n : ℕ) : ℕ := Nat.primeCounting (1 + n * (n + 1) / 2)

theorem main :
    ((∀ n : ℕ, 1 ≤ n → a n < a (n + 1)) ∧
    ∀ n : ℕ, 3 ≤ n → ((a (n + 1) : ℝ) ^ ((1 : ℝ) / (n + 1))) < (a n : ℝ) ^ ((1 : ℝ) / n)) ∧
    (∀ n : ℕ, 1 < n → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ m < n ∧ a n = a k + a m) := by
  sorry

end OMA.S_oeis_a262439_c2
