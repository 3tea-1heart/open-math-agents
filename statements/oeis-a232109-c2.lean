-- corrects: oeis-a232109
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/- Zhi-Wei Sun, OEIS A232109, https://oeis.org/A232109
   The first edition by @sntntHb states only the first claim. -/

namespace OMA.S_oeis_a232109_c2

theorem main :
    (∀ n : ℕ, 0 < n → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p < n + 5 ∧
      (n + (p - 1) * (p - 3) / 8).Prime) ∧
    (∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧
      (p : ℝ) < 2 * Real.sqrt (n : ℝ) * Real.log (7 * (n : ℝ)) ∧
      (n + (p - 1) * (p - 3) / 8).Prime) := by
  sorry

end OMA.S_oeis_a232109_c2
