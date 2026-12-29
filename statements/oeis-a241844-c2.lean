-- corrects: oeis-a241844
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A241844, https://oeis.org/A241844
   The first edition by @JeremyDevs states only the first claim. -/

namespace OMA.S_oeis_a241844_c2

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas k + lucas (k + 1)

theorem main :
    (∀ n : ℕ, 1 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (lucas k + m).Prime) ∧
    (∀ n : ℕ, 5 < n → ∃ k m : ℕ, 1 < k ∧ 0 < m ∧ k + m = n ∧ (lucas k + m).Prime) := by
  sorry

end OMA.S_oeis_a241844_c2
