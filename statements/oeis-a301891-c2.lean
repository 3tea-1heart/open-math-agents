-- corrects: oeis-a301891
import Mathlib.Data.Finset.Basic

/- Zhi-Wei Sun, OEIS A301891, https://oeis.org/A301891
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a301891_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      2 * n ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        ∃ j : ℕ, x + 3 * y + 5 * z + 15 * w = 4 ^ j

theorem main :
    ∀ n : ℕ, 0 < n → (∃ t, Represents n t) ∧
      ((∃! t, Represents n t) →
        ∃ k m : ℕ, m ∈ ({2, 3, 6, 10, 38} : Finset ℕ) ∧ n = 4 ^ k * m) := by
  sorry

end OMA.S_oeis_a301891_c2
