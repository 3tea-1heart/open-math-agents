-- corrects: oeis-a273110
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A273110, https://oeis.org/A273110
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a273110_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < y ∧ z ≤ y ∧ z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare ((x + 4 * y + 4 * z) ^ 2 + (9 * x + 3 * y + 3 * z) ^ 2)

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, m ∈ ({1, 7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671} : Finset ℕ) ∧
      n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a273110_c2
