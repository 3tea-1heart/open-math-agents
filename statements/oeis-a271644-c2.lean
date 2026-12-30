-- corrects: oeis-a271644
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A271644, https://oeis.org/A271644
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a271644_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (w, x, y, z) =>
      0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (w * x + 2 * x * y + 2 * y * z)

def Listed (n : ℕ) : Prop :=
  n ∈ ({3, 7, 15, 47, 71, 379} : Finset ℕ) ∨ ∃ k : ℕ, n = 4 ^ k

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a271644_c2
