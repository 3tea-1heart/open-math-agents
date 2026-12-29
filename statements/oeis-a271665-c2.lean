-- corrects: oeis-a271665
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A271665, https://oeis.org/A271665
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a271665_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (w, x, y, z) =>
      0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (w ^ 2 + 4 * x * y + 8 * y * z + 32 * z * x)

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, n = 4 ^ k * 3 ^ m ∨ n = 4 ^ k * 3 ^ m * 43 ∨
    ∃ q : ℕ, q ∈ ({7, 15, 79, 95, 141, 159, 183} : Finset ℕ) ∧ n = 4 ^ k * 9 ^ m * q

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a271665_c2
