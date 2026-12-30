-- corrects: oeis-a271714
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A271714, https://oeis.org/A271714
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a271714_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (w, x, y, z) =>
      0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare ((10 * w + 5 * x) ^ 2 + (12 * y + 36 * z) ^ 2)

def Listed (n : ℕ) : Prop :=
  n ∈ ({7, 9, 19, 49, 133, 589} : Finset ℕ) ∨
    (∃ k : ℕ, n = 2 ^ k ∨ n = 2 ^ k * 3) ∨
    ∃ k q : ℕ, q ∈ ({14, 67, 71, 199} : Finset ℕ) ∧ n = 4 ^ k * q

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a271714_c2
