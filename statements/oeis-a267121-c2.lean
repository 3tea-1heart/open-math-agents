-- corrects: oeis-a267121
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A267121, https://oeis.org/A267121
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a267121_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < x ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x * y * z * (x + 9 * y + 11 * z + 10 * w))

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, m ∈ ({1, 7, 15, 39, 119, 127, 159, 239, 359, 391, 527, 543, 863, 5791} : Finset ℕ) ∧
    n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a267121_c2
