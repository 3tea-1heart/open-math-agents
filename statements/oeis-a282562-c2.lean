-- corrects: oeis-a282562
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A282562, https://oeis.org/A282562
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a282562_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (2 * x - y : ℤ) ∧
        IsSquare (9 * z ^ 2 + 666 * z * w + w ^ 2)

def Listed (n : ℕ) : Prop :=
  n ∈ ({0} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({12, 19, 23, 44, 60, 67, 139, 140, 248, 264, 347, 427, 499, 636, 1388, 1867, 1964, 4843} : Finset ℕ) ∧
      n = 16 ^ k * m

theorem main :
    ∀ n : ℕ, (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a282562_c2
