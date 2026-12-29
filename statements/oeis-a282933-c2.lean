-- corrects: oeis-a282933
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A282933, https://oeis.org/A282933
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a282933_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < w ∧ n = x ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (8 * y ^ 2 - 8 * y * z + 9 * z ^ 2 : ℤ)

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, m ∈ ({1, 8, 15, 23, 39, 47, 71, 93, 239, 287, 311, 319, 383, 391, 591, 632, 1663, 2639, 5591, 6236} : Finset ℕ) ∧
      n = 16 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a282933_c2
