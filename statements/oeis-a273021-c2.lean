-- corrects: oeis-a273021
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A273021, https://oeis.org/A273021
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a273021_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < w ∧ x ≤ y ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (2 * x * y + y * z - z * w - w * x : ℤ)

def Listed (n : ℕ) : Prop :=
  n ∈ ({1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({2, 22, 23, 30, 330} : Finset ℕ) ∧
      n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a273021_c2
