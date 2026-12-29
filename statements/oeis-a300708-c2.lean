-- corrects: oeis-a300708
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A300708, https://oeis.org/A300708
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a300708_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (IsSquare x ∨ IsSquare y) ∧
        IsSquare (x - y : ℤ)

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, m ∈ ({0, 8, 12, 23, 24, 44, 47, 56, 71, 79, 92, 95, 140, 168, 184, 248, 344, 428, 568, 632, 1144, 1544} : Finset ℕ) ∧
      n = 16 ^ k * m

theorem main :
    ∀ n : ℕ, (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a300708_c2
