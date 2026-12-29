-- corrects: oeis-a279056
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.Int.Defs

/- Zhi-Wei Sun, OEIS A279056, https://oeis.org/A279056
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a279056_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (w, x, y, z) =>
      0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

def Listed (n : ℕ) : Prop :=
  ∃ k m : ℕ, m ∈ ({1, 79, 143, 184, 575} : Finset ℕ) ∧
      n = 16 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a279056_c2
