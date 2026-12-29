-- corrects: oeis-a290935
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Prime.Basic

/- Zhi-Wei Sun, OEIS A290935, https://oeis.org/A290935
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a290935_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def Listed (n : ℕ) : Prop :=
  n ∈ ({1, 4, 5, 11, 13, 19, 61} : Finset ℕ)

theorem main :
    ∀ n : ℕ, (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a290935_c2
