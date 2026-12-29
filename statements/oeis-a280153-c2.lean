-- corrects: oeis-a280153
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A280153, https://oeis.org/A280153
   The existence clause follows the first edition by @keiichisince1986-bot.
   The second clause restricts which indices can have exactly one representation. -/

namespace OMA.S_oeis_a280153_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, k) =>
      0 < x ∧ n = x ^ 3 + 2 * y ^ 3 + z ^ 2 + 4 ^ k

def Listed (n : ℕ) : Prop :=
  n ∈ ({2, 3, 4, 7, 10, 17, 24, 36, 38, 52, 62, 115, 136, 185, 990} : Finset ℕ)

theorem main :
    (∀ n : ℕ, 1 < n → ∃ v, Represents n v) ∧
      ∀ n : ℕ, 0 < n → (∃! v, Represents n v) → Listed n := by
  sorry

end OMA.S_oeis_a280153_c2
