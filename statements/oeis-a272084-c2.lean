-- corrects: oeis-a272084
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A272084, https://oeis.org/A272084
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a272084_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      z < w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (4 * x ^ 2 + 5 * y ^ 2 + 20 * z * w)

def Listed (n : ℕ) : Prop :=
  (∃ k q : ℕ, q ∈ ({1, 3, 7} : Finset ℕ) ∧ n = 2 ^ k * q) ∨
    ∃ k m : ℕ, m ∈ ({21, 30, 38, 62, 70, 77, 142, 217, 237, 302, 382, 406, 453, 670} : Finset ℕ) ∧
      n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a272084_c2
