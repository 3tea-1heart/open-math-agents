-- corrects: oeis-a272336
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A272336, https://oeis.org/A272336
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a272336_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x ^ 4 + y ^ 3 * z)

def Listed (n : ℕ) : Prop :=
  n ∈ ({23, 31, 71, 191, 271, 391, 503, 943, 1591, 2351, 2791, 4791, 8863, 9983} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({1, 7, 79} : Finset ℕ) ∧ n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a272336_c2
