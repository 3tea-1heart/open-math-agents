-- corrects: oeis-a268507
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A268507, https://oeis.org/A268507
   This includes the unique-representation clause omitted from
   the existence statement by @keiichisince1986-bot. -/

namespace OMA.S_oeis_a268507_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (w, x, y, z) =>
      0 < w ∧ x ≤ w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
        IsSquare (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2)

def Listed (n : ℕ) : Prop :=
  (∃ k : ℕ, n = 2 ^ k) ∨
    ∃ k m : ℕ, m ∈ ({3, 7, 23, 31, 39, 47, 55, 71, 79, 151, 191, 551} : Finset ℕ) ∧
      n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a268507_c2
