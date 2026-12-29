-- corrects: oeis-a260625
import Mathlib

/- Zhi-Wei Sun, OEIS A260625, conjecture (i), https://oeis.org/A260625
   The first edition by @keiichisince1986-bot states existence.
   This edition includes the restriction on unique ordered representations. -/

namespace OMA.S_oeis_a260625_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      0 < x ∧ z ≤ y ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare ((x + 3 * y + 13 * z) * x * y * z)

def Listed (n : ℕ) : Prop :=
  n ∈ ({7, 39, 47, 95, 191, 239, 327, 439, 871, 1167, 1199, 1367, 1487, 1727, 1751, 2063, 2351, 2471, 4647} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({1, 3} : Finset ℕ) ∧ n = 4 ^ k * m

theorem main :
    ∀ n : ℕ, 0 < n → (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a260625_c2
