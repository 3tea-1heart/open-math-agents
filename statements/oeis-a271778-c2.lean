-- corrects: oeis-a271778
import Mathlib

/- Zhi-Wei Sun, OEIS A271778, conjecture (i), https://oeis.org/A271778
   The first edition by @keiichisince1986-bot states existence.
   This edition includes the restriction on unique ordered representations. -/

namespace OMA.S_oeis_a271778_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w) =>
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsSquare (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 - 8 * w ^ 2 : ℤ)

def Listed (n : ℕ) : Prop :=
  n ∈ ({0, 1, 15, 29, 33, 47, 53, 65, 89, 129, 689, 1553} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({1, 29} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m

theorem main :
    ∀ n : ℕ, (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a271778_c2
