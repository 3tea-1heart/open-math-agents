-- corrects: oeis-a270073
import Mathlib

/- Zhi-Wei Sun, OEIS A270073, conjecture (i), https://oeis.org/A270073
   The first edition by @keiichisince1986-bot states existence.
   This edition includes the restriction on unique ordered representations. -/

namespace OMA.S_oeis_a270073_c2

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℤ → Prop
  | (x, y, z, w) =>
      x ≤ y ∧ |w| ≤ (z : ℤ) ∧
        (n : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + w ^ 2 ∧
        IsSquare ((x : ℤ) * y + 2 * z * w)

def Listed (n : ℕ) : Prop :=
  n ∈ ({0, 3, 11, 15, 23, 43, 67, 79, 155, 211, 331, 347, 403, 427, 659, 899, 1443, 1955} : Finset ℕ) ∨
    ∃ k m : ℕ, m ∈ ({14, 35, 62, 158, 382} : Finset ℕ) ∧ n = 2 ^ k * m

theorem main :
    ∀ n : ℕ, (∃ v, Represents n v) ∧
      ((∃! v, Represents n v) → Listed n) := by
  sorry

end OMA.S_oeis_a270073_c2
