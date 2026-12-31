-- corrects: oeis-a338019
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even

/- Zhi-Wei Sun, OEIS A338019, https://oeis.org/A338019
   The first edition by @keiichisince1986-bot states only the first claim. -/

namespace OMA.S_oeis_a338019_c2

def Representable (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z)

theorem main :
    (∀ n : ℕ, ¬ 8 ∣ n → Representable n) ∧
    (∀ n : ℕ, 0 < n → (¬ Representable n ↔
      ∃ k m : ℕ, m ∈ ({1, 3, 5, 61} : Finset ℕ) ∧ n = 2 ^ (4 * k + 3) * m)) := by
  sorry

end OMA.S_oeis_a338019_c2
