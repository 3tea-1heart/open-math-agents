-- corrects: oeis-a232463
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A232463, https://oeis.org/A232463
   This includes the unique-representation clause omitted from
   the existence statement by @sntntHb. -/

namespace OMA.S_oeis_a232463_c2

def Represents (n : ℕ) : ℕ × ℕ → Prop
  | (p, q) =>
      p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
        n + Nat.primeCounting q = p + q

theorem main :
    (∀ n : ℕ, 3 < n → ∃ v, Represents n v) ∧
      ∀ n : ℕ, 0 < n → (∃! v, Represents n v) →
        n ∈ ({4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 28, 35} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a232463_c2
