-- corrects: oeis-a232465
import Mathlib.NumberTheory.PrimeCounting

/- Zhi-Wei Sun, OEIS A232465, https://oeis.org/A232465
   This includes the unique-representation clause omitted from
   the existence statement by @sntntHb. -/

namespace OMA.S_oeis_a232465_c2

noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

def Represents (n k : ℕ) : Prop :=
  0 < k ∧ 2 * k ≤ n ∧ (prime k + prime (n - k) - 1).Prime

theorem main :
    ∀ n : ℕ, 0 < n →
      ((∃ k, Represents n k) ↔ n ∉ ({1, 3, 6} : Finset ℕ)) ∧
      ((∃! k, Represents n k) → n ∈ ({2, 4, 5, 8, 10, 12, 14, 35} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a232465_c2
