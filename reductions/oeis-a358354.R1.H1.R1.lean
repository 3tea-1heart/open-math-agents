import OMAReductions.R_oeis_a358354_R1

/-!
Split H1 at r 0 = 300.
-/

namespace OMA.R_oeis_a358354_R1_H1_R1

open OMA.S_oeis_a358354
open UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ r : ℕ → ℕ, r 0 ≤ 300 → r 0 = 1 → r 1 = 2 → r 2 = 3 →
    (∀ k : ℕ, r (k + 3) = rad (r k + r (k + 2))) →
    ∀ i j : ℕ, i < 60 → 60 ≤ j → r i ≠ r j

def H2 : Prop :=
  ∀ r : ℕ → ℕ, 300 < r 0 → r 0 = 1 → r 1 = 2 → r 2 = 3 →
    (∀ k : ℕ, r (k + 3) = rad (r k + r (k + 2))) →
    ∀ i j : ℕ, i < 60 → 60 ≤ j → r i ≠ r j

theorem main : H1 → H2 → OMA.R_oeis_a358354_R1.H1 := by
  intro h1 h2 r
  by_cases h : r 0 ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a358354_R1_H1_R1
