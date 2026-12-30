import OMAReductions.R_oeis_a356378_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a356378_R1_H1_R1

open OMA.S_oeis_a356378

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (x : ℕ → ℕ), (x 0 = 2 * n ∨ x 0 + 2 = 2 * n) →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) →
    ∃ j, x j = n + j

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (x : ℕ → ℕ), (x 0 = 2 * n ∨ x 0 + 2 = 2 * n) →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) →
    ∃ j, x j = n + j

theorem main : H1 → H2 → OMA.R_oeis_a356378_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a356378_R1_H1_R1
