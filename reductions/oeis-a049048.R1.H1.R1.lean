import OMAReductions.R_oeis_a049048_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a049048_R1_H1_R1

def H1 : Prop :=
  ∀ p i j : ℕ, p ≤ 300 → p.Prime → 251 < p → 2 ≤ i → i + 3 ≤ j → j < p →
    (j = i + 4 → p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ i.factorial - 1 → ¬ p ^ 2 ∣ (i + 1).ascFactorial (j - i) - 1

def H2 : Prop :=
  ∀ p i j : ℕ, 300 < p → p.Prime → 251 < p → 2 ≤ i → i + 3 ≤ j → j < p →
    (j = i + 4 → p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ i.factorial - 1 → ¬ p ^ 2 ∣ (i + 1).ascFactorial (j - i) - 1

theorem main : H1 → H2 → OMA.R_oeis_a049048_R1.H1 := by
  intro h1 h2 p i j
  by_cases h : p ≤ 300
  · exact h1 p i j h
  · exact h2 p i j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a049048_R1_H1_R1
