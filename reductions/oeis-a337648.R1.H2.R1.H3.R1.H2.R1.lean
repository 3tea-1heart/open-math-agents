import OMAReductions.R_oeis_a337648_R1_H2_R1_H3_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a337648

def H1 : Prop :=
  ∀ p i : ℕ, 300 < p → p ≤ 600 → p.Prime → p ≠ 7 → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2)

def H2 : Prop :=
  ∀ p i : ℕ, 600 < p → p.Prime → p ≠ 7 → 3 ≤ i → p ∣ A336957 i →
    (∀ j, 1 ≤ j → j < i → ¬ p ∣ A336957 j) →
    ∃ r : ℕ, r.Prime ∧ r ≤ 3 ∧ r ∣ A336957 (i - 1) ∧ ¬ r ∣ A336957 (i - 2)

theorem main : H1 → H2 → OMA.R_oeis_a337648_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 p i hlo
  by_cases h : p ≤ 600
  · exact h1 p i hlo h
  · exact h2 p i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a337648_R1_H2_R1_H3_R1_H2_R1
