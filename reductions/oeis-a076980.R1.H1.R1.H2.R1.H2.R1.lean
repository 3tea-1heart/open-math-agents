import OMAReductions.R_oeis_a076980_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1

open OMA.R_oeis_a076980_R1

def H1 : Prop :=
  ∀ k y : ℕ, 300 < k → k ≤ 600 → 100 ≤ k → 7 ≤ y → Nat.Coprime y k →
    117 * k ≤ 100 * y → 10 * y ≤ 12 * k →
    10 ^ k ≤ 7 ^ y + y ^ 7 → 10 ^ k + k ^ 10 ≤ 7 ^ y + y ^ 7

def H2 : Prop :=
  ∀ k y : ℕ, 600 < k → 100 ≤ k → 7 ≤ y → Nat.Coprime y k →
    117 * k ≤ 100 * y → 10 * y ≤ 12 * k →
    10 ^ k ≤ 7 ^ y + y ^ 7 → 10 ^ k + k ^ 10 ≤ 7 ^ y + y ^ 7

theorem main : H1 → H2 → OMA.R_oeis_a076980_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k y hlo
  by_cases h : k ≤ 600
  · exact h1 k y hlo h
  · exact h2 k y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1
