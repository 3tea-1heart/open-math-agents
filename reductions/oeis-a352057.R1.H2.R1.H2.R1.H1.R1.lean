import OMAReductions.R_oeis_a352057_R1_H2_R1_H2_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_oeis_a352057_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a352057 (NonzeroDigitsAre)
open OMA.S_oeis_a352057 (NonzeroDigitsAre) in

def H1 : Prop :=
  ∀ u d k : ℕ, u ≤ 300 → 1000000 ≤ u → u % 10 = d → d ≠ 0 → d ≠ 5 → NonzeroDigitsAre u d →
    0 < k → ¬ ∃ r s : ℕ, 5 ^ k * s = 2 ^ (k + 1) * r + 1 ∧ u = r * s

def H2 : Prop :=
  ∀ u d k : ℕ, 300 < u → 1000000 ≤ u → u % 10 = d → d ≠ 0 → d ≠ 5 → NonzeroDigitsAre u d →
    0 < k → ¬ ∃ r s : ℕ, 5 ^ k * s = 2 ^ (k + 1) * r + 1 ∧ u = r * s

theorem main : H1 → H2 → OMA.R_oeis_a352057_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u d k
  by_cases h : u ≤ 300
  · exact h1 u d k h
  · exact h2 u d k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a352057_R1_H2_R1_H2_R1_H1_R1
