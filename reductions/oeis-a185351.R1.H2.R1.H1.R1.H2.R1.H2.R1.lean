import OMAReductions.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at b = 600.
-/

namespace OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ b k : ℕ, 300 < b → b ≤ 600 → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

def H2 : Prop :=
  ∀ b k : ℕ, 600 < b → b % 4 = 1 → Odd k → Nat.Coprime 3 k → Nat.Coprime 13 k →
    7 ∣ k → Odd (sigma 1 k) →
    9 ∣ sigma 1 (13 ^ b) * sigma 1 k → ¬ 27 ∣ sigma 1 (13 ^ b) * sigma 1 k →
    13 * (sigma 1 (13 ^ b) * sigma 1 k) ≠ 18 * (13 ^ b * k)

theorem main : H1 → H2 → OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 b k hlo
  by_cases h : b ≤ 600
  · exact h1 b k hlo h
  · exact h2 b k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a185351_R1_H2_R1_H1_R1_H2_R1_H2_R1
