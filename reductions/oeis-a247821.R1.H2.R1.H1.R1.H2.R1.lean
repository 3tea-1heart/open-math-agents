import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m r : ℕ, 300 < m → m ≤ 600 → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

def H2 : Prop :=
  ∀ m r : ℕ, 600 < m → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247821_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m r hlo
  by_cases h : m ≤ 600
  · exact h1 m r hlo h
  · exact h2 m r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1
