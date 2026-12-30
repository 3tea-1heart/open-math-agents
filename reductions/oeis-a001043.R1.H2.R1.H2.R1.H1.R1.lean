import OMAReductions.R_oeis_a001043_R1_H2_R1_H2_R1

/-!
Bisect H1 band (3, 303] at m = 153.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 3 < m → m ≤ 153 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ m : ℕ, 153 < m → m ≤ 303 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 153
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a001043_R1_H2_R1_H2_R1_H1_R1
