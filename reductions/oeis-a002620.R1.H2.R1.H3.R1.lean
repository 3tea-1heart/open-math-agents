import OMAReductions.R_oeis_a002620_R1_H2_R1

/-!
Split H3 at m = 1000300.
-/

namespace OMA.R_oeis_a002620_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 1000000 < m → m ≤ 1000300 → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 1000300 < m → m % 2 = 0 →
    ∃ p : ℕ, p.Prime ∧ m * m + m < p ∧ p < (m + 1) * (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a002620_R1_H2_R1.H3 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 1000300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002620_R1_H2_R1_H3_R1
