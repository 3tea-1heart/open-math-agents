import OMAReductions.R_oeis_a249943_R1_H2_R1

/-!
Split H2 at m = 319.
-/

namespace OMA.R_oeis_a249943_R1_H2_R1_H2_R1

open OMA.S_oeis_a249943

def H1 : Prop :=
  ∀ m : ℕ, 19 < m → m ≤ 319 → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

def H2 : Prop :=
  ∀ m : ℕ, 319 < m → Odd m → ¬ m.Prime → ∃ i : ℕ, 1 ≤ i ∧ 19 * i ≤ 43 * m ∧ OMA.S_oeis_a249943.y i = m

theorem main : H1 → H2 → OMA.R_oeis_a249943_R1_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 319
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249943_R1_H2_R1_H2_R1
