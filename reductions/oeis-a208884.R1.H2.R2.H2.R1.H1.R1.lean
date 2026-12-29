import OMAReductions.R_oeis_a208884_R1_H2_R2_H2_R1

/-!
Bisect H1 band (303, 603] at m = 453.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ m : ℕ, 303 < m → m ≤ 453 → ¬ Nat.Prime m → m % 4 = 1 → ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

def H2 : Prop :=
  ∀ m : ℕ, 453 < m → m ≤ 603 → ¬ Nat.Prime m → m % 4 = 1 → ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 453
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a208884_R1_H2_R2_H2_R1_H1_R1
