import OMAReductions.R_bb25_two_mode_3x_4_R1

namespace OMA.R_bb25_two_mode_3x_4_R1_H2_R1

open OMA.S_bb25_two_mode_3x_4

/-- First disjunct: `2*q = j + 2`. -/
def H1 : Prop :=
  ∀ n q b j : ℕ, run n = some (.B (3 * q) b) →
    (2 * q = j + 2) → 7 * q + b + j + 7 ≠ 24 * 3 ^ j

/-- Second disjunct: `2*q = j + 3`. -/
def H2 : Prop :=
  ∀ n q b j : ℕ, run n = some (.B (3 * q) b) →
    (2 * q = j + 3) → 7 * q + b + j + 7 ≠ 24 * 3 ^ j

theorem main : H1 → H2 → OMA.R_bb25_two_mode_3x_4_R1.H2 := by
  intro h1 h2 n q b j hr hq
  rcases hq with hq | hq
  · exact h1 n q b j hr hq
  · exact h2 n q b j hr hq

end OMA.R_bb25_two_mode_3x_4_R1_H2_R1
