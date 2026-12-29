import OMAReductions.R_oeis_a269304_R1_H1_R1

/-!
Split H2 at y = 300.
-/

namespace OMA.R_oeis_a269304_R1_H1_R1_H2_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ y : ℕ, y ≤ 300 → y % 12 = 5 → (∃ n : ℕ, n % 6 = 5 ∧ step n = y) →
    ∃ i : ℕ, (step^[i]) y % 6 ≠ 5

def H2 : Prop :=
  ∀ y : ℕ, 300 < y → y % 12 = 5 → (∃ n : ℕ, n % 6 = 5 ∧ step n = y) →
    ∃ i : ℕ, (step^[i]) y % 6 ≠ 5

theorem main : H1 → H2 → OMA.R_oeis_a269304_R1_H1_R1.H2 := by
  intro h1 h2 y
  by_cases hle : y ≤ 300
  · exact h1 y hle
  · exact h2 y (by omega)

end OMA.R_oeis_a269304_R1_H1_R1_H2_R1
