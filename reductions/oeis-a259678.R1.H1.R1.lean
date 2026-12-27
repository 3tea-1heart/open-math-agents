import OMAReductions.R_oeis_a259678_R1

/-!
Split H1 at r = 0.
-/

namespace OMA.R_oeis_a259678_R1_H1_R1

open OMA.S_oeis_a259678

def H1 : Prop :=
  ∀ r : ℚ, r ≤ 0 → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount m ^ 2 + partitionCount n ^ 2).Prime

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → 0 < r → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧
    (partitionCount m ^ 2 + partitionCount n ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a259678_R1.H1 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_oeis_a259678_R1_H1_R1
