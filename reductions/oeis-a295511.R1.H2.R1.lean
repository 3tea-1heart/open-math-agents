import OMAReductions.R_oeis_a295511_R1

/-!
Split H2 at r = 0.
-/

namespace OMA.R_oeis_a295511_R1_H2_R1

open OMA.S_oeis_a295511

def H1 : Prop :=
  ∀ r : ℚ, r ≤ 0 → 0 < r → r ∉ ({1 / 2, 1, 2} : Finset ℚ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) - 1) / ((q : ℚ) - 1)

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → 0 < r → r ∉ ({1 / 2, 1, 2} : Finset ℚ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = ((p : ℚ) - 1) / ((q : ℚ) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a295511_R1.H2 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_oeis_a295511_R1_H2_R1
