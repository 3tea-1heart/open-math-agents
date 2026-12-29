import OMAReductions.R_oeis_a258811_R1

/-!
Split H2 at r = 0.
-/

namespace OMA.R_oeis_a258811_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℚ, r ≤ 0 → 0 < r → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
    r = ((p + 1 : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ)

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → 0 < r → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
    r = ((p + 1 : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a258811_R1.H2 := by
  intro h1 h2 r
  rcases le_or_gt r 0 with hle | hgt
  · exact h1 r hle
  · exact h2 r hgt

end OMA.R_oeis_a258811_R1_H2_R1
