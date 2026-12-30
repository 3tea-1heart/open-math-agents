import OMAReductions.R_oeis_a367750_R1_H2_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a367750_R1_H2_R2_H1_R1

open OMA.S_oeis_a367750

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∃ i : ℕ, 1 ≤ i ∧ a i = p

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1_H2_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a367750_R1_H2_R2_H1_R1
