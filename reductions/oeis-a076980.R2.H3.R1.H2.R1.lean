import OMAReductions.R_oeis_a076980_R2_H3_R1

/-!
Refine H2 at u = 600.
-/

namespace OMA.R_oeis_a076980_R2_H3_R1_H2_R1

open OMA.S_oeis_a076980

def H1 : Prop :=
  ∀ u v : ℕ, 300 < u → u ≤ 600 → IsLeyland u → IsLeyland v → u < v → ¬ (u = 54 ∧ v = 57) →
    ∃ z : ℕ, u < z ∧ z < v ∧ Nat.Prime z

def H2 : Prop :=
  ∀ u v : ℕ, 600 < u → IsLeyland u → IsLeyland v → u < v → ¬ (u = 54 ∧ v = 57) →
    ∃ z : ℕ, u < z ∧ z < v ∧ Nat.Prime z

theorem main : H1 → H2 → OMA.R_oeis_a076980_R2_H3_R1.H2 := by
  intro h1 h2 u v hlo
  by_cases h : u ≤ 600
  · exact h1 u v hlo h
  · exact h2 u v (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076980_R2_H3_R1_H2_R1
