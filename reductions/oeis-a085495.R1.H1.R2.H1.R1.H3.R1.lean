import OMAReductions.R_oeis_a085495_R1_H1_R2_H1_R1

/-!
Split H3 by H = ⊤ vs H ≠ ⊤.
-/

namespace OMA.R_oeis_a085495_R1_H1_R2_H1_R1_H3_R1

open Matrix

def H1 : Prop :=
  ∀ (H : Subgroup (SpecialLinearGroup (Fin 6) ℚ)), H = ⊤ → Finite H →
  23040 < Nat.card H →
  (∀ K : Subgroup (GL (Fin 6) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

def H2 : Prop :=
  ∀ (H : Subgroup (SpecialLinearGroup (Fin 6) ℚ)), H ≠ ⊤ → Finite H →
  23040 < Nat.card H →
  (∀ K : Subgroup (GL (Fin 6) ℚ), Finite K →
    H.map SpecialLinearGroup.toGL ≤ K → H.map SpecialLinearGroup.toGL = K) →
  ∃ K : Subgroup (GL (Fin 6) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

theorem main : H1 → H2 → OMA.R_oeis_a085495_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 H
  by_cases h : H = ⊤
  · exact h1 H h
  · exact h2 H (h)

end OMA.R_oeis_a085495_R1_H1_R2_H1_R1_H3_R1
