import OMAReductions.R_oeis_a085495_R2_H1_R1

/-!
Split H1 by H = ⊤ vs H ≠ ⊤.
-/

namespace OMA.R_oeis_a085495_R2_H1_R1_H1_R1

open Matrix

def H1 : Prop :=
  ∀ (H : Subgroup (SpecialLinearGroup (Fin 4) ℚ)), H = ⊤ → Finite H → 192 < Nat.card H →
    ¬ (∃ r : GL (Fin 4) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

def H2 : Prop :=
  ∀ (H : Subgroup (SpecialLinearGroup (Fin 4) ℚ)), H ≠ ⊤ → Finite H → 192 < Nat.card H →
    ¬ (∃ r : GL (Fin 4) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * SpecialLinearGroup.toGL x.val = SpecialLinearGroup.toGL y.val * r) →
    ∃ K : Subgroup (GL (Fin 4) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

theorem main : H1 → H2 → OMA.R_oeis_a085495_R2_H1_R1.H1 := by
  intro h1 h2 H
  by_cases h : H = ⊤
  · exact h1 H h
  · exact h2 H (h)

end OMA.R_oeis_a085495_R2_H1_R1_H1_R1
