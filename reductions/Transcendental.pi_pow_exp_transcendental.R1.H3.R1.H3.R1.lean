import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1

/-!
Split H3 by ‖z 0‖ ≤ 1 vs 1 < ‖z 0‖.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1_H3_R1

open IntermediateField

def H1 : Prop :=
  ∀ (z : Fin 4 → ℂ), ‖z 0‖ ≤ 1 → LinearIndependent ℚ z →
    (∀ i : Fin 4, z i ≠ 0) → Function.Injective z →
    (∃ i : Fin 4, ¬ IsAlgebraic ℚ (z i)) →
    ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def H2 : Prop :=
  ∀ (z : Fin 4 → ℂ), 1 < ‖z 0‖ → LinearIndependent ℚ z →
    (∀ i : Fin 4, z i ≠ 0) → Function.Injective z →
    (∃ i : Fin 4, ¬ IsAlgebraic ℚ (z i)) →
    ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1.H3 := by
  intro h1 h2 z
  by_cases h : ‖z 0‖ ≤ 1
  · exact h1 z h
  · exact h2 z (lt_of_not_ge h)

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1_H3_R1
