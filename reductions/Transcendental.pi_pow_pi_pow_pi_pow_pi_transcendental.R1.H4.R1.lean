import OMAReductions.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R1

/-!
Split H4 by ‖z 0‖ ≤ 1 vs 1 < ‖z 0‖.
-/

namespace OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R1_H4_R1

open IntermediateField

def H1 : Prop :=
  ∀ (z : Fin 5 → ℂ), ‖z 0‖ ≤ 1 → LinearIndependent ℚ z →
    ((5 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def H2 : Prop :=
  ∀ (z : Fin 5 → ℂ), 1 < ‖z 0‖ → LinearIndependent ℚ z →
    ((5 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R1.H4 := by
  intro h1 h2 z
  by_cases h : ‖z 0‖ ≤ 1
  · exact h1 z h
  · exact h2 z (lt_of_not_ge h)

end OMA.R_Transcendental_pi_pow_pi_pow_pi_pow_pi_transcendental_R1_H4_R1
