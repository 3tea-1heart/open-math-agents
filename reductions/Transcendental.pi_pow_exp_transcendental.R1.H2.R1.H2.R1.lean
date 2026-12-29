import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1

/-!
Split H2 by ‖z 0‖ ≤ 1 vs 1 < ‖z 0‖.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1_H2_R1

open IntermediateField

def H1 : Prop :=
  ∀ (z : Fin 3 → ℂ), ‖z 0‖ ≤ 1 → (∀ c : Fin 3 → ℤ, (∑ i : Fin 3, (c i : ℂ) * z i) = 0 → ∀ i : Fin 3, c i = 0) →
    ∃ f : Fin 3 → Fin 6, ∀ P : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P = 0 → P = 0

def H2 : Prop :=
  ∀ (z : Fin 3 → ℂ), 1 < ‖z 0‖ → (∀ c : Fin 3 → ℤ, (∑ i : Fin 3, (c i : ℂ) * z i) = 0 → ∀ i : Fin 3, c i = 0) →
    ∃ f : Fin 3 → Fin 6, ∀ P : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P = 0 → P = 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1.H2 := by
  intro h1 h2 z
  by_cases h : ‖z 0‖ ≤ 1
  · exact h1 z h
  · exact h2 z (lt_of_not_ge h)

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1_H2_R1
