import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R2

/-!
Split H2 at P.natDegree = 10.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R2_H2_R1

open Real

def H1 : Prop :=
  ∀ P : Polynomial ℤ, P.natDegree ≤ 10 → 2 ≤ P.natDegree → 0 < P.leadingCoeff → P.coeff 0 ≠ 0 →
    Polynomial.aeval (π ^ (exp 1)) P ≠ 0

def H2 : Prop :=
  ∀ P : Polynomial ℤ, 10 < P.natDegree → 2 ≤ P.natDegree → 0 < P.leadingCoeff → P.coeff 0 ≠ 0 →
    Polynomial.aeval (π ^ (exp 1)) P ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R2.H2 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 10
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_Transcendental_pi_pow_exp_transcendental_R2_H2_R1
