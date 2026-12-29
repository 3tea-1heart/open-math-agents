import OMAReductions.R_Transcendental_sin_exp_transcendental_R1

/-!
Split H3 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_Transcendental_sin_exp_transcendental_R1_H3_R1

def H1 : Prop :=
  ∀ (P : Polynomial ℤ), P.natDegree ≤ 3 → P ≠ 0 → 2 ≤ P.natDegree →
    Polynomial.aeval (Complex.exp (Complex.I * (Real.exp 1 : ℂ))) P ≠ 0

def H2 : Prop :=
  ∀ (P : Polynomial ℤ), 3 < P.natDegree → P ≠ 0 → 2 ≤ P.natDegree →
    Polynomial.aeval (Complex.exp (Complex.I * (Real.exp 1 : ℂ))) P ≠ 0

theorem main : H1 → H2 → OMA.R_Transcendental_sin_exp_transcendental_R1.H3 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 3
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_Transcendental_sin_exp_transcendental_R1_H3_R1
