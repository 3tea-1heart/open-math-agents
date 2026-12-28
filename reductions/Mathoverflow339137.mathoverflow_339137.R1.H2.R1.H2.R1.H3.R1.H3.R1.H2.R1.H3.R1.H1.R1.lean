import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
Split H1 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

open Polynomial
open Polynomial Mathoverflow339137

def H1 : Prop :=
  ∀ (P Q : ℝ[X]), P.natDegree ≤ 3 → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    P.coeff 2 = 0 → P.coeff 3 = 0 →
    (∃ i, 2 ≤ i ∧ i ≤ 9 ∧ P.coeff i ≠ 0) →
    False

def H2 : Prop :=
  ∀ (P Q : ℝ[X]), 3 < P.natDegree → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    P.coeff 2 = 0 → P.coeff 3 = 0 →
    (∃ i, 2 ≤ i ∧ i ≤ 9 ∧ P.coeff i ≠ 0) →
    False

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 P Q
  by_cases h : P.natDegree ≤ 3
  · exact h1 P Q h
  · exact h2 P Q (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
