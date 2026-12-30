import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R3

/-!
Split H2 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1

open Polynomial Finset
open Mathoverflow339137

def H1 : Prop :=
  ∀ (P Q : ℝ[X]), P.natDegree ≤ 3 → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne P

def H2 : Prop :=
  ∀ (P Q : ℝ[X]), 3 < P.natDegree → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → IsZeroOne (P * Q) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ P.natDegree ∧ ∀ k, t ≤ k → k < t + l → P.coeff k = 0) →
    (∀ s l : ℕ, 0 < l → s + l ≤ P.natDegree + Q.natDegree →
      (∀ k, s ≤ k → k < s + l → (P * Q).coeff k = 0) →
      ∃ t, t + l ≤ Q.natDegree ∧ ∀ k, t ≤ k → k < t + l → Q.coeff k = 0) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    (∃ k, k ≤ P.natDegree ∧ P.coeff k ≠ 0 ∧ P.coeff (P.natDegree - k) = 0) →
    (∃ k, k ≤ Q.natDegree ∧ Q.coeff k ≠ 0 ∧ Q.coeff (Q.natDegree - k) = 0) →
    4 ≤ P.support.card → 4 ≤ Q.support.card → IsZeroOne P

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R3.H2 := by
  intro h1 h2 P Q
  by_cases h : P.natDegree ≤ 3
  · exact h1 P Q h
  · exact h2 P Q (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R3_H2_R1
