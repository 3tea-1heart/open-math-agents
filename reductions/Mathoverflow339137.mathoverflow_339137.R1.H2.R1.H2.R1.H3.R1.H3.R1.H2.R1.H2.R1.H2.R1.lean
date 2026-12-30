import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

/-!
Split H2 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Polynomial Finset
open Mathoverflow339137

def H1 : Prop :=
  ∀ (P Q : ℝ[X]), P.natDegree ≤ 3 → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ P.natDegree) →
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
    0 < P.coeff k → P.coeff k < 1 → Q.coeff k = 1 - P.coeff k →
    (∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0) →
    (∀ i < m, (P.coeff (P.natDegree - i) = 0 ∨ P.coeff (P.natDegree - i) = 1) ∧
      (Q.coeff (Q.natDegree - i) = 0 ∨ Q.coeff (Q.natDegree - i) = 1)) →
    0 < P.coeff (P.natDegree - m) → P.coeff (P.natDegree - m) < 1 →
    Q.coeff (Q.natDegree - m) = 1 - P.coeff (P.natDegree - m) →
    (∀ i, 0 < i → i < m → P.coeff (P.natDegree - i) * Q.coeff (Q.natDegree - (m - i)) = 0) →
    k + m < P.natDegree → (k = 1 ∨ m = 1) → False

def H2 : Prop :=
  ∀ (P Q : ℝ[X]), 3 < P.natDegree → P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ P.natDegree) →
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
    0 < P.coeff k → P.coeff k < 1 → Q.coeff k = 1 - P.coeff k →
    (∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0) →
    (∀ i < m, (P.coeff (P.natDegree - i) = 0 ∨ P.coeff (P.natDegree - i) = 1) ∧
      (Q.coeff (Q.natDegree - i) = 0 ∨ Q.coeff (Q.natDegree - i) = 1)) →
    0 < P.coeff (P.natDegree - m) → P.coeff (P.natDegree - m) < 1 →
    Q.coeff (Q.natDegree - m) = 1 - P.coeff (P.natDegree - m) →
    (∀ i, 0 < i → i < m → P.coeff (P.natDegree - i) * Q.coeff (Q.natDegree - (m - i)) = 0) →
    k + m < P.natDegree → (k = 1 ∨ m = 1) → False

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 P Q
  by_cases h : P.natDegree ≤ 3
  · exact h1 P Q h
  · exact h2 P Q (Nat.lt_of_not_ge h)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
