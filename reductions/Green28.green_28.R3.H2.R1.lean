import OMAReductions.R_Green28_green_28_R3

/-!
Split H2 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_Green28_green_28_R3_H2_R1

open scoped Polynomial
open Polynomial
open Finset Polynomial
open scoped BigOperators Polynomial ENNReal
open Finset Polynomial
open scoped Polynomial BigOperators ENNReal
open GreenFactorBounds
open scoped Polynomial
open Polynomial
open Polynomial Finset
open Polynomial Finset
open scoped Polynomial
open Polynomial
open scoped Polynomial
open GreenFactorBounds

def H1 : Prop :=
  ∀ (P Q : ℝ[X]), P.natDegree ≤ 3 → P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 8 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    P.support.card + 1 ≤ P.natDegree →
    (∃ i, 0 < P.coeff i ∧ P.coeff (P.natDegree - i) = 0) →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

def H2 : Prop :=
  ∀ (P Q : ℝ[X]), 3 < P.natDegree → P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 8 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    P.support.card + 1 ≤ P.natDegree →
    (∃ i, 0 < P.coeff i ∧ P.coeff (P.natDegree - i) = 0) →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

theorem main : H1 → H2 → OMA.R_Green28_green_28_R3.H2 := by
  intro h1 h2 P Q
  by_cases h : P.natDegree ≤ 3
  · exact h1 P Q h
  · exact h2 P Q (Nat.lt_of_not_ge h)

end OMA.R_Green28_green_28_R3_H2_R1
