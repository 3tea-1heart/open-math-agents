import OMAReductions.R_oeis_a099617_R1_H2_R1

/-!
Split H2 at E 0 = 300.
-/

namespace OMA.R_oeis_a099617_R1_H2_R1_H2_R1

open scoped BigOperators
open Polynomial
open Finset
open scoped BigOperators
open Polynomial Finset
open Finset Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ E : ℕ → ℕ, E 0 ≤ 300 → E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → 5 ≤ p → p ∣ 2 * k + 1 →
      p ∣ E ((2 * k + 1) / p) →
      (E (2 * k + 1)).factorization p ≤ ((2 * k).factorial).factorization p

def H2 : Prop :=
  ∀ E : ℕ → ℕ, 300 < E 0 → E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → 5 ≤ p → p ∣ 2 * k + 1 →
      p ∣ E ((2 * k + 1) / p) →
      (E (2 * k + 1)).factorization p ≤ ((2 * k).factorial).factorization p

theorem main : H1 → H2 → OMA.R_oeis_a099617_R1_H2_R1.H2 := by
  intro h1 h2 E
  by_cases h : E 0 ≤ 300
  · exact h1 E h
  · exact h2 E (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099617_R1_H2_R1_H2_R1
