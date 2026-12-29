import OMAReductions.R_oeis_a360633_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a360633_R1_H2_R1_H2_R1

open Finset
open OMA.S_oeis_a360633 OMA.R_oeis_a360633_R1

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (U V : Finset ℕ), 2 ≤ m →
    U ⊆ Ico 1 (2 * m) → V ⊆ Ico 1 (2 * m) →
    (∀ n ∈ Ico 1 (2 * m), ∃ u ∈ U, ∃ v ∈ V, u * v = n) →
    (∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u * v = a * b → u = a ∧ v = b) →
    (∀ p : ℕ, p.Prime → p < 2 * m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) →
    (U.filter (· < m)).card ≤ V.card

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → ∀ (U V : Finset ℕ), 2 ≤ m →
    U ⊆ Ico 1 (2 * m) → V ⊆ Ico 1 (2 * m) →
    (∀ n ∈ Ico 1 (2 * m), ∃ u ∈ U, ∃ v ∈ V, u * v = n) →
    (∀ u ∈ U, ∀ v ∈ V, ∀ a ∈ U, ∀ b ∈ V, u * v = a * b → u = a ∧ v = b) →
    (∀ p : ℕ, p.Prime → p < 2 * m →
      (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)) →
    (U.filter (· < m)).card ≤ V.card

theorem main : H1 → H2 → OMA.R_oeis_a360633_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a360633_R1_H2_R1_H2_R1
