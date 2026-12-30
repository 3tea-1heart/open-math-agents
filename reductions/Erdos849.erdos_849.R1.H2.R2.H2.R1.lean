import OMAReductions.R_Erdos849_erdos_849_R1_H2_R2

/-!
Split H2 at t = 300.
-/

namespace OMA.R_Erdos849_erdos_849_R1_H2_R2_H2_R1

open Nat

def H1 : Prop :=
  ∀ (t a : ℕ), t ≤ 300 → ∀ (s : Finset ℕ), 5 ≤ t → t < s.card →
    10^36 < a → 7 ≤ a.primeFactors.card →
    (∀ p : ℕ, (p ^ a.factorization p)^7 ≤ 5041*a) →
    (∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) →
    ∃ (b : ℕ) (u : Finset ℕ), b < a ∧ t ≤ u.card ∧
      ∀ n ∈ u, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = b

def H2 : Prop :=
  ∀ (t a : ℕ), 300 < t → ∀ (s : Finset ℕ), 5 ≤ t → t < s.card →
    10^36 < a → 7 ≤ a.primeFactors.card →
    (∀ p : ℕ, (p ^ a.factorization p)^7 ≤ 5041*a) →
    (∀ n ∈ s, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = a) →
    ∃ (b : ℕ) (u : Finset ℕ), b < a ∧ t ≤ u.card ∧
      ∀ n ∈ u, ∃ k ≥ 1, 2*k ≤ n ∧ n.choose k = b

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1_H2_R2.H2 := by
  intro h1 h2 t a
  by_cases h : t ≤ 300
  · exact h1 t a h
  · exact h2 t a (Nat.lt_of_not_ge h)

end OMA.R_Erdos849_erdos_849_R1_H2_R2_H2_R1
