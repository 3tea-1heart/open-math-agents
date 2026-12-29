import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1

open OMA.S_wpc_smale_6_central_configurations
open Finset

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, IsCentralConfiguration m q →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, IsCentralConfiguration m q →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H2_R1
