import OMAStatements.S_wpc_smale_6_central_configurations

-- Reduction wpc-smale-6-central-configurations.R4 of Smale's 6th problem: finiteness of central configurations
-- Credit: @adavidzh

namespace OMA.R_wpc_smale_6_central_configurations_R4
open OMA.S_wpc_smale_6_central_configurations
open Finset

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), n % 2 = 0 → (∀ i, 0 < m i) →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), n % 2 ≠ 0 → (∀ i, 0 < m i) →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_smale_6_central_configurations.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n m
  by_cases hc : n % 2 = 0
  · exact @h1 n m hc
  · exact @h2 n m hc

end OMA.R_wpc_smale_6_central_configurations_R4
