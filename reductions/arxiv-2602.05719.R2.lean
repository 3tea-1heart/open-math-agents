import OMAStatements.S_arxiv_2602_05719

-- Reduction arxiv-2602.05719.R2 of Finite energy subspace for time-periodic Schrödinger operators
-- Credit: @adavidzh

namespace OMA.R_arxiv_2602_05719_R2
open OMA.S_arxiv_2602_05719
open Filter MeasureTheory
open scoped BigOperators Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 0 < d →
      ∀ (A : Finset (Submodule ℝ (Position d))),
        ⊥ ∈ A → ⊤ ∈ A →
        (∀ S ∈ A, ∀ T ∈ A, S ⊓ T ∈ A) →
        (∃ S ∈ A, S ≠ ⊥ ∧ S ≠ ⊤) →
      ∀ (μ : ℝ), 0 < μ → μ < 1 / 2 →
      ∀ (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ),
        (∀ S ∈ A, S ≠ ⊤ → isShortRange μ (V S)) →
      ∀ (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d),
        isPropagator (totalPotential A V) U →
      ∀ (ψ : State d),
        (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ ψ = 0) →
      hasFiniteEnergyAlong atTop (fun t => U t 0 ψ) ∧
      hasFiniteEnergyAlong atBot (fun t => U t 0 ψ)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 0 < d →
      ∀ (A : Finset (Submodule ℝ (Position d))),
        ⊥ ∈ A → ⊤ ∈ A →
        (∀ S ∈ A, ∀ T ∈ A, S ⊓ T ∈ A) →
        (∃ S ∈ A, S ≠ ⊥ ∧ S ≠ ⊤) →
      ∀ (μ : ℝ), 0 < μ → μ < 1 / 2 →
      ∀ (V : (S : Submodule ℝ (Position d)) → ℝ × ↥(Sᗮ) → ℝ),
        (∀ S ∈ A, S ≠ ⊤ → isShortRange μ (V S)) →
      ∀ (U : ℝ → ℝ → State d ≃ₗᵢ[ℂ] State d),
        isPropagator (totalPotential A V) U →
      ∀ (ψ : State d),
        (∀ (φ : State d) (z : ℂ), U 1 0 φ = z • φ → inner ℂ φ ψ = 0) →
      hasFiniteEnergyAlong atTop (fun t => U t 0 ψ) ∧
      hasFiniteEnergyAlong atBot (fun t => U t 0 ψ)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2602_05719.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2602_05719_R2
