import OMAStatements.S_arxiv_2611_17706

-- Reduction arxiv-2611.17706.R1 of Refined random matrix conjectures for zeros of $p$-adic $L$-functions
-- Credit: @adavidzh

namespace OMA.R_arxiv_2611_17706_R1
open OMA.S_arxiv_2611_17706
open Filter MeasureTheory
open scoped BigOperators Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), p % 2 = 0 → letI := hp
      2 < p →
      ∃ M : MatrixLimit p, ∀ i : ℕ, i < p - 1 →
        ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
          (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
          (∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)) ∧
          (∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
            Tendsto (fun D => average (F D) (fun θ => Φ (P θ))) atTop
              (𝓝 (∫ Q, Φ Q ∂M.law))) ∧
          HasNegligibleTail {θ | InFamily p i θ} F P

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : Fact p.Prime), p % 2 ≠ 0 → letI := hp
      2 < p →
      ∃ M : MatrixLimit p, ∀ i : ℕ, i < p - 1 →
        ∃ (F : ℕ → Finset QuadraticDatum) (P : QuadraticDatum → Distinguished p),
          (∀ D θ, θ ∈ F D ↔ InFamily p i θ ∧ θ.1 ≤ D) ∧
          (∀ θ, InFamily p i θ → IsCharacterPolynomial i θ (P θ)) ∧
          (∀ Φ : BoundedContinuousFunction (Distinguished p) ℝ,
            Tendsto (fun D => average (F D) (fun θ => Φ (P θ))) atTop
              (𝓝 (∫ Q, Φ Q ∂M.law))) ∧
          HasNegligibleTail {θ | InFamily p i θ} F P

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2611_17706.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p hp
  by_cases hc : p % 2 = 0
  · exact @h1 p hp hc
  · exact @h2 p hp hc

end OMA.R_arxiv_2611_17706_R1
