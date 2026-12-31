import OMAStatements.S_mo_89055

-- Reduction mo-89055.R2 of Asymptotics for the number of triangulations of a manifold M
-- Credit: @adavidzh

namespace OMA.R_mo_89055_R2
open OMA.S_mo_89055

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d v₀ : ℕ) (K₀ : Faces v₀), d % 2 = 0 → IsSimplicialComplex K₀ →
      IsLocallyEuclidean d (Realization K₀) →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d v₀ : ℕ) (K₀ : Faces v₀), d % 2 ≠ 0 → IsSimplicialComplex K₀ →
      IsLocallyEuclidean d (Realization K₀) →
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (count K₀ d N : ℝ) ≤ C ^ N

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_89055.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d v₀ K₀
  by_cases hc : d % 2 = 0
  · exact @h1 d v₀ K₀ hc
  · exact @h2 d v₀ K₀ hc

end OMA.R_mo_89055_R2
