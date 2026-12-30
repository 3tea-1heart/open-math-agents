import OMAStatements.S_wp_in_parallelohedron

-- Reduction wp-in-parallelohedron.R2 of Voronoi's conjecture on parallelohedra
-- Credit: @adavidzh

namespace OMA.R_wp_in_parallelohedron_R2
open OMA.S_wp_in_parallelohedron

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), d % 2 = 0 → IsParallelohedron P →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), d % 2 ≠ 0 → IsParallelohedron P →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = voronoiCell b

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_in_parallelohedron.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d P
  by_cases hc : d % 2 = 0
  · exact @h1 d P hc
  · exact @h2 d P hc

end OMA.R_wp_in_parallelohedron_R2
