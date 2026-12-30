import OMAStatements.S_wp_voronoi_diagram

-- Reduction wp-voronoi-diagram.R2 of Voronoi's conjecture on translational tilings by convex polytopes
-- Credit: @adavidzh

namespace OMA.R_wp_voronoi_diagram_R2
open OMA.S_wp_voronoi_diagram
open Set

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (F : Finset (EuclideanSpace ℝ (Fin d))), d % 2 = 0 → let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
      (interior P).Nonempty →
      (∃ T : Set (EuclideanSpace ℝ (Fin d)),
          (⋃ t ∈ T, (fun x => t + x) '' P) = univ ∧
          ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
            Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (F : Finset (EuclideanSpace ℝ (Fin d))), d % 2 ≠ 0 → let P := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))
      (interior P).Nonempty →
      (∃ T : Set (EuclideanSpace ℝ (Fin d)),
          (⋃ t ∈ T, (fun x => t + x) '' P) = univ ∧
          ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
            Disjoint (interior ((fun x => t + x) '' P)) (interior ((fun x => t' + x) '' P))) →
      ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        A '' P = {x | ∀ l ∈ Submodule.span ℤ (range b), ‖x‖ ≤ ‖x - l‖}

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_voronoi_diagram.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d F
  by_cases hc : d % 2 = 0
  · exact @h1 d F hc
  · exact @h2 d F hc

end OMA.R_wp_voronoi_diagram_R2
