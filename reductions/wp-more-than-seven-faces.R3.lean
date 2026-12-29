import OMAStatements.S_wp_more_than_seven_faces

-- Reduction wp-more-than-seven-faces.R3 of Polyhedra with more than seven mutually adjacent faces
-- Credit: @adavidzh

namespace OMA.R_wp_more_than_seven_faces_R3
open OMA.S_wp_more_than_seven_faces

/-- First half. -/
def H1 : Prop :=
  ∃ (f : ℕ), f % 2 = 0 ∧ 7 < f ∧ ∃ D : Fin f → Set E3, IsMutuallyAdjacentPolyhedron D

/-- Second half. -/
def H2 : Prop :=
  ∃ (f : ℕ), f % 2 ≠ 0 ∧ 7 < f ∧ ∃ D : Fin f → Set E3, IsMutuallyAdjacentPolyhedron D

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_more_than_seven_faces.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨f, _hc, hrest⟩
  exact ⟨f, hrest⟩

end OMA.R_wp_more_than_seven_faces_R3
