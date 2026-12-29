import OMAStatements.S_wp_connellys_blooming_conjecture

-- Reduction wp-connellys-blooming-conjecture.R2 of Connelly’s blooming conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_connellys_blooming_conjecture_R2
open OMA.S_wp_connellys_blooming_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (vertices : Finset Space), vertices.Nonempty → let P := convexHull ℝ (vertices : Set Space)
      (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
        IsNet P D folded flat → HasBlooming P D folded flat

/-- Second half. -/
def H2 : Prop :=
  ∀ (vertices : Finset Space), ¬ vertices.Nonempty → let P := convexHull ℝ (vertices : Set Space)
      (interior P).Nonempty → ∀ (D : Set Paper) (folded flat : Paper → Space),
        IsNet P D folded flat → HasBlooming P D folded flat

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_connellys_blooming_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro vertices
  by_cases hc : vertices.Nonempty
  · exact @h1 vertices hc
  · exact @h2 vertices hc

end OMA.R_wp_connellys_blooming_conjecture_R2
