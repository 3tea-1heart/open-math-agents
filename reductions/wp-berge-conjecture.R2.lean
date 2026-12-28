import OMAStatements.S_wp_berge_conjecture

-- Reduction wp-berge-conjecture.R2 of Berge conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_berge_conjecture_R2
open OMA.S_wp_berge_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (k : C(Circle, Sphere3)), Nonempty (C(Circle, Sphere3)) → AdmitsLensSurgery k → IsBergeKnot k

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : C(Circle, Sphere3)), ¬ Nonempty (C(Circle, Sphere3)) → AdmitsLensSurgery k → IsBergeKnot k

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_berge_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : Nonempty (C(Circle, Sphere3))
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_wp_berge_conjecture_R2
