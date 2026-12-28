import OMAStatements.S_wpc_kalai_3d_conjecture

-- Reduction wpc-kalai-3d-conjecture.R2 of Kalai's 3^d conjecture
-- Credit: @adavidzh

namespace OMA.R_wpc_kalai_3d_conjecture_R2
open OMA.S_wpc_kalai_3d_conjecture

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))), d % 2 = 0 → (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (S : Finset (EuclideanSpace ℝ (Fin d))), d % 2 ≠ 0 → (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
      (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
    3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_kalai_3d_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d S
  by_cases hc : d % 2 = 0
  · exact @h1 d S hc
  · exact @h2 d S hc

end OMA.R_wpc_kalai_3d_conjecture_R2
