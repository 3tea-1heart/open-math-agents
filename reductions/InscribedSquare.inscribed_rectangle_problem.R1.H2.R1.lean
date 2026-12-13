import OMAReductions.R_InscribedSquare_inscribed_rectangle_problem_R1

/-!
# Unit-Norm Normalization (`‖γ (-1)‖ = 1`) and Inscribed Square (`r = 1`) vs. Strictly Rectangular (`1 < r`) Split for the Inscribed Rectangle Problem (`R1.H2`)

Unconditionally deduces `‖γ (-1)‖ = 1` (and hence `γ (-1) ≠ 0`) from `γ 1 = 0` and
`dist (γ 1) (γ (-1)) = 1`, and splits `InscribedSquare.inscribed_rectangle_problem.R1.H2` (`1 ≤ r`) into:
- `H1`: Toeplitz's inscribed square problem (`r = 1`);
- `H2`: strictly non-square inscribed rectangles (`1 < r`).
-/

open Topology InscribedSquare
open scoped EuclideanGeometry

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R1

/-- Toeplitz's inscribed square problem (`r = 1`) for normalized Jordan curves. -/
def H1 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ →
    γ 1 = 0 → ‖γ (-1)‖ = 1 →
    ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) 1

/-- Strictly non-square inscribed rectangles (`1 < r`) for normalized Jordan curves. -/
def H2 : Prop :=
  ∀ (γ : Circle → ℝ²), IsEmbedding γ →
    γ 1 = 0 → ‖γ (-1)‖ = 1 →
    ∀ r : ℝ, 1 < r →
      ∃ t₁ t₂ t₃ t₄ : Circle, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

theorem main :
    H1 → H2 → OMA.R_InscribedSquare_inscribed_rectangle_problem_R1.H2 := by
  intro h1 h2 γ hemb h0 hdist r hr
  have hnorm : ‖γ (-1)‖ = 1 := by
    rw [h0, dist_zero_left] at hdist
    exact hdist
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact h1 γ hemb h0 hnorm
  · exact h2 γ hemb h0 hnorm r hlt

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R1_H2_R1
