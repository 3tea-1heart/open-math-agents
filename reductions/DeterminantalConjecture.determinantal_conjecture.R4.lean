import FormalConjectures.Wikipedia.DeterminantalConjecture

-- Reduction DeterminantalConjecture.determinantal_conjecture.R4 of Determinantal conjecture
-- Credit: @adavidzh

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R4
open DeterminantalConjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)), Nonempty n → (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (d1 d2 : n → ℂ) (U1 U2 : unitary (Matrix n n ℂ)), ¬ Nonempty n → (U1 * Matrix.diagonal d1 * star U1 + U2 * Matrix.diagonal d2 * star U2).det
      ∈ convexHull ℝ { ∏ i, (d1 i + d2 (σ i)) | σ : Equiv.Perm n }

theorem main : H1 → H2 →
    type_of% @DeterminantalConjecture.determinantal_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1 _inst2 d1 d2 U1 U2
  by_cases hc : Nonempty n
  · exact @h1 n _inst1 _inst2 d1 d2 U1 U2 hc
  · exact @h2 n _inst1 _inst2 d1 d2 U1 U2 hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R4
