import FormalConjectures.Paper.LatinSquare

-- Reduction LatinSquare.latinSquareNearTransversal.R4 of Conjectures about Latin Squares — latinSquareNearTransversal
-- Credit: @adavidzh

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R4
open LatinSquare

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), n % 2 = 0 → ∃ ρ σ, IsNearTransversal L ρ σ

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : LatinSquare n), n % 2 ≠ 0 → ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 →
    type_of% @LatinSquare.latinSquareNearTransversal := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_LatinSquare_latinSquareNearTransversal_R4
