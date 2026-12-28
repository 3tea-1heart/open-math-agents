import FormalConjectures.Wikipedia.ButsonHadamardMatrix

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R4 of Complex Hadamard conjecture for fourth roots of unity
-- Credit: @adavidzh

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R4
open ButsonHadamardMatrix

/-- Even residues. -/
def H1 : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m), m % 2 = 0 → ∃ M, IsButsonHadamard (n := 2 * m) 4 M

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (m : ℕ) (hm : 1 ≤ m), m % 2 ≠ 0 → ∃ M, IsButsonHadamard (n := 2 * m) 4 M

theorem main : H1 → H2 →
    type_of% @ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m hm
  by_cases hc : m % 2 = 0
  · exact @h1 m hm hc
  · exact @h2 m hm hc

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R4
