import OMAStatements.S_oeis_a053695

-- Reduction oeis-a053695.R4 of A053695: Differences between record prime gaps.
-- Credit: @adavidzh

namespace OMA.R_oeis_a053695_R4
open OMA.S_oeis_a053695

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → recordGap (n + 1) ≤ 2 * recordGap n

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → recordGap (n + 1) ≤ 2 * recordGap n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a053695.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a053695_R4
