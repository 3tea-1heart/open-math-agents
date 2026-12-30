import FormalConjectures.ErdosProblems.«855»

-- Reduction Erdos855.erdos_855.R5 of Erdős Problem 855
-- Credit: @adavidzh

namespace OMA.R_Erdos855_erdos_855_R5

open Filter
open scoped Nat.Prime

/-- Even-first-coordinate branch. -/
def H1 : Prop :=
  ∀ᶠ (xy : ℕ × ℕ) in Filter.atTop ×ˢ Filter.atTop,
    xy.1 % 2 = 0 → π (xy.1 + xy.2) ≤ π xy.1 + π xy.2

/-- Odd-first-coordinate branch. -/
def H2 : Prop :=
  ∀ᶠ (xy : ℕ × ℕ) in Filter.atTop ×ˢ Filter.atTop,
    xy.1 % 2 ≠ 0 → π (xy.1 + xy.2) ≤ π xy.1 + π xy.2

theorem main : H1 → H2 → type_of% @Erdos855.erdos_855 := by
  intro h1 h2
  filter_upwards [h1, h2] with xy h1xy h2xy
  by_cases hc : xy.1 % 2 = 0
  · exact h1xy hc
  · exact h2xy hc

end OMA.R_Erdos855_erdos_855_R5
