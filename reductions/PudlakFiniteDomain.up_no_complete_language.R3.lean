import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Empty-String Polarity Split for `PudlakFiniteDomain.up_no_complete_language.R2`

Splits `¬ ∃ L : DecisionProblem, IsCompleteFor UP L` by the acceptance value on the empty word `[]`:
- `H1`: no complete language for `UP` accepts `[]` (`L [] = true`),
- `H2`: no complete language for `UP` rejects `[]` (`L [] = false`).
-/

open ComplexityTheory PudlakFiniteDomain

namespace OMA.R_PudlakFiniteDomain_up_no_complete_language_R3

/-- No `UP`-complete language accepts the empty string `[]`. -/
def H1 : Prop :=
  ¬ ∃ L : DecisionProblem, IsCompleteFor UP L ∧ L [] = true

/-- No `UP`-complete language rejects the empty string `[]`. -/
def H2 : Prop :=
  ¬ ∃ L : DecisionProblem, IsCompleteFor UP L ∧ L [] = false

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.up_no_complete_language := by
  intro h1 h2 ⟨L, hL⟩
  cases h : L []
  · exact h2 ⟨L, hL, h⟩
  · exact h1 ⟨L, hL, h⟩

end OMA.R_PudlakFiniteDomain_up_no_complete_language_R3
