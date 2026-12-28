import FormalConjectures.Wikipedia.RiemannZetaValues

/-!
# Reality vs. Real-Part Irrationality Split for `ζ(11)` (`RiemannZetaValues.irrational_eleven.R2`)

Splits `∃ x, Irrational x ∧ riemannZeta 11 = x` into:
- `H1`: `(riemannZeta 11).im = 0` (reality of `ζ(11)`),
- `H2`: `Irrational (riemannZeta 11).re` (irrationality of the real value of `ζ(11)`).
-/

namespace OMA.R_RiemannZetaValues_irrational_eleven_R2

/-- Reality of `riemannZeta 11`. -/
def H1 : Prop :=
  (riemannZeta 11).im = 0

/-- Irrationality of the real part of `riemannZeta 11`. -/
def H2 : Prop :=
  Irrational (riemannZeta 11).re

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_eleven := by
  intro h1 h2
  refine ⟨(riemannZeta 11).re, h2, ?_⟩
  apply Complex.ext
  · rfl
  · exact h1

end OMA.R_RiemannZetaValues_irrational_eleven_R2
