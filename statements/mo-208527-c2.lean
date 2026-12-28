-- corrects: mo-208527
import Mathlib

/-!
Source: https://mathoverflow.net/questions/208527
Credit: Sudharsan Rajendiran

The main question asks for a strict decrease in consecutive degrees.
Scholz’s comparison of degrees 397 and 400 is a possible sufficient condition.
The related questions on prime-degree bounds and root discriminants are separate.
-/

namespace OMA.S_mo_208527_c2

/-- The absolute discriminant d is attained and minimal among degree-n fields. -/
def minimumAt (n d : ℕ) : Prop :=
  (∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = n ∧
    (NumberField.discr K).natAbs = d) ∧
  ∀ (L : Type) [Field L] [NumberField L], Module.finrank ℚ L = n →
    d ≤ (NumberField.discr L).natAbs

theorem main :
    ∃ n a b : ℕ, 0 < n ∧ minimumAt n a ∧ minimumAt (n + 1) b ∧ b < a := by
  sorry

end OMA.S_mo_208527_c2
