import Mathlib.Init

namespace OMA.S_mo_339088

/-- Freshman's Dream in characteristic `2` (the simplest case of the Frobenius
endomorphism underlying Cartier's theory): `(a + b)^2 ≡ a^2 + b^2 (mod 2)`. -/
theorem main : ∀ (a b : Int),
    ((a + b) * (a + b) - (a * a + b * b)) % 2 = 0 := by
  sorry

end OMA.S_mo_339088
