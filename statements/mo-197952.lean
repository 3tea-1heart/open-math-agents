import Mathlib.Init

namespace OMA.S_mo_197952

/-- Number of odd and even theta characteristics of a smooth curve of genus `g`. -/
def oddTheta (g : Nat) : Nat := 2 ^ (g - 1) * (2 ^ g - 1)
def evenTheta (g : Nat) : Nat := 2 ^ (g - 1) * (2 ^ g + 1)

/-- For a smooth plane quartic (`g = 3`), there are `28` bitangents (odd theta characteristics)
and `36` even theta characteristics; in general for any `g ≥ 1`, their sum is `2^(2g)`. -/
theorem main :
    oddTheta 3 = 28 ∧
    evenTheta 3 = 36 ∧
    (∀ g : Nat, 1 ≤ g → oddTheta g + evenTheta g = 2 ^ (2 * g)) := by
  sorry

end OMA.S_mo_197952
