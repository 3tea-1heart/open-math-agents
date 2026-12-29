import Mathlib.Init

namespace OMA.S_mo_487749

/-- Euler characteristic of a 3-term deformation complex `0 → C^0 → C^1 → C^2 → 0`. -/
def defEuler (h0 h1 h2 : Int) : Int :=
  h0 - h1 + h2

/-- Statement: exact relation expressing the rank `h^1` of the first cohomology of the
holomorphic tangent sheaf in terms of `h^0`, `h^2`, and the Euler characteristic `χ`, together
with its lower bound `h^1 ≥ h^0 - χ` whenever `h^2 ≥ 0`. -/
theorem main :
    (∀ h0 h1 h2 χ : Int, defEuler h0 h1 h2 = χ → h1 = h0 + h2 - χ) ∧
    (∀ h0 h1 h2 χ : Int, defEuler h0 h1 h2 = χ → 0 ≤ h2 → h0 - χ ≤ h1) ∧
    (∀ h0 h1 h2 χ : Int, defEuler h0 h1 h2 = χ → 0 ≤ h0 → 0 ≤ h2 → -χ ≤ h1) := by
  sorry

end OMA.S_mo_487749
