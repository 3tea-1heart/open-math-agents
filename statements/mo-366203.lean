import Mathlib.Init

/-!
# Motivic cohomology and resolution of singularities

Source: https://mathoverflow.net/questions/366203

Partial formalization of the blow-up / Mayer-Vietoris Euler characteristic
additivity: if a resolution square `E → X̃ → X` over a center `Z ⊆ X` satisfies
`χ(X̃) - χ(E) = χ(X) - χ(Z)`, then `χ(X̃) = χ(X) + χ(E) - χ(Z)`, and any
invariant agreeing on the exceptional locus and center satisfies `χ(X̃) = χ(X)`.
-/

namespace OMA.S_mo_366203

theorem main :
    ∀ xTilde x e z : Int,
      xTilde - e = x - z →
      (xTilde = x + e - z) ∧ (e = z → xTilde = x) := by
  sorry

end OMA.S_mo_366203
