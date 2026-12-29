import Mathlib.Init

namespace OMA.S_mo_144588

/-- Abstract Riemann-Roch data for divisors on a curve of genus `g`:
`l D - l (K - D) = deg D + 1 - g` with `deg (K - D) = (2 * g - 2) - deg D`. -/
structure RiemannRochData where
  g : Int
  Div : Type
  deg : Div → Int
  l : Div → Int
  dual : Div → Div
  deg_dual : ∀ D, deg (dual D) = (2 * g - 2) - deg D
  l_nonneg : ∀ D, 0 ≤ l D
  rr : ∀ D, l D - l (dual D) = deg D + 1 - g

/-- From the Riemann-Roch identity follow Riemann's inequality,
duality symmetry at degree `g - 1`, and the canonical degree `deg(dual D) + deg D = 2g - 2`. -/
theorem main : ∀ (R : RiemannRochData) (D : R.Div),
    (R.deg D + 1 - R.g ≤ R.l D) ∧
    (R.deg D = R.g - 1 → R.l D = R.l (R.dual D)) ∧
    (R.deg D + R.deg (R.dual D) = 2 * R.g - 2) := by
  sorry

end OMA.S_mo_144588
