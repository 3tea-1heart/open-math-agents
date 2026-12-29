import Mathlib.Init

namespace OMA.S_mo_216332

/-- Dimension of the moduli space of smooth genus-`g` curves (`g ≥ 2`). -/
def moduliDim (g : Nat) : Nat := 3 * g - 3

/-- Dimension of the hyperelliptic locus of genus-`g` curves (`g ≥ 2`):
`2g + 2` Weierstrass branch points modulo the 3-dimensional group `PGL₂`. -/
def hyperellipticDim (g : Nat) : Nat := (2 * g + 2) - 3

/-- Dimension of the space of plane curves of degree `d` modulo `PGL₃`
(`(d+2)(d+1)/2 - 1 - 8`). -/
def planeCurveModuliDim (d : Nat) : Nat := ((d + 2) * (d + 1)) / 2 - 9

/-- Arithmetic genus of a smooth plane curve of degree `d`. -/
def planeCurveGenus (d : Nat) : Nat := ((d - 1) * (d - 2)) / 2

/-- Moduli dimension gap explaining why Mestre's hyperelliptic algorithm (exact for `g = 2`,
where every smooth curve is hyperelliptic) does not cover general curves of genus `g ≥ 3`,
while smooth plane quartics (`d = 4`) match the full genus-`3` moduli dimension `6`. -/
theorem main :
    (∀ g : Nat, 2 ≤ g → hyperellipticDim g ≤ moduliDim g) ∧
    (∀ g : Nat, 2 ≤ g → moduliDim g - hyperellipticDim g = g - 2) ∧
    (∀ g : Nat, 2 ≤ g → (hyperellipticDim g = moduliDim g ↔ g = 2)) ∧
    (∀ g : Nat, 3 ≤ g → hyperellipticDim g < moduliDim g) ∧
    (planeCurveGenus 4 = 3 ∧ planeCurveModuliDim 4 = moduliDim 3 ∧
      hyperellipticDim 3 < planeCurveModuliDim 4) := by sorry

end OMA.S_mo_216332
