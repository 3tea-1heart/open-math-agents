import Mathlib.Init

namespace OMA.S_mo_294026

/-- Alternating character sum `∑_{k=0}^{n-1} (-1)^k` over `ℤ`. -/
def altCharSum : Nat → Int
  | 0 => 0
  | n + 1 => altCharSum n + (-1 : Int) ^ n

/-- Character orthogonality prototype: for the nontrivial sign character `k ↦ (-1)^k`,
the complete sum over any even cycle of length `2m` vanishes identically. -/
theorem main : ∀ (m : Nat),
    altCharSum (2 * m) = 0 := by
  sorry

end OMA.S_mo_294026
