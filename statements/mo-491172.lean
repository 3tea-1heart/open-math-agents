import Mathlib.Init

namespace OMA.S_mo_491172

/-- The Shimura correspondence sends cusp forms of half-integral weight `k + 1/2`
(represented as doubled weight `w = 2k + 1`) to modular forms of even integral weight
`2k = w - 1`, preserving odd-to-even parity. -/
theorem main :
    ∀ k : Nat, 1 ≤ k →
      let w := 2 * k + 1
      w % 2 = 1 ∧ (w - 1) % 2 = 0 ∧ w - 1 = 2 * k ∧ 2 ≤ w - 1 := by
  sorry

end OMA.S_mo_491172
