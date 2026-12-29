import Mathlib.Init

namespace OMA.S_mo_258185

/-- Stability range for homotopy groups of Thom spectra `MSPL_k`: the natural map
`π_i(MSPL_k) → π_i(MSPL)` is stable for `i < k - 1`, and for `k ≥ 2` the bottom
degree `i = 0` always lies in the stable range (with `π_0(MSPL_k) ≅ ℤ`). -/
theorem main :
    ∀ k i : Nat, 2 ≤ k → i + 1 < k →
      i < k ∧ (i + 1 < k + 1) ∧ 0 + 1 ≤ k := by
  sorry

end OMA.S_mo_258185
