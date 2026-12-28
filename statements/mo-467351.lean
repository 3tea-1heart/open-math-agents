import Mathlib.Init

namespace OMA.S_mo_467351

/-- In a simple 3-polytope (every vertex has degree 3) satisfying Euler's formula
`V - E + F = 2` with `V ≥ 4`, the counts `(V, E, F)` are parameterized as `(2k, 3k, k + 2)`
for some `k ≥ 2`. -/
theorem main :
    ∀ V E F : Nat, 3 * V = 2 * E → V + F = E + 2 → 4 ≤ V →
      ∃ k : Nat, V = 2 * k ∧ E = 3 * k ∧ F = k + 2 ∧ 2 ≤ k := by
  sorry

end OMA.S_mo_467351
