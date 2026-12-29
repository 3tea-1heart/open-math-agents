import Mathlib.Init

namespace OMA.S_mo_133218

/-- Fundamental factor-bound theorem of algorithmic number theory (basis of trial
division and factoring): every composite natural number `n ≥ 2` has a nontrivial divisor
`d` with `2 ≤ d` and `d * d ≤ n`. -/
theorem main :
    ∀ n a b : Nat, 2 ≤ a → 2 ≤ b → n = a * b →
      ∃ d : Nat, 2 ≤ d ∧ d ∣ n ∧ d * d ≤ n := by
  sorry

end OMA.S_mo_133218
