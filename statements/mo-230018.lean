import Mathlib.Init

namespace OMA.S_mo_230018

/-- Positive `abc` triple satisfying `a + b = c`. -/
structure ABCTriple where
  a : Nat
  b : Nat
  c : Nat
  ha : 0 < a
  hb : 0 < b
  hsum : a + b = c

/-- In every positive `abc` triple, `c` strictly dominates both `a` and `b`,
    and is at least `2`. -/
theorem main : ∀ (t : ABCTriple),
    t.a < t.c ∧ t.b < t.c ∧ 2 ≤ t.c := by sorry

end OMA.S_mo_230018
