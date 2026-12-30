import Mathlib.Init

namespace OMA.S_mo_149382

/-- Dominant term of the van Hoeij–Novocin factoring complexity bound `d^6 + d^4 * L^2`. -/
def factoringBound (d L : Nat) : Nat :=
  d ^ 6 + d ^ 4 * L ^ 2

/-- Statement: simple polynomial degree/complexity dominance bounds: for all `d ≥ 1` and `L ≥ 0`,
`d^4 ≤ d^6`, `d^4 * L^2 ≤ factoringBound d L`, and `factoringBound` is monotone in both `d` and `L`. -/
theorem main :
    (∀ d : Nat, 1 ≤ d → d ^ 4 ≤ d ^ 6) ∧
    (∀ d L : Nat, d ^ 4 * L ^ 2 ≤ factoringBound d L) ∧
    (∀ d1 d2 L1 L2 : Nat, d1 ≤ d2 → L1 ≤ L2 → factoringBound d1 L1 ≤ factoringBound d2 L2) := by
  sorry

end OMA.S_mo_149382
