-- corrects: oeis-a336744
import Mathlib

/-!
# A336744: infinitely many bases with exactly three cycles for the sum of squares of digits

Source: https://oeis.org/A336744
Credit: @gaudinfrederic

For a base `b ≥ 2`, let `S_b(m)` be the sum of the squares of the base-`b` digits of `m`. Iterating
`S_b` from any `m ≥ 1` ends in a cycle. The question: are there infinitely many `b ≥ 2` for which
`S_b` has exactly three cycles on the positive integers?

What changed: the original statement was another conjecture of the source, that 2 and 4 are the only
bases with exactly one cycle. It does not bear on the main question.

## Conventions

* `PerPt b m`: `m ≥ 1` is a periodic point of `S_b`, fixed points included. The integer 0 is left
  out.
* `Cycles b` is the set of the orbits of the periodic points, so each cycle is counted once. It is
  finite for every `b ≥ 2`, so `ncard` is the number of cycles.

## Not covered

The conjecture that 2 and 4 are the only bases with exactly one cycle.
-/

namespace OMA.S_oeis_a336744_c2

/-- Sum of the squares of the base-`b` digits of `m`. -/
def Ssq (b m : ℕ) : ℕ := ((Nat.digits b m).map (· ^ 2)).sum

/-- `m` is a periodic point of `Ssq b`: `m ≥ 1` and `S_b^t m = m` for
some `t ≥ 1`. -/
def PerPt (b m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ t : ℕ, 1 ≤ t ∧ Nat.iterate (Ssq b) t m = m

/-- Forward orbit of `m`; for periodic `m` this is its cycle. -/
def Orb (b m : ℕ) : Set ℕ :=
  {x | ∃ j : ℕ, Nat.iterate (Ssq b) j m = x}

/-- The set of cycles of `Ssq b`: orbits of all periodic points
`m ≥ 1`. -/
def Cycles (b : ℕ) : Set (Set ℕ) :=
  {O | ∃ m : ℕ, PerPt b m ∧ O = Orb b m}

/-- Infinitely many bases `b ≥ 2` have exactly three cycles. -/
theorem main : {b : ℕ | 2 ≤ b ∧ (Cycles b).ncard = 3}.Infinite := by
  sorry

end OMA.S_oeis_a336744_c2
