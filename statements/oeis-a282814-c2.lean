-- corrects: oeis-a282814
import Mathlib

/-!
# A282814: loop lengths of Conway's subprime Fibonacci sequences

Source: https://oeis.org/A282814
Credit: Sudharsan Rajendiran

In a subprime Fibonacci sequence each new term is the sum of the two previous terms, divided by
its least prime factor when this sum is not prime. The question: when the two starting values run
over all positive integers, do only finitely many loop lengths occur?

What changed: the original statement claimed that every such sequence ends in a loop and that the
length is one of seven given numbers. That is much stronger. Here a sequence that never enters a
loop contributes no length, and no list is given.

`step` acts on the pairs of consecutive terms. The length of a loop is the minimal period of
`step` at a pair reached from `(n, k)`. It is 0 when this pair is not periodic, hence the
condition `0 < L`.
-/

namespace OMA.S_oeis_a282814_c2

/-- Keep a prime; divide a nonprime by its least prime factor. -/
def reduce (m : ℕ) : ℕ :=
  if m.Prime then m else m / m.minFac

/-- One step of the subprime Fibonacci recursion on pairs of consecutive terms. -/
def step (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.2, reduce (x.1 + x.2))

/-- Only finitely many loop lengths occur. -/
theorem main :
    {L : ℕ | 0 < L ∧ ∃ n k N : ℕ, 1 ≤ n ∧ 1 ≤ k ∧
      L = Function.minimalPeriod step (step^[N] (n, k))}.Finite := by
  sorry

end OMA.S_oeis_a282814_c2
