-- corrects: mo-468771
import Mathlib

/-!
# Three consecutive powerful numbers

Source: https://mathoverflow.net/questions/468771
Credit: @jarrettbranch

A powerful number is a positive integer `m` such that `p ∣ m` implies `p^2 ∣ m` for every prime
`p`. The question recalls Erdős's conjecture that three consecutive powerful numbers do not exist,
and asks for obstructions that rule out families of triples. Its precise part is question 2: is
there an even `B` for which `(B^k - 1, B^k, B^k + 1)` is never a triple of powerful numbers, for all
`k`?

What changed: the original statement was Erdős's conjecture itself, which the page only cites as
background. `main` is now question 2. Question 1 (find more moduli with congruence obstructions) is
open-ended and is left out.

Conventions:
* Powerful numbers are positive.
* `B ≥ 2` and `k ≥ 1`, so `B^k - 1 ≥ 1` and the subtraction in `ℕ` is the usual one. (For `B = 0`,
  and for `k = 0`, the triple contains 0 and there is nothing to ask.)
* For `k ≥ 2` the number `B^k` is always powerful, so the content is about `B^k - 1` and `B^k + 1`.
-/

namespace OMA.S_mo_468771_c2

/-- `m` is powerful. -/
def Powerful (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m

/-- Question 2: some even `B` gives no powerful triple `(B^k - 1, B^k, B^k + 1)`, for all `k`. -/
theorem main : ∃ B : ℕ, 2 ≤ B ∧ Even B ∧ ∀ k : ℕ, 1 ≤ k →
    ¬ (Powerful (B ^ k - 1) ∧ Powerful (B ^ k) ∧ Powerful (B ^ k + 1)) := by
  sorry

end OMA.S_mo_468771_c2
