-- corrects: oeis-a089494
import Mathlib

/-!
# A089494: finitely many palindromes in every Reverse and Add! trajectory

Source: https://oeis.org/A089494
Credit: Klaus Brockhaus

The Reverse and Add! trajectory of `k` is `k, k + rev(k), ...`: each term is the previous one plus
its digit reversal in base 10. The question: does the trajectory of every term `k` of A070788
contain only finitely many palindromes?

What changed: the original statement gave the exact value of three terms of A089494. That is another
question. Here the question on the palindromes is stated.

## Conventions

* A070788 lists the positive integers whose trajectory does not join the trajectory of any smaller
  one. Every trajectory joins that of a term, and joined trajectories coincide from some point on.
  So the claim for the terms of A070788 is the same as the claim for every `k ≥ 1`, stated here.
* `step^[i] k` is the term with index `i` of the trajectory. The terms increase strictly, so
  finitely many indices mean finitely many palindromes.
-/

namespace OMA.S_oeis_a089494_c2

/-- The value of the reversed decimal digit string. -/
def reverseDecimal (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One decimal reverse-and-add step. -/
def step (n : ℕ) : ℕ := n + reverseDecimal n

/-- For every `k ≥ 1` the trajectory of `k` contains only finitely many palindromes. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    {i : ℕ | reverseDecimal (step^[i] k) = step^[i] k}.Finite := by
  sorry

end OMA.S_oeis_a089494_c2
