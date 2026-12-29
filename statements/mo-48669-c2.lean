-- corrects: mo-48669
import Mathlib

/-!
# A nontrivial polynomial taking infinitely many prime values at primes

The question: for a nonconstant `f ∈ ℤ[x]` let `A_f = {f(p) : p and f(p) are both prime}`
and `P = {f nonconstant : A_f is infinite}`. Is any nontrivial polynomial known to lie in
`P`? The source's trivial example is `f(x) = x`. `f(x) = x + 2 ∈ P` is the twin prime
conjecture, and `f(x) = 4x + 1 ∈ P` is another open conjecture.

Source: https://mathoverflow.net/questions/48669
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

Reading chosen.
* "Nontrivial" is read as `f ≠ X`, the only example the source calls trivial.
* The statement is the existence direction: some nonconstant `f ≠ X` lies in `P`. A proof
  (constructive or not) answers the question positively; a disproof shows that `X` is the
  only polynomial in `P`, which would refute the twin prime conjecture.
* "Prime" means a positive prime, as in the source's examples: `A_f` is a set of natural
  primes `q`, with `f(p) = q` in `ℤ`. Negative values such as `-p` do not count.
* `mo-48669` stated only a parity obstruction for one class of polynomials.

Degenerate cases checked by hand.
* Constant `f` are excluded by `0 < f.natDegree` (a constant prime `f = q` would make
  `A_f = {q}`, finite anyway).
* `f = X` is excluded; every other nonconstant `f` agrees with `X` at finitely many points,
  so no `f` is in `P` merely because `f(p) = p`.
-/

namespace OMA.S_mo_48669_c2

open Polynomial

/-- `A_f`: the prime values `f(p)` taken at prime inputs `p`. -/
def A (f : ℤ[X]) : Set ℕ :=
  {q : ℕ | q.Prime ∧ ∃ p : ℕ, p.Prime ∧ f.eval (p : ℤ) = (q : ℤ)}

theorem main : ∃ f : ℤ[X], 0 < f.natDegree ∧ f ≠ X ∧ (A f).Infinite := by
  sorry

end OMA.S_mo_48669_c2
