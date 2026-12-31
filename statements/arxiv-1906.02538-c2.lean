-- corrects: arxiv-1906.02538
import Mathlib

/-!
# Finitely many primes p admit a (p, l)-universal diagonal ternary form

Source: https://arxiv.org/abs/1906.02538
Credit: Sudharsan Rajendiran (first edition of this statement)

T. Hejda and V. Kala, Ternary quadratic forms representing a given arithmetic progression
(arXiv 1906.02538v2). A positive quadratic form is `(k, l)`-universal if it represents all the
numbers `k x + l` with `x` a non-negative integer.

Conjecture 2: "There are only finitely many primes `p` and `1 ≤ l < p` possessing a diagonal
ternary positive `(p, l)`-universal quadratic form." This is what `main` states.

What was wrong with the former edition. It also asserted the paper's stronger Conjecture 3, a
complete table of the universal forms. One form missing from that table would refute the
conjunction and leave the question open. The second half and the table are removed; the rest is
unchanged.

Conventions: a diagonal ternary positive form is given by its coefficients `a, b, c ≥ 1`; it
represents `m` if `a u^2 + b v^2 + c w^2 = m` for some integers `u, v, w`. The conjecture is
stated as finiteness of the set of pairs `(p, l)`, equivalent to finiteness of the set of primes
since `1 ≤ l < p`.
-/

namespace OMA.S_arxiv_1906_02538_c2

/-- The diagonal form `a u^2 + b v^2 + c w^2` represents every number `k x + l`, `x ≥ 0`. -/
def IsUniversal (k l a b c : ℕ) : Prop :=
  ∀ x : ℕ, ∃ u v w : ℤ, (a : ℤ) * u ^ 2 + (b : ℤ) * v ^ 2 + (c : ℤ) * w ^ 2 = (k : ℤ) * x + l

/-- Conjecture 2 of Hejda and Kala. -/
theorem main :
    {q : ℕ × ℕ | q.1.Prime ∧ 1 ≤ q.2 ∧ q.2 < q.1 ∧
        ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ IsUniversal q.1 q.2 a b c}.Finite := by
  sorry

end OMA.S_arxiv_1906_02538_c2
