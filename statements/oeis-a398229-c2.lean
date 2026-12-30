-- corrects: oeis-a398229
import Mathlib

/-!
# OEIS A398229: pairs of polynomial sequences over GF(2) with the same continuant

Source: https://oeis.org/A398229
Credit: Sudharsan Rajendiran

A398229(n) is the number of ordered pairs of finite sequences of polynomials over GF(2), each
polynomial of degree 1 or 2 and each sequence of total degree `n`, having the same continuant. The
question: is `a(n) ~ C * 2^n * F(n+1)^2`, where `F` is the Fibonacci sequence and
`C = 2 * Product_P (1 - 1/(|P| (|P| + 1))) = 1.2565939...`, the product being over the irreducible
polynomials `P` over GF(2), with `|P| = 2^(deg P)`?

What changed: the original statement was the conjecture of Mesirov and Sweet, that every monic
polynomial is such a continuant. The page gives it only as context. The asymptotic is now stated.

Conventions: the continuant of a list is computed with the pair recursion of the Python program of
the entry: `aux [] = (1, 0)` and `aux (a :: l) = (a * p + q, p)` where `(p, q) = aux l`, and the
continuant is the first component (continuants are invariant under reversing the list, so the
reading order does not matter). The set counted by `a n` is finite, because a list of total degree
`n` has at most `n` entries. The infinite product converges absolutely: there are at most `2^d`
irreducible polynomials of degree `d`, and each factor differs from 1 by less than `4^(-d)`.
Control (computed): `a 1, ..., a 6 = 2, 18, 100, 512, 2604, 13760`, and the quotient
`a n / (2^n * F(n+1)^2)` is 1.2598 for `n = 12`.
-/

namespace OMA.S_oeis_a398229_c2

open Polynomial

/-- The pair `(K(l), K(l without its first entry))` of continuants. -/
noncomputable def aux : List (ZMod 2)[X] → (ZMod 2)[X] × (ZMod 2)[X]
  | [] => (1, 0)
  | a :: l => (a * (aux l).1 + (aux l).2, (aux l).1)

/-- The continuant of a list of polynomials. -/
noncomputable def cont (l : List (ZMod 2)[X]) : (ZMod 2)[X] := (aux l).1

/-- `l` is a sequence of polynomials of degree 1 or 2, of total degree `n`. -/
def IsSeq (n : ℕ) (l : List (ZMod 2)[X]) : Prop :=
  (∀ q ∈ l, q.natDegree = 1 ∨ q.natDegree = 2) ∧ (l.map fun q => q.natDegree).sum = n

/-- A398229(n): the number of ordered pairs of such sequences with the same continuant. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {s : List (ZMod 2)[X] × List (ZMod 2)[X] |
    IsSeq n s.1 ∧ IsSeq n s.2 ∧ cont s.1 = cont s.2}

/-- The constant `C`, a product over the irreducible polynomials over GF(2). -/
noncomputable def C₀ : ℝ :=
  2 * ∏' P : {P : (ZMod 2)[X] // Irreducible P},
    (1 - 1 / ((2 : ℝ) ^ P.val.natDegree * ((2 : ℝ) ^ P.val.natDegree + 1)))

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((2 : ℝ) ^ n * (Nat.fib (n + 1) : ℝ) ^ 2))
      Filter.atTop (nhds C₀) := by
  sorry

end OMA.S_oeis_a398229_c2
