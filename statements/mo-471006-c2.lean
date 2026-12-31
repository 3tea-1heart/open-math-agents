-- corrects: mo-471006
import Mathlib

/-!
# Irreducible polynomials with roots in (0, K) and fixed absolute trace

Source: https://mathoverflow.net/questions/471006 (asked by Dawid Kielak)
Credit: @yhay81

The question: let K, t > 0 be real. Is the set P(K, t) of monic integer polynomials, all of whose
roots are real and lie in the interval (0, K), and whose absolute trace (the sum of the roots
divided by the degree) equals t, a finite set? `main` states the answer yes, for all K, t > 0;
the accompanying proof refutes it, at K = 4 and t = 2.

The former edition allowed repeated factors, so the powers of X - 1 already refuted it (K = 2,
t = 1). Here the polynomials are irreducible, that is, minimal polynomials of algebraic integers.
The body of the question does not write this word, but its title speaks of algebraic integers, and
its remark that the answer should be yes for t < 1.7 fails for the powers of X - 1, which have t = 1.

Conventions: irreducible means irreducible in ℤ[X]; the roots are counted with multiplicity; the
splitting condition over ℝ says that all complex roots are real. An irreducible monic polynomial has
positive degree, so the quotient is a genuine mean.

Not treated: the question in the title, with bounded height in place of roots in (0, K), which the
source distinguishes from the question in the body; and for which individual pairs (K, t) the set
is finite.
-/

namespace OMA.S_mo_471006_c2

open Polynomial

/-- The irreducible monic integer polynomials with all roots real and in `(0, K)`, and with
absolute trace (sum of the roots divided by the degree) equal to `t`. -/
def P (K t : ℝ) : Set ℤ[X] :=
  {p | p.Monic ∧ Irreducible p ∧
    (p.map (Int.castRingHom ℝ)).Splits ∧
    (∀ x ∈ (p.map (Int.castRingHom ℝ)).roots, 0 < x ∧ x < K) ∧
    (p.map (Int.castRingHom ℝ)).roots.sum / (p.natDegree : ℝ) = t}

theorem main : ∀ K t : ℝ, 0 < K → 0 < t → (P K t).Finite := by
  sorry

end OMA.S_mo_471006_c2
