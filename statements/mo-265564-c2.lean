-- corrects: mo-265564
import Mathlib

/-!
# When is Z[x]/(m(x)) a Dedekind domain?

Source: https://mathoverflow.net/questions/265564
Credit: @yhay81

Question: let m be a monic irreducible polynomial in Z[x]. Is there a criterion for the quotient ring
Z[x]/(m(x)) to be a Dedekind domain?

The former edition states that the ring of integers of a number field is a Dedekind domain. It does
not mention the ring Z[x]/(m(x)), and it contains no criterion.

This edition states a necessary and sufficient criterion for every monic irreducible m. The following
are equivalent.
1. Z[x]/(m(x)) is a Dedekind domain.
2. For every prime p and every monic g in Z[x] that is irreducible modulo p and whose square divides m
   modulo p, the remainder of m on division by g is not divisible by p^2.
3. The same condition, only for the primes p whose square divides the discriminant of m, and only for
   the polynomials g with all coefficients in {0, ..., p - 1}.
Condition 3 is a finite check for a given m, because the discriminant of m is not zero. If the
discriminant is squarefree, there is nothing to check; this is the sufficient condition that KConrad
mentions in a comment under the question.
The criterion is a test for a given m, not a closed description of all such m; nfdc23 comments that a
useful general sufficient criterion beyond the Eisenstein case is unlikely.

The criterion is a form of Dedekind's classical index criterion. The conditions on g say together that m
lies in the square of the maximal ideal (p, g) of Z[x]; compare K. Uchida, When is Z[alpha] the ring of
the integers?, Osaka J. Math. 14 (1977), 155-157. The paper arXiv:1809.04122 compares the criteria of
Dedekind and Uchida.
-/

namespace OMA.S_mo_265564_c2

open Polynomial

/-- The polynomial `g` is an obstruction at `p`: modulo `p` it is irreducible and its square divides `m`,
and the remainder of `m` on division by `g` is divisible by `p ^ 2`. -/
def IsObstruction (m : ℤ[X]) (p : ℕ) (g : ℤ[X]) : Prop :=
  Irreducible (g.map (Int.castRingHom (ZMod p))) ∧
    (g.map (Int.castRingHom (ZMod p))) ^ 2 ∣ m.map (Int.castRingHom (ZMod p)) ∧
    C ((p : ℤ) ^ 2) ∣ m %ₘ g

theorem main : ∀ m : ℤ[X], m.Monic → Irreducible m →
    List.TFAE [
      IsDedekindDomain (ℤ[X] ⧸ Ideal.span {m}),
      ∀ p : ℕ, p.Prime → ∀ g : ℤ[X], g.Monic → ¬ IsObstruction m p g,
      ∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ m.discr →
        ∀ g : ℤ[X], g.Monic → (∀ i, 0 ≤ g.coeff i ∧ g.coeff i < p) → ¬ IsObstruction m p g] := by
  sorry

end OMA.S_mo_265564_c2
