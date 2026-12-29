-- corrects: mo-141030
import Mathlib

/-!
# Congruence modulo the discriminant and isomorphism of finite covers

Source: https://mathoverflow.net/questions/141030
Credit: @yhay81

The source takes polynomials `P, P'` over `A = k⟦π⟧`, with `k` algebraically closed, and
`d = val (Δ(P))`, and asks whether `Spec A[t]/(P)` and `Spec A[t]/(P')` are isomorphic as soon as
`P` and `P'` agree modulo `π ^ (2 d + 1)`. It then asks the same over `R⟦π⟧`, for `R` an artinian
ring, when `P` and `P'` agree modulo `Δ(P) ^ 2 π`. Both questions are stated below, with a positive
answer, as the two halves of a conjunction.

What is corrected: the former edition put no condition on the degrees or the leading coefficients,
and it fails already for `P = t`, `P' = t + π t ^ 2`, where the degree jumps. The source does not
mention such a condition. Here the leading coefficient of `P` is a unit and `P'` has the same
degree as `P`. This includes the case where both are monic, since monic polynomials that agree
modulo `π` have the same degree.

Conventions:
* `π` is `PowerSeries.X`, and `P`, `P'` are `p`, `q`.
* The discriminant is Mathlib's `Polynomial.discr`, and `val` is `PowerSeries.order`. The
  hypothesis `p.discr.order = d` with `d : ℕ` says that the discriminant is not zero.
* `AdjoinRoot p` is the quotient `A[t]/(p)`. The isomorphism is one of `A`-algebras, that is, an
  isomorphism of the two spectra over `Spec A`; in particular the two schemes are isomorphic.
-/

namespace OMA.S_mo_141030_c2

open Polynomial
open scoped PowerSeries

universe u

/-- The first question: `k` is an algebraically closed field, `d` is the valuation of the
discriminant of `p`, and `p`, `q` agree modulo `π ^ (2 d + 1)`. -/
def FieldClaim : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p q : k⟦X⟧[X]) (d : ℕ),
    IsUnit p.leadingCoeff → q.natDegree = p.natDegree →
    p.discr.order = d →
    C ((PowerSeries.X : k⟦X⟧) ^ (2 * d + 1)) ∣ q - p →
    Nonempty (AdjoinRoot p ≃ₐ[k⟦X⟧] AdjoinRoot q)

/-- The second question: `R` is an artinian ring, and `p`, `q` agree modulo `Δ(p) ^ 2 π`. -/
def ArtinianClaim : Prop :=
  ∀ (R : Type u) [CommRing R] [IsArtinianRing R] (p q : R⟦X⟧[X]),
    IsUnit p.leadingCoeff → q.natDegree = p.natDegree →
    C (p.discr ^ 2 * (PowerSeries.X : R⟦X⟧)) ∣ q - p →
    Nonempty (AdjoinRoot p ≃ₐ[R⟦X⟧] AdjoinRoot q)

theorem main : FieldClaim.{u} ∧ ArtinianClaim.{u} := by
  sorry

end OMA.S_mo_141030_c2
