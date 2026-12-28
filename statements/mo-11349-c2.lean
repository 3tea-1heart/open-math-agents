-- corrects: mo-11349
import Mathlib

/-!
# Plane cubics over the rationals with, and without, a rational point: Zariski density

Source: https://mathoverflow.net/questions/11349/are-most-cubic-plane-curves-over-the-rationals-elliptic
Credit: @yhay81

This edition states Question 2 of the source in full: are either of the sets
{cubics with no rational point} and {cubics with at least one rational point} Zariski dense?
The theorem says that both are Zariski dense in the projective space `P^9` of plane cubics.

Not treated: Question 1 of the source, on the behaviour of the proportion `E(N) / (2N+1)^10` of
cubics with a rational point among those with integer coefficients in `[-N, N]` as `N` grows, and on
whether it has a limit.

The former edition stated that `x^3 + 2y^3 + 4z^3 = 0` has only the trivial rational solution, which
is about one cubic and answers neither question.

Conventions. A plane cubic over `ℚ` is given by a nonzero homogeneous polynomial of degree 3 in three
variables; singular and reducible cubics are included, as in the source's description by ten
coefficients. A rational point is a nonzero rational vector at which the polynomial vanishes. A set of
cubics is Zariski dense if no hypersurface of `P^9` contains it, that is, if the only homogeneous
polynomial in the ten coefficients that vanishes on the whole set is zero. The equation of the
hypersurface may have coefficients in any field `K` containing `ℚ`, for example `ℚ` or `ℂ`.

The argument follows Felipe Voloch's answer: the cubics through a given point form a hyperplane, and
there are infinitely many of these; and the cubics congruent modulo 8 to `x^3 + 2y^3 + 4z^3`, Bjorn
Poonen's example, have no rational point and are already Zariski dense.
-/

namespace OMA.S_mo_11349_c2

open MvPolynomial

/-- `F` is the equation of a plane cubic curve over `ℚ`. -/
def IsPlaneCubic (F : MvPolynomial (Fin 3) ℚ) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous 3

/-- The curve `F = 0` in the projective plane has a rational point. -/
def HasRationalPoint (F : MvPolynomial (Fin 3) ℚ) : Prop :=
  ∃ v : Fin 3 → ℚ, v ≠ 0 ∧ eval v F = 0

/-- The exponents of the ten monomials of degree 3 in three variables. -/
abbrev CubicExponent : Type := {e : Fin 3 →₀ ℕ // e.degree = 3}

/-- The vector of the ten coefficients of `F`, seen in the field `K`. -/
noncomputable def coeffVector (K : Type) [Field K] [Algebra ℚ K] (F : MvPolynomial (Fin 3) ℚ) :
    CubicExponent → K :=
  fun e => algebraMap ℚ K (F.coeff e.1)

/-- A set `S` of plane cubics is Zariski dense in `P^9`: a homogeneous polynomial over `K` in the ten
coefficients that vanishes at every member of `S` is the zero polynomial. -/
def ZariskiDense (K : Type) [Field K] [Algebra ℚ K] (S : Set (MvPolynomial (Fin 3) ℚ)) : Prop :=
  ∀ (d : ℕ) (G : MvPolynomial CubicExponent K), G.IsHomogeneous d →
    (∀ F ∈ S, eval (coeffVector K F) G = 0) → G = 0

theorem main : ∀ (K : Type) [Field K] [Algebra ℚ K],
    ZariskiDense K {F | IsPlaneCubic F ∧ ¬ HasRationalPoint F} ∧
      ZariskiDense K {F | IsPlaneCubic F ∧ HasRationalPoint F} := by
  sorry

end OMA.S_mo_11349_c2
