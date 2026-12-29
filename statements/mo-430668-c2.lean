-- corrects: mo-430668
import Mathlib

/-!
# Is this blow-up a line bundle over the projective line

Source: https://mathoverflow.net/questions/430668
Credit: @yhay81

Let `R = ℂ[a,b,c,d]/(ac-b²,bd-c²,ad-bc)` and `I = (a,d)`. The source asks whether the blow-up of
`Spec R` along `I` is a line bundle over the projective line over `ℂ`, and why. The answer stated
here is no: no morphism from the blow-up to `ℙ¹` (over `Spec ℂ` or not) makes it a line bundle. The
reason is stated as well: the blow-up is not a normal scheme, whereas a line bundle over `ℙ¹` is.

The former edition stated identities between the coordinates; the blow-up, the projective line and
line bundles did not occur in it. The source also wonders whether the regularity of the sequence
`a,d` and the symmetric algebra of `I` help with the question; this is not treated.

Conventions. The blow-up is `Proj` of the Rees algebra `⨁ Iⁿ`, realised inside `R[T]` with the
grading by powers of `T`; the projective line is `Proj ℂ[x₀,x₁]`. A line bundle `p : L ⟶ S` is meant
geometrically: over the members `U i` of an open cover of `S` there are fibre coordinates `t i`
which identify `p⁻¹(U i)` with the affine line over `U i`, and over `U i ∩ U j` the coordinate
`t j` is a function on the base times `t i`. A scheme is normal if all its local rings are
integrally closed domains.

In the comments under the question Sasha suggested to check smoothness in affine charts. The proof
looks at the chart where `a` generates `I`: there `b³ = a³ · (d/a)`, but `a` does not divide `b`.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_430668_c2

/-- The degree `n` part `Iⁿ Tⁿ` of the Rees algebra `⨁ Iⁿ Tⁿ ⊆ R[T]`. -/
noncomputable def reesGrading {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) : Submodule R (reesAlgebra I) :=
  (LinearMap.range (Polynomial.monomial n)).comap (reesAlgebra I).val.toLinearMap

/-- The Rees algebra is graded by the powers of `T`. -/
noncomputable instance {R : Type} [CommRing R] (I : Ideal R) : GradedRing (reesGrading I) where
  one_mem := ⟨1, rfl⟩
  mul_mem := by
    rintro m n f g ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r * s, by
      rw [← Polynomial.monomial_mul_monomial, hr, hs]; rfl⟩
  decompose' f := ∑ n ∈ (f : Polynomial R).support, DirectSum.of (fun n => reesGrading I n) n
    ⟨⟨Polynomial.monomial n ((f : Polynomial R).coeff n),
      reesAlgebra.monomial_mem.mpr ((mem_reesAlgebra_iff I _).mp f.2 n)⟩, _, rfl⟩
  left_inv f := by
    apply Subtype.ext
    simp only [map_sum, DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
    exact (Polynomial.as_sum_support _).symm
  right_inv x := by
    have key : ∀ (y : DirectSum ℕ fun n => reesGrading I n) (n : ℕ),
        ((DirectSum.coeAddMonoidHom _ y : reesAlgebra I) : Polynomial R).coeff n =
          ((y n : reesAlgebra I) : Polynomial R).coeff n := by
      intro y n
      induction y using DirectSum.induction_on with
      | zero => simp
      | of i z =>
        obtain ⟨z, r, hr⟩ := z
        have hr' : (z : Polynomial R) = Polynomial.monomial i r := hr.symm
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases h : i = n
        · subst h; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
          simp [hr', Polynomial.coeff_monomial, h]
      | add y z hy hz => simp [hy, hz]
    refine DFinsupp.ext fun n => Subtype.ext (Subtype.ext (Polynomial.ext fun m => ?_))
    by_cases h : m = n
    · subst h
      rw [← key, ← key]
      simp only [map_sum, DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum]
      rw [← Polynomial.as_sum_support]
    · have h0 : ∀ z : reesGrading I n, ((z : reesAlgebra I) : Polynomial R).coeff m = 0 := by
        rintro ⟨z, r, hr⟩
        have hr' : (z : Polynomial R) = Polynomial.monomial n r := hr.symm
        simp [hr', Polynomial.coeff_monomial, Ne.symm h]
      rw [h0, h0]

/-- The blow-up of `Spec R` along the ideal `I`, that is `Proj (⨁ Iⁿ)`. -/
noncomputable def blowUp {R : Type} [CommRing R] (I : Ideal R) : Scheme :=
  Proj (reesGrading I)

/-- The polynomial ring `ℂ[x₀,x₁]` is graded by the total degree. -/
noncomputable instance : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) :=
  MvPolynomial.gradedAlgebra

/-- The projective line over the complex numbers. -/
noncomputable def P1 : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)

/-- `p : L ⟶ S` is (the total space of) a line bundle over `S`. -/
def IsLineBundle {L S : Scheme} (p : L ⟶ S) : Prop :=
  ∃ (ι : Type) (U : ι → S.Opens) (t : ∀ i, Γ(L, p ⁻¹ᵁ U i)),
    (⨆ i, U i) = ⊤ ∧
    (∀ i, IsIso (AffineSpace.homOfVector (n := Unit) (p ∣_ U i)
      (fun _ => (p ⁻¹ᵁ U i).topIso.inv (t i)))) ∧
    ∀ i j, ∃ g : Γ(S, U i ⊓ U j),
      L.presheaf.map (homOfLE (p.preimage_mono inf_le_right)).op (t j) =
        p.app (U i ⊓ U j) g *
          L.presheaf.map (homOfLE (p.preimage_mono inf_le_left)).op (t i)

/-- All local rings are integrally closed domains. -/
def IsNormal (X : Scheme) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

open MvPolynomial in
/-- The ring `ℂ[a,b,c,d]/(ac-b²,bd-c²,ad-bc)`. -/
abbrev R : Type :=
  MvPolynomial (Fin 4) ℂ ⧸ (Ideal.span {X 0 * X 2 - X 1 ^ 2, X 1 * X 3 - X 2 ^ 2,
    X 0 * X 3 - X 1 * X 2} : Ideal (MvPolynomial (Fin 4) ℂ))

/-- The ideal `(a,d)` of `R`. -/
noncomputable def I : Ideal R :=
  Ideal.span {Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.Quotient.mk _ (MvPolynomial.X 3)}

theorem main : ¬ IsNormal (blowUp I) ∧ ¬ ∃ p : blowUp I ⟶ P1, IsLineBundle p := by
  sorry

end OMA.S_mo_430668_c2
