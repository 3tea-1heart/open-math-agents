import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharP.IntermediateField

/-!
# Extend the values of an infinitesimal variation

Step wp-hodge-conjecture.R2.H3.R1.H1.R1.H2. Credit: @William7743.

Map the polynomial ring into the square-zero extension, sending each
variable to the prescribed pair. The point of the proof is to use this
new polynomial algebra structure on the extension, not the scalar
structure coming via the field. Projection to the first coordinate
respects the new structure. Localizing at the polynomial fraction
field and adjoining an arbitrary transcendence basis proves formal
smoothness, so projection admits a section over the polynomial ring.
-/

namespace PolynomialVariations

open Algebra

lemma smooth_fields (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    FormallySmooth F K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis F K
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

lemma smooth_domain (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] :
    FormallySmooth R K := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  let : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  let : FormallySmooth (FractionRing R) K := smooth_fields _ _
  exact FormallySmooth.comp R (FractionRing R) K

open TrivSqZeroExt

lemma square_zero (K : Type) [Field K] (a b : TrivSqZeroExt K K)
    (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha,hb]

end PolynomialVariations

open PolynomialVariations

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro K σ _ _ x hx b
  let f : (MvPolynomial σ ℂ) →ₐ[ℂ] K := MvPolynomial.aeval x
  let t : σ → TrivSqZeroExt K K := fun i => (x i,b i)
  let g : MvPolynomial σ ℂ →ₐ[ℂ] TrivSqZeroExt K K := MvPolynomial.aeval t
  let p : (TrivSqZeroExt K K) →ₐ[ℂ] K := TrivSqZeroExt.fstHom ℂ K K
  have gx (i : σ) : g (MvPolynomial.X i) = t i := MvPolynomial.aeval_X (R := ℂ) t i
  have fx (i : σ) : f (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
  have h : p.comp g = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    rw [gx,fx]
    rfl
  let : Algebra (MvPolynomial σ ℂ) K := f.toAlgebra
  let : Algebra (MvPolynomial σ ℂ) (TrivSqZeroExt K K) := g.toAlgebra
  let : FaithfulSMul (MvPolynomial σ ℂ) K := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ ℂ) K).2 hx
  let : Algebra.FormallySmooth (MvPolynomial σ ℂ) K := smooth_domain (MvPolynomial σ ℂ) K
  let q : (TrivSqZeroExt K K) →ₐ[(MvPolynomial σ ℂ)] K :=
    { p.toRingHom with
      commutes' := fun r => DFunLike.congr_fun h r }
  have sur : Function.Surjective q := fun y => ⟨TrivSqZeroExt.inl y,rfl⟩
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (_root_.pow_two (RingHom.ker q.toRingHom)).trans ?_
    change _ = (⊥ : Ideal (TrivSqZeroExt K K))
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro a ha b' hb
    exact (Ideal.mem_bot).mpr (square_zero K a b' ha hb)
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (MvPolynomial σ ℂ) K) q sur nil
  have he (r : (MvPolynomial σ ℂ)) : e (f r) = g r := e.commutes r
  let D : K →ₐ[ℂ] (TrivSqZeroExt K K) :=
    { e.toRingHom with
      commutes' := fun c => by
        have eq := he (algebraMap ℂ (MvPolynomial σ ℂ) c)
        rw [f.commutes, g.commutes] at eq
        exact eq }
  refine ⟨D,?_,?_⟩
  · exact fun u => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (MvPolynomial σ ℂ) K) q sur nil u
  · intro i
    have v := he (MvPolynomial.X i)
    rw [fx, gx] at v
    exact congrArg TrivSqZeroExt.snd v
