import OMAReductions.R_wp_bass_quillen_conjecture_R2_H2_R1
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Flat.Basic

/-!
# Proof of `wp-bass-quillen-conjecture.R2.H2.R1.H2`

Author: Xavier Butler (with AI research assistance)

Reflects the constant stalk rank `r` of an extended finite projective module
`P ≃ₗ[A[X₁,…,Xₙ]] (A[X₁,…,Xₙ] ⊗[A] M)` back to `M` along the zero section
`MvPolynomial.aeval 0 : A[X₁,…,Xₙ] →ₐ[A] A`.
-/

namespace OMA.BassQuillenR2H2R1H2

open OMA.S_wp_bass_quillen_conjecture
open OMA.R_wp_bass_quillen_conjecture_R2_H2_R1
open TensorProduct

private theorem main : OMA.R_wp_bass_quillen_conjecture_R2_H2_R1.H2 := by
  intro A _ _ n r _ P _ _ hP M _ _ hMfin hMproj ⟨e⟩ p
  have : Module.Finite A M := hMfin
  have : Module.Projective A M := hMproj
  let ev : MvPolynomial (Fin n) A →ₐ[A] A := MvPolynomial.aeval (fun _ : Fin n => (0 : A))
  let Q : PrimeSpectrum (MvPolynomial (Fin n) A) := p.comap ev.toRingHom
  have hQ : Q.comap (algebraMap A (MvPolynomial (Fin n) A)) = p := by
    ext x
    simp [Q, ev]
  calc
    Module.rankAtStalk M p
      = Module.rankAtStalk M (Q.comap (algebraMap A (MvPolynomial (Fin n) A))) := by
        rw [hQ]
    _ = Module.rankAtStalk (MvPolynomial (Fin n) A ⊗[A] M) Q :=
        (Module.rankAtStalk_baseChange (R := A) (M := M) (S := MvPolynomial (Fin n) A) Q).symm
    _ = Module.rankAtStalk P Q :=
        congrFun (Module.rankAtStalk_eq_of_equiv e.symm) Q
    _ = r := hP.2.2 Q

end OMA.BassQuillenR2H2R1H2

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R2_H2_R1.H2 :=
  OMA.BassQuillenR2H2R1H2.main
