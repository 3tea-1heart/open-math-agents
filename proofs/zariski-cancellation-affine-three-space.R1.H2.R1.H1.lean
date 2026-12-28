import OMAReductions.R_zariski_cancellation_affine_three_space_R1_H2_R1
import Mathlib

-- Step zariski-cancellation-affine-three-space.R1.H2.R1.H1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_zariski_cancellation_affine_three_space_R1_H2_R1.H1 := by
  intro A _ _ hfin ⟨e⟩ _ _
  exfalso
  have hnt_poly : Nontrivial (Polynomial A) := e.symm.injective.nontrivial
  haveI : Nontrivial A := by
    obtain ⟨p, q, hpq⟩ := hnt_poly
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hpq (Subsingleton.elim p q)
  have hinj : Function.Injective (algebraMap ℂ A) := (algebraMap ℂ A).injective
  haveI : Finite ℂ := Finite.of_injective (algebraMap ℂ A) hinj
  exact not_finite ℂ
