import OMAReductions.R_wp_nakai_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step wp-nakai-conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_wp_nakai_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro A _ _ _ _ hfin hnt _ _ _ _ _ _
  exfalso
  haveI : Nontrivial A := hnt
  haveI : Finite ℂ := Finite.of_injective (algebraMap ℂ A) (algebraMap ℂ A).injective
  exact not_finite ℂ
