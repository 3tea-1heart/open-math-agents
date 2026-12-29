import OMAReductions.R_oeis_a276656_R1_H2_R1

-- Step oeis-a276656.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a276656.R1.H2.R1
-- Credit: @AIandLabor

open OMA.S_oeis_a276656 Filter

theorem OMA.solution : OMA.R_oeis_a276656_R1_H2_R1.H1 := by
  intro a ha _
  refine Filter.Eventually.of_forall fun n => ?_
  have h1 : 0 ≤ nthZetaImag n := by
    unfold nthZetaImag
    apply Real.sInf_nonneg
    intro t ht
    exact ht.1.le
  have h2 : a * ((n : ℝ) / Real.log (n : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ha (div_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have h3 : 0 ≤ nthZetaImag n / (2 * Real.pi) := div_nonneg h1 (by positivity)
  linarith
