import OMAReductions.R_mo_255634_R1_H2_R1
import Mathlib

open OMA.S_mo_255634

theorem OMA.solution : OMA.R_mo_255634_R1_H2_R1.H1 := by
  intro p hp X _ _ _ hsub
  haveI := hsub
  refine ⟨1, by norm_num, ?_⟩
  intro T _ x _ ε hε
  refine ⟨Finsupp.single 0 1, ?_, ?_⟩
  · have hnorm : ellPNorm p (Finsupp.single 0 (1 : ℝ)) = 1 := by
      unfold ellPNorm
      rw [Finsupp.sum_single_index (by rw [abs_zero, Real.zero_rpow (by linarith)]),
        abs_one, Real.one_rpow, Real.one_rpow]
    rw [hnorm, mul_one, Subsingleton.elim ((Finsupp.single 0 (1 : ℝ)).sum fun n c => c • T (x n)) 0,
      norm_zero]
    exact hε
  · have hnorm : ellPNorm p (Finsupp.single 0 (1 : ℝ)) = 1 := by
      unfold ellPNorm
      rw [Finsupp.sum_single_index (by rw [abs_zero, Real.zero_rpow (by linarith)]),
        abs_one, Real.one_rpow, Real.one_rpow]
    rw [hnorm, mul_one, Subsingleton.elim ((Finsupp.single 0 (1 : ℝ)).sum fun n c => c • x n) 0,
      norm_zero]
    norm_num
