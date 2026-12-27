import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1

-- Credit: @seionwon with Gemini Neon for the splitting-field argument, PR #377984.
-- Credit: @bigdegenenergy for the reduction.
-- Source: https://mathoverflow.net/questions/500472

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro F _ f d g h q _ _ sep deg sol dv cop
  obtain ⟨t, ht⟩ := (SplittingField.splits q).exists_eval_eq_zero
    (by rw [degree_map]; exact degree_ne_of_natDegree_ne deg.ne')
  have root : aeval t q = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  refine ⟨q.SplittingField, inferInstance, inferInstance, inferInstance,
    IsGalois.of_separable_splitting_field sep, sol, aeval t g, aeval t h, ?_, ?_⟩
  · rw [aeval_algHom_apply]
    exact (cop.map (aeval t).toRingHom).ne_zero_or_ne_zero.resolve_left (not_not.mpr root)
  · have h0 := map_dvd (aeval t).toRingHom dv
    rw [show (aeval t).toRingHom q = 0 from root, zero_dvd_iff, hom_eval₂] at h0
    rw [aeval_algHom]
    exact h0
