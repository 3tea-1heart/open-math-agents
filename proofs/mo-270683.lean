import OMAStatements.S_mo_270683
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_270683.main := by
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only
    nlinarith
  · intro x hx
    refine ⟨by nlinarith, by linarith, by linarith [Real.sqrt_nonneg x]⟩
  · have h := (tendsto_const_nhds (x := a)).sub tendsto_inv_atTop_zero
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    field_simp
