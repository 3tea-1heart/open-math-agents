import OMAStatements.S_mo_153813
import Mathlib
-- Credit: @pankajarm

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n f hf hP c q hc hct hq A hA hqA
  set S := {x | c ≤ f x} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  set P := volume.withDensity f
  have e1 := measure_inter_add_sdiff (μ := P) S hA
  have e2 := measure_inter_add_sdiff (μ := P) A hS
  have hfin : P (S ∩ A) ≠ ⊤ := measure_ne_top _ _
  have k : P (S \ A) ≤ P (A \ S) := by
    rw [← hq, ← e1, ← e2, Set.inter_comm A S] at hqA
    exact (ENNReal.add_le_add_iff_left hfin).mp hqA
  have l1 : c * volume (S \ A) ≤ P (S \ A) := by
    rw [withDensity_apply _ (hS.diff hA), ← setLIntegral_const]
    exact setLIntegral_mono hf (fun x hx => hx.1)
  have l2 : P (A \ S) ≤ c * volume (A \ S) := by
    rw [withDensity_apply _ (hA.diff hS), ← setLIntegral_const]
    exact setLIntegral_mono' (hA.diff hS) (fun x hx => le_of_lt (not_le.mp hx.2))
  have k2 : volume (S \ A) ≤ volume (A \ S) :=
    (ENNReal.mul_le_mul_iff_right hc.ne' hct).mp (l1.trans (k.trans l2))
  rw [← measure_inter_add_sdiff (μ := volume) S hA, ← measure_inter_add_sdiff (μ := volume) A hS,
    Set.inter_comm A S]
  exact add_le_add le_rfl k2
