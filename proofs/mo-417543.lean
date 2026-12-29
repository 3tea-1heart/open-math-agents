import OMAStatements.S_mo_417543
import Mathlib
open OMA.S_mo_417543

theorem OMA.solution : type_of% @OMA.S_mo_417543.main := by
  intro n F x hF hne
  let g := fun y => ‖gradient F y‖
  let ν := fun y => (g y)⁻¹ • gradient F y
  change divField (fun y => (g y ^ 2)⁻¹ • gradient F y) x =
    divField ν x / g x - fderiv ℝ g x (ν x) / g x ^ 2
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.mpr hne
  have hg : DifferentiableAt ℝ g x := hF.norm ℝ hne
  have hi : DifferentiableAt ℝ (fun y => (g y)⁻¹) x := hg.inv hg0
  have hn : DifferentiableAt ℝ ν x := hi.smul hF
  have heq : (fun y => (g y ^ 2)⁻¹ • gradient F y) =
      (fun y => (g y)⁻¹ • ν y) := by
    funext y
    simp [ν, pow_two, mul_inv_rev, smul_smul]
  rw [heq]
  unfold divField
  have hd := hi.hasFDerivAt.smul hn.hasFDerivAt
  change HasFDerivAt (fun y => (g y)⁻¹ • ν y) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  have hh := ((hasDerivAt_id (g x)).inv hg0).comp_hasFDerivAt x hg.hasFDerivAt
  change HasFDerivAt (fun y => (g y)⁻¹) _ x at hh
  rw [hh.fderiv]
  simp [LinearMap.trace_smulRight]
  <;> ring
