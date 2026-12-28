import OMAReductions.R_mo_483282_R2_H2_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_483282
open OMA.R_mo_483282_R2_H2_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_mo_483282_R2_H2_R1.H1 := by
  intro F G J K hF hG hJ hK q raised tr p
  have a := (hF (p 1)).comp_hasFDerivAt_of_eq p (hasFDerivAt_apply (𝕜 := ℝ) 1 p) rfl
  have b := (hG (p 1)).comp_hasFDerivAt_of_eq p (hasFDerivAt_apply (𝕜 := ℝ) 1 p) rfl
  have c := (hJ (p 1)).comp_hasFDerivAt_of_eq p (hasFDerivAt_apply (𝕜 := ℝ) 1 p) rfl
  have e := (hK (p 1)).hasDerivAt.comp_hasFDerivAt_of_eq p (hasFDerivAt_apply (𝕜 := ℝ) 1 p) rfl
  have v := hasFDerivAt_apply (𝕜 := ℝ) 2 p
  have w := hasFDerivAt_apply (𝕜 := ℝ) 3 p
  have hu := v.mul b
  have hv := (((v.pow 2).mul w).mul e).mul_const (2⁻¹)
  have ht := (((v.pow 2).neg).mul c).mul_const (2⁻¹)
  have htp := (((v.pow 2).mul c).mul_const (2⁻¹)).fderiv
  change fderiv ℝ (fun y : Point 4 => (y 2)^2 * J (y 1) * 2⁻¹) p = _ at htp
  have ha : fderiv ℝ (fun y : Point 4 => F (y 1)) p = _ := a.fderiv
  have hgu : fderiv ℝ (fun y : Point 4 => y 2 * G (y 1)) p = _ := hu.fderiv
  have hkv := hv.fderiv
  change fderiv ℝ (fun y : Point 4 => (y 2)^2 * y 3 * K (y 1) * 2⁻¹) p = _ at hkv
  have hjt := ht.fderiv
  change fderiv ℝ (fun y : Point 4 => -(y 2)^2 * J (y 1) * 2⁻¹) p = _ at hjt
  have htr : tr = fun y => -(y 2)^2 * J (y 1) * 2⁻¹ := by
    funext y
    simp [tr, raised, q, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      div_eq_mul_inv]
  rw [← htr] at hjt
  constructor
  · simp [tr, raised, q, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  · intro j
    fin_cases j <;>
      simp only [raised, q, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.isValue, Fin.zero_eta, Fin.reduceFinMk, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two]
    all_goals
      simp [partialAt, div_eq_mul_inv, ha, hgu, hkv, hjt, htp, Pi.single_eq_of_ne] <;> ring
