import OMAReductions.R_mo_496227_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups MeasureTheory Set OMA.S_mo_496227 Real

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H3_R1.H2 := by
  intro k hk f x
  let a := (k : ℝ) / 2
  have shift (y : ℝ) : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) *
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re *
      exp (y * log t)) (Ioi 0) := by
    have h := ((CuspForm.isStrongFEPair hk f).hasMellin ((a + y : ℝ) : ℂ)).1
    change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (↑(a + y) - 1 : ℂ) •
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) (Ioi 0) at h
    refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp h.re
    intro t ht
    change 0 < t at ht
    change ((t : ℂ) ^ (↑(a + y) - 1 : ℂ) *
      f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re = _
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
      Complex.re_ofReal_mul, show a + y - 1 = a - 1 + y by ring,
      rpow_add ht, rpow_def_of_pos ht y, mul_comm (log t) y]
    ring
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mp
    (((shift x).add (shift (-x))).div_const 2)
  intro t _
  dsimp [a]
  rw [← cosh_abs (x * |log t|), abs_mul, abs_abs, ← abs_mul, cosh_abs, cosh_eq, neg_mul]
  ring
