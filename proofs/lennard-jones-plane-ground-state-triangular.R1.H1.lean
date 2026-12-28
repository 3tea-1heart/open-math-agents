import OMAReductions.R_lennard_jones_plane_ground_state_triangular_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_lennard_jones_plane_ground_state_triangular
open OMA.R_lennard_jones_plane_ground_state_triangular_R1

-- Compare the triangular norm with half the sup norm of the coordinates.
private theorem compare_length (a b : ℤ) :
    (1/2 : ℝ) * ‖(finTwoArrowEquiv ℤ).symm (a,b)‖ ≤ ‖triangular a b‖ := by
  have hs := triangular_sq a b
  have hn := norm_nonneg (triangular a b)
  have h : max |(a:ℝ)| |(b:ℝ)| ≤ 2 * ‖triangular a b‖ := by
    apply max_le
    · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      nlinarith [sq_nonneg ((a:ℝ) + 2*b),sq_nonneg (a:ℝ)]
    · rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
      nlinarith [sq_nonneg (2*(a:ℝ) + b),sq_nonneg (b:ℝ)]
  simp only [EisensteinSeries.norm_eq_max_natAbs, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  linarith

theorem OMA.solution : OMA.R_lennard_jones_plane_ground_state_triangular_R1.H1 := by
  intro s hs
  have lattice := (EisensteinSeries.summable_one_div_norm_rpow hs).comp_injective
    (finTwoArrowEquiv ℤ).symm.injective
  refine Summable.of_nonneg_of_le ?_ ?_ (lattice.mul_left ((1/2 : ℝ) ^ (-s)))
  · intro z
    split <;> positivity
  · rintro ⟨a,b⟩
    simp only [Function.comp_apply]
    split
    · positivity
    next h =>
      have nz : (finTwoArrowEquiv ℤ).symm (a,b) ≠ 0 := by
        intro he
        exact h ((finTwoArrowEquiv ℤ).symm.injective
          (he.trans (show 0 = (finTwoArrowEquiv ℤ).symm 0 by funext j; fin_cases j <;> rfl)))
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (norm_nonneg _)]
      exact Real.rpow_le_rpow_of_nonpos
        (mul_pos (by norm_num) (norm_pos_iff.mpr nz)) (compare_length a b) (by linarith)
