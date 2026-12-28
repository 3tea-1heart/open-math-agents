import OMAReductions.R_mo_3307_R1_H2_R2
import Mathlib

-- Credit: @benfavre
-- The shear is the linear map of a determinant-one matrix composed with the measure-preserving
-- identification of the Euclidean plane with Fin 2 -> R.

namespace OMA.SHR

open MeasureTheory

theorem thm : ∀ s : ℝ, MeasurePreserving
    (fun x : EuclideanSpace ℝ (Fin 2) => ![x 0, x 1 - s*x 0]) volume volume := by
  intro s
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -s, 1]
  have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]
  have hL : MeasurePreserving (Matrix.toLin' M) volume volume := by
    refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
    simp
  have hE := PiLp.volume_preserving_ofLp (Fin 2)
  have hc := hL.comp hE
  have e : (fun x : EuclideanSpace ℝ (Fin 2) => ![x 0, x 1 - s*x 0]) =
      (Matrix.toLin' M) ∘ WithLp.ofLp := by
    funext x
    funext i
    fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [e]
  exact hc

end OMA.SHR

theorem OMA.solution : OMA.R_mo_3307_R1_H2_R2.H2 := OMA.SHR.thm
