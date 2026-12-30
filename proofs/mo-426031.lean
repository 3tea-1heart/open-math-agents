import OMAStatements.S_mo_426031
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  have key := h 2 0 !![1, 1; -2, -1] !![1, 0; 0, -1] Fin.elim0 Fin.elim0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (linearIndependent_empty_type)
    (fun i => Fin.elim0 i)
    (by
      intro v
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
      constructor
      · intro hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        simp [OMA.S_mo_426031.linearPart, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.mul_apply, Matrix.sub_apply] at h0 h1
        ext k; fin_cases k <;> simp <;> linarith
      · rintro rfl; simp)
    (fun i => Fin.elim0 i)
  simp only at key
  have hd := key.2.1
  simp [Matrix.det_fin_two] at hd
  norm_num at hd
