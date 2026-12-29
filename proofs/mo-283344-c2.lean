import OMAStatements.S_mo_283344_c2

/-!
Counterexample in `ℝ³`, first coordinate always `1`, labels `0, 0, 1, 1`.
Old data: `(1,-1,0), (1,1,0), (1,-1,1), (1,1,1)`. The label is the third coordinate, so `ε = 0`.
New data: `(1,-1,0), (1,1,0), (1,4,-1), (1,4,1)`. A linear form that vanishes on the first two points
vanishes at `(1,4,0)`, the midpoint of the last two, so no exact fit exists and `ε' ≠ 0`.
-/

namespace OMA.P_mo_283344_c2
open OMA.S_mo_283344_c2 Matrix

noncomputable def u : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, -1, 0], !₂[1, 1, 0], !₂[1, -1, 1], !₂[1, 1, 1]]
noncomputable def v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, -1, 0], !₂[1, 1, 0], !₂[1, 4, -1], !₂[1, 4, 1]]
def l : Fin 4 → ℝ := ![0, 0, 1, 1]

lemma unit_u : IsUnit ((design u)ᵀ * design u) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_four, design, u]
  norm_num

lemma unit_v : IsUnit ((design v)ᵀ * design v) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_four, design, v]
  norm_num

lemma ne_of_coord {x y : EuclideanSpace ℝ (Fin 3)} (j : Fin 3) (h : x j ≠ y j) : x ≠ y :=
  fun e => h (by rw [e])

lemma adm_u : Admissible 0 1 u l := by
  refine ⟨by norm_num, ?_, ⟨0, 1, rfl, rfl, ne_of_coord 1 ?_⟩, ⟨2, 3, rfl, rfl, ne_of_coord 1 ?_⟩,
    unit_u⟩
  · intro i; fin_cases i <;> simp [l]
  · simp [u]; norm_num
  · simp [u]; norm_num

lemma adm_v : Admissible 0 1 v l := by
  refine ⟨by norm_num, ?_, ⟨0, 1, rfl, rfl, ne_of_coord 1 ?_⟩, ⟨2, 3, rfl, rfl, ne_of_coord 2 ?_⟩,
    unit_v⟩
  · intro i; fin_cases i <;> simp [l]
  · simp [v]; norm_num
  · simp [v]; norm_num

lemma dist_uv (i j k : Fin 4) (h : l i = l j) (h' : l j ≠ l k) :
    ‖u i - u j‖ = ‖v i - v j‖ ∧ ‖u i - u k‖ < ‖v i - v k‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  constructor
  · congr 1
    fin_cases i <;> fin_cases j <;> simp [l, u, v] at h ⊢
  · apply Real.sqrt_lt_sqrt (by positivity)
    fin_cases i <;> fin_cases j <;> simp [l] at h <;> fin_cases k <;> simp [l] at h' <;>
      simp [u, v] <;> norm_num

lemma res_u : residual u l = 0 := by
  have e : l = design u *ᵥ ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [l, u, design, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have c : coeff u l = ![0, 0, 1] := by
    unfold coeff
    conv_lhs => rw [e]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 unit_u), Matrix.one_mulVec]
  unfold OMA.S_mo_283344_c2.residual
  rw [c, ← e, sub_self]; rfl

lemma res_v : residual v l ≠ 0 := by
  intro h
  have g : ∀ i, (design v *ᵥ coeff v l) i - l i = 0 := fun i => congrArg (fun w => w i) h
  generalize coeff v l = b at g
  have h0 := g 0
  have h1 := g 1
  have h2 := g 2
  have h3 := g 3
  simp [l, v, design, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3
  linarith

end OMA.P_mo_283344_c2

open OMA.P_mo_283344_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_283344_c2.main := by
  have pos := norm_pos_iff.2 res_v
  constructor
  · intro H
    have := H 4 3 0 1 u v l adm_u adm_v dist_uv
    rw [res_u, norm_zero] at this
    linarith
  · intro H
    have := H 4 3 0 1 u v l adm_u adm_v
      (fun i j k h h' => ⟨(dist_uv i j k h h').1, (dist_uv i j k h h').2.le⟩)
    rw [res_u, norm_zero] at this
    linarith
