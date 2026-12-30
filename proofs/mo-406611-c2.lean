import OMAStatements.S_mo_406611_c2

namespace OMA.P_mo_406611_c2

open Matrix

/-- The undirected 6-cycle on `0, ..., 5`, every edge taken in both directions: `X i j = 1` if `i` is even and `j`
is one of its two neighbours, `X i j = 1/2` if `i` is odd and `j` is one of its two neighbours, and `X i j = 0`
otherwise. -/
noncomputable def X : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 1, 0, 0, 0, 1;
     1/2, 0, 1/2, 0, 0, 0;
     0, 1, 0, 1, 0, 0;
     0, 0, 1/2, 0, 1/2, 0;
     0, 0, 0, 1, 0, 1;
     1/2, 0, 0, 0, 1/2, 0]

/-- The inverse of `1 - X`. -/
noncomputable def Y : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, -1, -2, -1, 0;
     0, 1, 0, -1, -1, -1;
     -1, 0, 1, 0, -1, -2;
     -1, -1, 0, 1, 0, -1;
     -1, -2, -1, 0, 1, 0;
     0, -1, -1, -1, 0, 1]

lemma mul_eq : (1 - X) * Y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply] <;> norm_num

lemma nonneg : ∀ i j, 0 ≤ X i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [X]

lemma diag : ∀ i, X i i = 0 := by
  intro i
  fin_cases i <;> simp [X]

lemma had : Matrix.hadamard Yᵀ X = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Y]

end OMA.P_mo_406611_c2

open OMA.P_mo_406611_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406611_c2.main) := by
  intro h
  have hu : IsUnit (1 - X) := IsUnit.of_mul_eq_one _ mul_eq
  have h1 := (h 6 X nonneg diag hu).1 (by rw [Matrix.inv_eq_right_inv mul_eq]; exact had)
  refine h1 0 (Relation.TransGen.tail (b := 1) (Relation.TransGen.single ?_) ?_) <;> simp [X]
