import OMAStatements.S_mo_512412

/-!
Disproof for mo-512412. Take the four skew-symmetric `6 × 6` matrices
`F₀ = e₀₁ + e₄₅`, `F₁ = e₀₁ + e₁₂`, `F₂ = e₀₃ + e₁₅ + e₂₄`, `F₃ = e₀₅ + e₁₃`
(`eₐᵦ = Eₐᵦ - Eᵦₐ`). Solving the linear equations `Aᵀ Fᵢ + Fᵢ A = Σⱼ Bᵢⱼ Fⱼ` shows that only
scalar `A`, `B` satisfy them, while `A = diag(1,1,1,-1,-1,-1)`, `B = diag(1,1,-1,-1)` is a
non-scalar solution of `Aᵀ Fᵢ A = Σⱼ Bᵢⱼ Fⱼ`.
-/

namespace OMA.P_mo_512412

open OMA.S_mo_512412

def F : Fin 4 → Mat 6 := ![
  !![0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0],
  !![0, 1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
  !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0;
     -1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, -1, 0, 0, 0, 0],
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0]]

set_option maxHeartbeats 4500000 in
theorem lie (A : Mat 6) (B : Mat 4)
    (h : ∀ i, A.transpose * F i + F i * A = mix B F i) :
    ∃ a b : ℂ, A = a • (1 : Mat 6) ∧ B = b • (1 : Mat 4) := by
  simp [← Matrix.ext_iff, Fin.forall_fin_succ, F, mix, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, Fin.sum_univ_succ] at h
  refine ⟨A 0 0, B 0 0, ?_⟩
  simp [← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.one_apply]
  grind only

end OMA.P_mo_512412

open OMA.S_mo_512412 OMA.P_mo_512412 in
theorem OMA.solution : type_of% @OMA.S_mo_512412.main := by
  intro H
  have hF0 : F ≠ 0 := by
    intro h
    have := congrFun (congrFun (congrFun h 0) 0) 1
    simp [F] at this
  have hskew : ∀ i, (F i).transpose = -(F i) := by
    intro i
    ext r c
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [F]
  set A0 : Mat 6 := Matrix.diagonal ![1, 1, 1, -1, -1, -1] with hA0
  set B0 : Mat 4 := Matrix.diagonal ![1, 1, -1, -1] with hB0
  have hdA : A0.det ≠ 0 := by
    simp [hA0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hdB : B0.det ≠ 0 := by
    simp [hB0, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hg : ∀ i, A0.transpose * F i * A0 = mix B0 F i := by
    intro i
    ext r c
    simp only [mix, hA0, hB0, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [F]
  obtain ⟨a, b, hA, -⟩ := H F hF0 hskew lie A0 B0 hdA hdB hg
  have h1 := congrFun (congrFun hA 0) 0
  have h2 := congrFun (congrFun hA 3) 3
  simp [hA0] at h1 h2
  rw [← h1] at h2
  norm_num at h2
