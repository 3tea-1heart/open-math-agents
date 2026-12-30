import OMAReductions.R_mo_364707_R1_H2_R1_H2_R1

-- Step mo-364707.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-364707.R1.H2.R1.H2.R1
-- Credit: @theoppositeface
-- H1 := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
--   (p q : ℕ) (v : Fin p → V) (w : Fin q → V),
--   simpleNorm (Fin.append v w) ≤ simpleNorm v * simpleNorm w

open scoped BigOperators Matrix RealInnerProductSpace

namespace OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1

private noncomputable def gram {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (u : Fin n → V) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => inner ℝ (u i) (u j)

private lemma gram_posSemidef {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (u : Fin n → V) : (gram u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [gram, real_inner_comm]
  · intro x
    have hsum : star x ⬝ᵥ (gram u).mulVec x = ‖∑ i : Fin n, x i • u i‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp [dotProduct, Matrix.mulVec, gram, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Finset.mul_sum, mul_left_comm, mul_comm]
    rw [hsum]
    positivity

private lemma det_one_add_ge_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) :
    1 ≤ (1 + C).det := by
  let U : Matrix (Fin n) (Fin n) ℝ := hC.isHermitian.eigenvectorUnitary
  have hU_mul : star U * U = 1 := by
    simp [U]
  have hU_det : (star U).det * U.det = 1 := by
    rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
  have hdiag : star U * C * U = Matrix.diagonal hC.isHermitian.eigenvalues := by
    have hspec := hC.isHermitian.spectral_theorem
    have hspec' : C = U * Matrix.diagonal hC.isHermitian.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hspec
    calc star U * C * U
        = star U * (U * Matrix.diagonal hC.isHermitian.eigenvalues * star U) * U :=
          congrArg (fun X => star U * X * U) hspec'
      _ = (star U * U) * Matrix.diagonal hC.isHermitian.eigenvalues * (star U * U) := by
          simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hC.isHermitian.eigenvalues := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  have hconj : star U * (1 + C) * U = Matrix.diagonal (fun i => 1 + hC.isHermitian.eigenvalues i) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul, hdiag]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have hdet : (1 + C).det = ∏ i : Fin n, (1 + hC.isHermitian.eigenvalues i) := by
    have h1 : (star U * (1 + C) * U).det = (1 + C).det := by
      rw [Matrix.det_mul, Matrix.det_mul]
      calc (star U).det * (1 + C).det * U.det
          = ((star U).det * U.det) * (1 + C).det := by ring
        _ = (1 + C).det := by rw [hU_det, one_mul]
    rw [← h1, hconj, Matrix.det_diagonal]
  rw [hdet]
  exact Finset.one_le_prod fun i _ => by linarith [hC.eigenvalues_nonneg i]

private lemma posSemidef_det_le_det_add {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : A.det ≤ (A + B).det := by
  by_cases hdet0 : A.det = 0
  · rw [hdet0]
    exact (hA.add hB).det_nonneg
  · have hdet_pos : 0 < A.det := lt_of_le_of_ne hA.det_nonneg (Ne.symm hdet0)
    let U : Matrix (Fin n) (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary
    have hU_mul : star U * U = 1 := by
      simp [U]
    have hU_det : (star U).det * U.det = 1 := by
      rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
    have hAdiag : star U * A * U = Matrix.diagonal hA.isHermitian.eigenvalues := by
      have hspec := hA.isHermitian.spectral_theorem
      have hspec' : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hspec
      calc star U * A * U
          = star U * (U * Matrix.diagonal hA.isHermitian.eigenvalues * star U) * U :=
            congrArg (fun X => star U * X * U) hspec'
        _ = (star U * U) * Matrix.diagonal hA.isHermitian.eigenvalues * (star U * U) := by
            simp [Matrix.mul_assoc]
        _ = Matrix.diagonal hA.isHermitian.eigenvalues := by
            rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have heig_pos : ∀ i : Fin n, 0 < hA.isHermitian.eigenvalues i := by
      intro i
      have hge := hA.eigenvalues_nonneg i
      refine lt_of_le_of_ne hge ?_
      intro h0
      have hdet_eq : A.det = ∏ j : Fin n, hA.isHermitian.eigenvalues j := by
        simpa using hA.isHermitian.det_eq_prod_eigenvalues
      rw [hdet_eq] at hdet0
      exact hdet0 (Finset.prod_eq_zero (Finset.mem_univ i) h0.symm)
    let d : Fin n → ℝ := fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
    have hD_star : star D = D := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D, Matrix.star_apply]
      · simp [D, Matrix.star_apply, Matrix.diagonal, hij, Ne.symm hij]
    let M : Matrix (Fin n) (Fin n) ℝ := U * D
    have hM_star : star M = D * star U := by
      simp [M, star_mul, hD_star]
    have hMA : star M * A * M = 1 := by
      calc star M * A * M
          = D * (star U * A * U) * D := by simp [M, hM_star, Matrix.mul_assoc]
        _ = D * Matrix.diagonal hA.isHermitian.eigenvalues * D := by rw [hAdiag]
        _ = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos := heig_pos i
              simp [D, d, Matrix.mul_diagonal]
              field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
              exact (Real.sq_sqrt (le_of_lt hpos)).symm
            · simp [D, Matrix.mul_diagonal, hij]
    have hMB_psd : (star M * B * M).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose] using hB.conjTranspose_mul_mul_same M
    have h1C : 1 ≤ (1 + star M * B * M).det := det_one_add_ge_one hMB_psd
    have hM_add : star M * (A + B) * M = 1 + star M * B * M := by
      rw [Matrix.mul_add, Matrix.add_mul, hMA]
    have hdetD_sq : D.det * D.det = (A.det)⁻¹ := by
      rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      have hdet_eq : A.det = ∏ j : Fin n, hA.isHermitian.eigenvalues j := by
        simpa using hA.isHermitian.det_eq_prod_eigenvalues
      rw [hdet_eq, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hpos := heig_pos i
      simp only [d]
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hpos)]
    have hdetM : (star M * (A + B) * M).det = (A.det)⁻¹ * (A + B).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hM_star, Matrix.det_mul, Matrix.det_mul]
      calc D.det * (star U).det * (A + B).det * (U.det * D.det)
          = (D.det * D.det) * ((star U).det * U.det) * (A + B).det := by ring
        _ = (A.det)⁻¹ * (A + B).det := by rw [hdetD_sq, hU_det, mul_one]
    rw [← hM_add, hdetM] at h1C
    have := mul_le_mul_of_nonneg_left h1C (le_of_lt hdet_pos)
    simpa [mul_inv_cancel_left₀ hdet0] using this

private lemma det_gram_append_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (p q : ℕ) (v : Fin p → V) (w : Fin q → V) :
    (gram (Fin.append v w)).det ≤ (gram v).det * (gram w).det := by
  classical
  let U : Submodule ℝ V := Submodule.span ℝ (Set.range v)
  let wPar : Fin q → V := fun j => U.starProjection (w j)
  let wPerp : Fin q → V := fun j => w j - wPar j
  have hwPar_mem : ∀ j : Fin q, wPar j ∈ U := fun j => Submodule.starProjection_apply_mem U (w j)
  have hwPerp_mem : ∀ j : Fin q, wPerp j ∈ Uᗮ := fun j => by
    simp [wPerp, wPar, Submodule.sub_starProjection_mem_orthogonal]
  have hcomb : ∀ j : Fin q, ∃ c : Fin p → ℝ, ∑ i : Fin p, c i • v i = wPar j := by
    intro j
    have hmem := hwPar_mem j
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    exact hmem
  choose C hC using hcomb
  let Lsum : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
    Matrix.fromBlocks 1 0 (-Matrix.of C) 1
  let e : Fin p ⊕ Fin q ≃ Fin (p + q) := finSumFinEquiv
  let L : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := Matrix.reindex e e Lsum
  have hL_det : L.det = 1 := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hL_vec : ∀ a : Fin (p + q),
      Fin.append v wPerp a = ∑ b : Fin (p + q), L a b • Fin.append v w b := by
    intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← Equiv.sum_comp e]
    simp only [L, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Lsum]
    cases x with
    | inl i =>
      rw [Fintype.sum_sum_type]
      simp [e, finSumFinEquiv_apply_left, Fin.append_left,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
    | inr j =>
      rw [Fintype.sum_sum_type]
      simp only [e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_smul, Finset.sum_neg_distrib]
      rw [hC j]
      simp [wPerp, sub_eq_neg_add]
  have hgram_eq : gram (Fin.append v wPerp) = L * gram (Fin.append v w) * Lᵀ := by
    ext a b
    simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hL_vec a, hL_vec b, sum_inner]
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdet1 : (gram (Fin.append v w)).det = (gram (Fin.append v wPerp)).det := by
    rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
  have hblock : Matrix.reindex e.symm e.symm (gram (Fin.append v wPerp)) =
      Matrix.fromBlocks (gram v) 0 0 (gram wPerp) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        simp [gram, e, finSumFinEquiv_apply_left, Fin.append_left]
      | inr j =>
        have hv : v i ∈ U := Submodule.subset_span ⟨i, rfl⟩
        have h0 : inner ℝ (v i) (wPerp j) = 0 :=
          Submodule.inner_right_of_mem_orthogonal hv (hwPerp_mem j)
        simp [gram, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right, h0]
    | inr j =>
      cases y with
      | inl i =>
        have hv : v i ∈ U := Submodule.subset_span ⟨i, rfl⟩
        have h0 : inner ℝ (wPerp j) (v i) = 0 :=
          Submodule.inner_left_of_mem_orthogonal hv (hwPerp_mem j)
        simp [gram, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right, h0]
      | inr j' =>
        simp [gram, e, finSumFinEquiv_apply_right, Fin.append_right]
  have hdet2 : (gram (Fin.append v wPerp)).det = (gram v).det * (gram wPerp).det := by
    rw [← Matrix.det_reindex_self e.symm (gram (Fin.append v wPerp)), hblock,
      Matrix.det_fromBlocks_zero₁₂]
  have hgram_w : gram w = gram wPerp + gram wPar := by
    ext j₁ j₂
    have hsplit₁ : w j₁ = wPerp j₁ + wPar j₁ := by simp [wPerp]
    have hsplit₂ : w j₂ = wPerp j₂ + wPar j₂ := by simp [wPerp]
    have h12 : inner ℝ (wPerp j₁) (wPar j₂) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hwPar_mem j₂) (hwPerp_mem j₁)
    have h21 : inner ℝ (wPar j₁) (wPerp j₂) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hwPar_mem j₁) (hwPerp_mem j₂)
    simp only [gram, Matrix.add_apply, Matrix.of_apply]
    conv_lhs => rw [hsplit₁, hsplit₂]
    rw [inner_add_left, inner_add_right, inner_add_right, h12, h21]
    ring
  have hdet3 : (gram wPerp).det ≤ (gram w).det := by
    rw [hgram_w]
    exact posSemidef_det_le_det_add (gram_posSemidef wPerp) (gram_posSemidef wPar)
  rw [hdet1, hdet2]
  exact mul_le_mul_of_nonneg_left hdet3 (gram_posSemidef v).det_nonneg

end OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_364707_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ _ p q v w
  change Real.sqrt (OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1.gram (Fin.append v w)).det ≤
    Real.sqrt (OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1.gram v).det *
      Real.sqrt (OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1.gram w).det
  rw [← Real.sqrt_mul (OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1.gram_posSemidef v).det_nonneg]
  exact Real.sqrt_le_sqrt (OMA.Proof_mo_364707_R1_H2_R1_H2_R1_H1.det_gram_append_le p q v w)
