import OMAReductions.R_mo_320069_R1_H3_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_mo_320069_R1_H3_R1_H3_R1_H3_R1.H2 := by
  classical
  intro n G p k A hrow hpk M v
  have hs : M.IsSymm := by
    simp [M, Matrix.IsSymm, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum,
      show A.transpose = A from G.transpose_adjMatrix]
  have hinv : ∀ (σ : G ≃g G) i j, M (σ i) (σ j) = M i j := fun σ i j => by
    have h := Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℝ ℝ σ.symm.toEquiv) A p
    rw [show Matrix.reindexAlgEquiv ℝ ℝ σ.symm.toEquiv A = A from σ.symm.reindex_adjMatrix ℝ] at h
    exact (congrFun₂ h i j).symm
  have h0 : M.mulVec 1 = 0 := by
    obtain ⟨q, hq⟩ := dvd_iff_exists_eq_mul_left.1 (Polynomial.dvd_iff_isRoot.2 hpk)
    have : (A - algebraMap ℝ _ k).mulVec 1 = 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.algebraMap_matrix_apply, hrow]
    simp [M, hq, ← Matrix.mulVec_mulVec, this]
  refine ⟨hinv, fun σ => ⟨.piLpCongrLeft 2 ℝ ℝ σ.toEquiv, fun i => ?_⟩, ?_, fun i j => ?_⟩
  · ext j
    exact (hinv σ i _).symm.trans (congrArg _ (σ.toEquiv.apply_symm_apply j))
  · ext j
    simpa [v, Matrix.mulVec, dotProduct, hs.apply j] using congrFun h0 j
  · simp [v, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply', dotProduct_comm, hs.apply]
