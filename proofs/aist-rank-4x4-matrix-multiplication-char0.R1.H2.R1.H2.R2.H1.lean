import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R2
-- Credit: @MonMothma1ABY
-- Source: https://arxiv.org/abs/2603.18699

open Matrix Polynomial
theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R1_H2_R2.H1 := by
  classical
  intro J K _ _ _ _ M s hin hcol Q hs ht he
  have eq : M = Matrix.fromBlocks (Matrix.diagonal s) (M.submatrix Sum.inl Sum.inr) 0 Q := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases e : i = j
        · subst j; simpa using (hcol (Sum.inl i) i)
        · simpa [Matrix.diagonal_apply, e, Ne.symm e] using (hcol (Sum.inl i) j)
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => simpa using hcol (Sum.inr i) j
      | inr j => rfl
  rw [eq, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_diagonal]
  have sp : (∏ j, (X - C (s j))).Splits := by
    exact Polynomial.Splits.prod (fun j _ => (Polynomial.Splits.X_sub_C (s j)))
  have se : (∏ j, (X - C (s j))).Separable :=
    Polynomial.separable_prod_X_sub_C_iff.mpr hin
  have cop : IsCoprime (∏ j, (X - C (s j))) Q.charpoly := by
    apply IsCoprime.prod_left
    intro j hj
    exact (Polynomial.irreducible_X_sub_C (s j)).coprime_iff_not_dvd.mpr
      (fun hd => he j ((Polynomial.dvd_iff_isRoot).mp hd))
  exact ⟨sp.mul hs, se.mul ht cop⟩
