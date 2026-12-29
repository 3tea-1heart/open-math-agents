import OMAStatements.S_mo_275818_c2

namespace OMA.P_mo_275818_c2

open Matrix Finset OMA.S_mo_275818_c2

variable {n : ℕ}

lemma row_sum_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n)
    (hneg : ∀ j, i ≠ j → A i j < 0) (h : ∑ j ∈ univ.erase i, |A i j| ≤ A i i) :
    0 ≤ ∑ j, A i j := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have : ∑ j ∈ univ.erase i, |A i j| = - ∑ j ∈ univ.erase i, A i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact abs_of_neg (hneg j (Finset.ne_of_mem_erase hj).symm)
  linarith

/-- The columns of the decomposition: `A vᵢ = σᵢ uᵢ`. -/
lemma mulVec_col {A U V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} (h : IsSVD A U V σ)
    (i : Fin n) : A *ᵥ V.col i = σ i • U.col i := by
  obtain ⟨hU, hV, -, hA⟩ := h
  have hV' : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV
  have h1 : A * V = U * diagonal σ := by
    rw [hA, Matrix.mul_assoc, hV', Matrix.mul_one]
  ext k
  have := congrFun (congrFun h1 k) i
  rw [Matrix.mul_diagonal] at this
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  rw [mul_comm, ← this]
  rfl

lemma positivity_clause {A U V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ}
    (hA : Admissible A) (hc : ∀ j, ∑ i ∈ univ.erase j, |A i j| ≤ A j j)
    (h : IsSVD A U V σ) (i : Fin n) (hi : 0 < σ i) : 0 < U.col i ⬝ᵥ V.col i := by
  obtain ⟨-, hd, hneg, hr⟩ := hA
  set v := V.col i with hv
  have hAv := mulVec_col h i
  have hr' : ∀ k, 0 ≤ ∑ j, A k j := fun k => row_sum_nonneg k (hneg k) (hr k)
  have hc' : ∀ k, 0 ≤ ∑ j, A j k := fun k =>
    row_sum_nonneg (A := Aᵀ) k (fun j hj => hneg j k hj.symm) (hc k)
  have key : 2 * (v ⬝ᵥ A *ᵥ v) = ∑ k, v k ^ 2 * ∑ j, A k j + ∑ k, v k ^ 2 * ∑ j, A j k
      + ∑ k, ∑ j, -(A k j) * (v k - v j) ^ 2 := by
    have e2 : ∑ k, v k ^ 2 * ∑ j, A j k = ∑ k, ∑ j, v j ^ 2 * A k j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [e2]
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have t1 : ∀ k ∈ (univ : Finset (Fin n)), 0 ≤ v k ^ 2 * ∑ j, A k j := fun k _ =>
    mul_nonneg (sq_nonneg _) (hr' k)
  have t2 : ∀ k ∈ (univ : Finset (Fin n)), 0 ≤ v k ^ 2 * ∑ j, A j k := fun k _ =>
    mul_nonneg (sq_nonneg _) (hc' k)
  have t3 : ∀ k j, 0 ≤ -(A k j) * (v k - v j) ^ 2 := by
    intro k j
    by_cases hkj : k = j
    · simp [hkj]
    · exact mul_nonneg (by linarith [hneg k j hkj]) (sq_nonneg _)
  have t3' : ∀ k ∈ (univ : Finset (Fin n)), 0 ≤ ∑ j, -(A k j) * (v k - v j) ^ 2 := fun k _ =>
    Finset.sum_nonneg fun j _ => t3 k j
  have hq : v ⬝ᵥ A *ᵥ v = σ i * (U.col i ⬝ᵥ v) := by
    rw [hAv, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  by_contra hcon
  have hle : v ⬝ᵥ A *ᵥ v ≤ 0 := by
    rw [hq]; exact mul_nonpos_of_nonneg_of_nonpos hi.le (not_lt.1 hcon)
  have s1 := Finset.sum_nonneg t1
  have s2 := Finset.sum_nonneg t2
  have s3 := Finset.sum_nonneg t3'
  have z1 := (Finset.sum_eq_zero_iff_of_nonneg t1).1 (by linarith)
  have z3 := (Finset.sum_eq_zero_iff_of_nonneg t3').1 (by linarith)
  have hzero : A *ᵥ v = 0 := by
    ext k
    have e : ∀ j ∈ (univ : Finset (Fin n)), A k j * v j = A k j * v k := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => t3 k j).1 (z3 k (mem_univ k)) j hj
      rcases mul_eq_zero.1 this with h0 | h0
      · have : A k j = 0 := by linarith
        simp [this]
      · have : v k - v j = 0 := by simpa using h0
        rw [show v j = v k by linarith]
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
    rcases mul_eq_zero.1 (z1 k (mem_univ k)) with h0 | h0
    · have : v k = 0 := by simpa using h0
      simp [this]
    · simp [h0]
  rw [hzero] at hAv
  have hU' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 h.1
  have hu : U.col i ⬝ᵥ U.col i = 1 := by
    have := congrFun (congrFun hU' i) i
    simpa [Matrix.mul_apply, dotProduct] using this
  have : U.col i = 0 := by
    rcases smul_eq_zero.1 hAv.symm with h0 | h0
    · exact absurd h0 hi.ne'
    · exact h0
  rw [this] at hu
  simp at hu

/-- A row of a dominant matrix has Euclidean norm at most `√2` times its diagonal entry. -/
lemma row_norm {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n)
    (h : ∑ j ∈ univ.erase i, |A i j| ≤ A i i) : ∑ j, A i j ^ 2 ≤ 2 * A i i ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, A i j ^ 2 ≤ (∑ j ∈ univ.erase i, |A i j|) ^ 2 := by
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ.erase i) (f := fun j => |A i j|)
      (fun j _ => abs_nonneg _)
    simpa [sq_abs] using this
  have h0 : 0 ≤ ∑ j ∈ univ.erase i, |A i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  nlinarith

lemma trace_eq_sum (U V : Matrix (Fin n) (Fin n) ℝ) :
    (U * Vᵀ).trace = ∑ i, U.col i ⬝ᵥ V.col i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
    Matrix.col_apply]
  exact Finset.sum_comm

lemma bound (hn : 2 ≤ n) {A U V : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} (hA : Admissible A)
    (h : IsSVD A U V σ) (hp : ∀ i, 0 < U.col i ⬝ᵥ V.col i) : 1 / √2 < (U * Vᵀ).trace := by
  obtain ⟨-, hd, hneg, hr⟩ := hA
  obtain ⟨hU, hV, hσ, hAe⟩ := h
  have hU' : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 hU
  have hV' : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV
  have hV2 : V * Vᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).1 hV
  have hU2 : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).1 hU
  have : NeZero n := ⟨by omega⟩
  -- the polar factor
  set Q := U * Vᵀ with hQ
  have hQQ : Q * Qᵀ = 1 := by
    rw [hQ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ, hV', Matrix.one_mul, hU2]
  have hrow : ∀ i, ∑ j, Q i j ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hQQ i) i
    simpa [Matrix.mul_apply, sq] using this
  have h1 : ∑ i, σ i = (A * Qᵀ).trace := by
    rw [hAe, hQ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ, hV', Matrix.one_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU',
      Matrix.one_mul, Matrix.trace_diagonal]
  have h2 : (A * Qᵀ).trace ≤ √2 * A.trace := by
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => A i j) (fun j => Q i j)
    rw [hrow i, mul_one] at cs
    have : (A * Qᵀ) i i = ∑ j, A i j * Q i j := by simp [Matrix.mul_apply]
    rw [this]
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (hd i).le) |>.2
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact cs.trans (row_norm i (hr i))
  have h3 : A.trace = ∑ i, σ i * (U.col i ⬝ᵥ V.col i) := by
    rw [hAe, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, dotProduct_comm]
    rfl
  have htr : Q.trace = ∑ i, U.col i ⬝ᵥ V.col i := trace_eq_sum U V
  have hlt : ∀ i, U.col i ⬝ᵥ V.col i < Q.trace := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne i
    rw [htr]
    exact Finset.single_lt_sum hj (mem_univ i) (mem_univ j) (hp j) fun k _ _ => (hp k).le
  have hApos : 0 < A.trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_pos (fun i _ => hd i) univ_nonempty
  have h4 : A.trace < (∑ i, σ i) * Q.trace := by
    rw [h3, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hσ i)) ?_
    by_contra hcon
    push Not at hcon
    have : ∀ i, σ i = 0 := by
      intro i
      by_contra h0
      have hpos : 0 < σ i := lt_of_le_of_ne (hσ i) (Ne.symm h0)
      exact absurd (hcon i (mem_univ i)) (not_le.2 (mul_lt_mul_of_pos_left (hlt i) hpos))
    rw [h3] at hApos
    simp [this] at hApos
  have hQpos : 0 < Q.trace := (hp 0).trans (hlt 0)
  have h2s : 0 < √2 := by positivity
  rw [div_lt_iff₀ h2s]
  have h5 : A.trace < (√2 * A.trace) * Q.trace :=
    h4.trans_le (mul_le_mul_of_nonneg_right (h1.trans_le h2) hQpos.le)
  by_contra hcon
  nlinarith

/-- Every invertible real matrix has a singular value decomposition with positive values. -/
lemma exists_svd (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ), IsSVD A U V σ ∧ ∀ i, 0 < σ i := by
  have hP : (Aᵀ * A).PosDef := by
    have := Matrix.PosDef.conjTranspose_mul_self A
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).2 hdet.isUnit))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hH := hP.isHermitian
  set V : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hVd
  have hVm : V ∈ orthogonalGroup (Fin n) ℝ := hH.eigenvectorUnitary.2
  have hV' : Vᵀ * V = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).1 hVm
  have hV2 : V * Vᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).1 hVm
  have hl := fun i => hP.eigenvalues_pos i
  have hdiag : Vᵀ * (Aᵀ * A) * V = diagonal hH.eigenvalues := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this
  set σ : Fin n → ℝ := fun i => √(hH.eigenvalues i) with hσ
  have hσp : ∀ i, 0 < σ i := fun i => Real.sqrt_pos.2 (hl i)
  refine ⟨A * V * diagonal (fun i => (σ i)⁻¹), V, σ, ⟨?_, hVm, fun i => (hσp i).le, ?_⟩, hσp⟩
  · rw [mem_orthogonalGroup_iff']
    change (A * V * diagonal (fun i => (σ i)⁻¹))ᵀ * (A * V * diagonal (fun i => (σ i)⁻¹)) = 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have : diagonal (fun i => (σ i)⁻¹) * (Vᵀ * Aᵀ) * (A * V * diagonal (fun i => (σ i)⁻¹))
        = diagonal (fun i => (σ i)⁻¹) * (Vᵀ * (Aᵀ * A) * V) * diagonal (fun i => (σ i)⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [this, hdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    ext i
    have e : hH.eigenvalues i = σ i * σ i := (Real.mul_self_sqrt (hl i).le).symm
    have := (hσp i).ne'
    rw [e]
    field_simp
  · have e : diagonal (fun i => (σ i)⁻¹) * diagonal σ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      exact inv_mul_cancel₀ (hσp i).ne'
    rw [Matrix.mul_assoc (A * V), e, Matrix.mul_one, Matrix.mul_assoc, hV2, Matrix.mul_one]

/-- An admissible matrix of order `n`. -/
noncomputable def ex (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (n : ℝ) + 1 else if i < j then -1 else -(1 / 2)

lemma ex_abs (i j : Fin n) (h : i ≠ j) : |ex n i j| ≤ 1 := by
  unfold ex
  rw [if_neg h]
  split_ifs <;> norm_num [abs_le]

lemma ex_diag (i : Fin n) : ex n i i = n + 1 := by simp [ex]

lemma sum_erase_lt (f : Fin n → ℝ) (i : Fin n) (h : ∀ j, j ≠ i → f j ≤ 1) :
    ∑ j ∈ univ.erase i, f j < n + 1 := by
  have h1 : ∑ j ∈ univ.erase i, f j ≤ ∑ j ∈ univ.erase i, (1 : ℝ) :=
    Finset.sum_le_sum fun j hj => h j (Finset.ne_of_mem_erase hj)
  have h2 : ((univ.erase i).card : ℝ) ≤ n := by
    have := Finset.card_le_univ (univ.erase i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  linarith

lemma traces_nonempty (hn : 2 ≤ n) : (traces n).Nonempty := by
  have hrow : ∀ i : Fin n, ∑ j ∈ univ.erase i, |ex n i j| < ex n i i := fun i => by
    rw [ex_diag]; exact sum_erase_lt _ i fun j hj => ex_abs i j hj.symm
  have hcol : ∀ j : Fin n, ∑ i ∈ univ.erase j, |ex n i j| < ex n j j := fun j => by
    rw [ex_diag]; exact sum_erase_lt _ j fun i hi => ex_abs i j hi
  have hpos : ∀ i : Fin n, 0 < ex n i i := fun i => by rw [ex_diag]; positivity
  have hA : Admissible (ex n) := by
    refine ⟨?_, hpos, ?_, fun i => (hrow i).le⟩
    · intro hs
      have := hs.apply (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      simp [ex, Fin.ext_iff, Fin.lt_def] at this
    · intro i j hij
      unfold ex
      rw [if_neg hij]
      split_ifs <;> norm_num
  have hdet : (ex n).det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
    simpa [Real.norm_eq_abs, abs_of_pos (hpos k)] using hrow k
  obtain ⟨U, V, σ, h, hσ⟩ := exists_svd (ex n) hdet
  exact ⟨_, ex n, U, V, σ, hA, h,
    fun i => positivity_clause hA (fun j => (hcol j).le) h i (hσ i), rfl⟩

lemma half_lt : (1 / 2 : ℝ) < 1 / √2 := by
  have h : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact one_div_lt_one_div_of_lt (by positivity) h

end OMA.P_mo_275818_c2

open OMA.P_mo_275818_c2 OMA.S_mo_275818_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_275818_c2.main := by
  intro n hn
  have hb : ∀ t ∈ traces n, 1 / √2 < t := by
    rintro t ⟨A, U, V, σ, hA, h, hp, rfl⟩
    exact bound hn hA h hp
  refine ⟨traces_nonempty hn, fun t ht => (half_lt.trans (hb t ht)).le, ?_, hb, ?_⟩
  · intro hglb
    exact absurd (hglb.2 fun t ht => (hb t ht).le) (not_le.2 half_lt)
  · intro A U V σ hA hc h i hi
    exact positivity_clause hA hc h i hi
