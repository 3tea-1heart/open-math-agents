import OMAStatements.S_mo_303008_c2

namespace OMA.P_mo_303008_c2

open Matrix OMA.S_mo_303008_c2

variable {n : ℕ}

/-- `M` is the matrix of an element of the generated group. -/
def P (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  ∃ g : GL (Fin n ⊕ Fin n) ℝ, g ∈ Subgroup.closure (shears n) ∧
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = M

lemma P_mul {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : P M) (hN : P N) :
    P (M * N) := by
  obtain ⟨g, hg, rfl⟩ := hM
  obtain ⟨h, hh, rfl⟩ := hN
  exact ⟨g * h, mul_mem hg hh, by simp⟩

lemma P_cancel {M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : P M) (hN : P (M * N)) :
    P N := by
  obtain ⟨g, hg, rfl⟩ := hM
  obtain ⟨h, hh, hN⟩ := hN
  refine ⟨g⁻¹ * h, mul_mem (inv_mem hg) hh, ?_⟩
  rw [Units.val_mul, hN, ← Matrix.mul_assoc, ← Units.val_mul]
  simp

lemma P_up {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) : P (fromBlocks 1 C 0 1) := by
  have h1 : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) C 0 (1 : Matrix (Fin n) (Fin n) ℝ) * fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-C) 0 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simp [fromBlocks_multiply]
  have h2 : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-C) 0 (1 : Matrix (Fin n) (Fin n) ℝ) * fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) C 0 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simp [fromBlocks_multiply]
  exact ⟨⟨_, _, h1, h2⟩, Subgroup.subset_closure ⟨C, hC, Or.inl rfl⟩, rfl⟩

lemma P_low {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) : P (fromBlocks 1 0 C 1) := by
  have h1 : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 C (1 : Matrix (Fin n) (Fin n) ℝ) * fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-C) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simp [fromBlocks_multiply]
  have h2 : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-C) (1 : Matrix (Fin n) (Fin n) ℝ) * fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 C (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simp [fromBlocks_multiply]
  exact ⟨⟨_, _, h1, h2⟩, Subgroup.subset_closure ⟨C, hC, Or.inr rfl⟩, rfl⟩

lemma P_W {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hY : Y.IsSymm) (h : X * Y = 1) :
    P (fromBlocks 0 X (-Y) 0) := by
  have h' : Y * X = 1 := mul_eq_one_comm.1 h
  have e : fromBlocks 0 X (-Y) 0
      = fromBlocks 1 X 0 1 * fromBlocks 1 0 (-Y) 1 * fromBlocks 1 X 0 1 := by
    simp [fromBlocks_multiply, h, h']
  rw [e]
  exact P_mul (P_mul (P_up hX) (P_low hY.neg)) (P_up hX)

lemma P_diag_symm {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (hY : Y.IsSymm)
    (h : X * Y = 1) : P (fromBlocks X 0 0 Y) := by
  have e : fromBlocks X 0 0 Y = fromBlocks 0 X (-Y) 0 * fromBlocks 0 (-1) (-(-1)) 0 := by
    simp [fromBlocks_multiply]
  rw [e]
  exact P_mul (P_W hX hY h) (P_W isSymm_one.neg isSymm_one.neg (by simp))

/-- `diag(A, A⁻ᵀ)` lies in the group. -/
def Q (A : Matrix (Fin n) (Fin n) ℝ) : Prop := P (fromBlocks A 0 0 (A⁻¹)ᵀ)

lemma Q_symm {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) (h : X.det ≠ 0) : Q X := by
  have hi : (X⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_nonsing_inv, hX.eq]
  unfold Q
  rw [hi.eq]
  exact P_diag_symm hX hi (mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h))

lemma Q_mul {A B : Matrix (Fin n) (Fin n) ℝ} (hA : Q A) (hB : Q B) : Q (A * B) := by
  have := P_mul hA hB
  unfold Q
  rw [Matrix.mul_inv_rev, transpose_mul]
  simpa [fromBlocks_multiply] using this

lemma Q_transvection (t : TransvectionStruct (Fin n) ℝ) : Q t.toMatrix := by
  obtain ⟨i, j, hij, c⟩ := t
  have hs : swap ℝ i j * swap ℝ i j = 1 := swap_mul_self i j
  have hd : (swap ℝ i j).det ≠ 0 := by
    intro h0
    have := congrArg det hs
    simp [h0] at this
  have hsw : single i j c * swap ℝ i j = single i i c := by
    ext a b
    by_cases hb : b = i
    · subst hb; rw [mul_swap_apply_left]; simp [single_apply]
    · by_cases hb' : b = j
      · subst hb'; rw [mul_swap_apply_right]; simp [hij, Ne.symm hij]
      · rw [mul_swap_of_ne hb hb']; simp [Ne.symm hb, Ne.symm hb']
  have hsym : (transvection i j c * swap ℝ i j).IsSymm := by
    rw [transvection, Matrix.add_mul, one_mul, hsw]
    refine (isSymm_swap i j).add ?_
    simp [Matrix.IsSymm]
  have hdet : (transvection i j c * swap ℝ i j).det ≠ 0 := by
    rw [det_mul, det_transvection_of_ne _ _ hij, one_mul]; exact hd
  have := Q_mul (Q_symm hsym hdet) (Q_symm (isSymm_swap i j) hd)
  rw [Matrix.mul_assoc, hs, mul_one] at this
  exact this

lemma Q_all (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) : Q A :=
  diagonal_transvection_induction_of_det_ne_zero Q A h
    (fun D hD => Q_symm (isSymm_diagonal D) hD) Q_transvection
    (fun _ _ _ _ => Q_mul)

/-- A symplectic matrix with invertible upper left block lies in the group. -/
lemma P_of_det {A B C D : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin n) ℝ) : P (fromBlocks A B C D) := by
  obtain ⟨h1, h2, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 h
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hAi : A * A⁻¹ = 1 := mul_nonsing_inv _ hu
  have hiA : A⁻¹ * A = 1 := nonsing_inv_mul _ hu
  have hiT : (A⁻¹)ᵀ * Aᵀ = 1 := by rw [← transpose_mul, hAi, transpose_one]
  -- `C = X A` with `X` symmetric
  have hX : (C * A⁻¹).IsSymm := by
    unfold Matrix.IsSymm
    calc (C * A⁻¹)ᵀ = (A⁻¹)ᵀ * (Cᵀ * A) * A⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, hAi, mul_one]
      _ = C * A⁻¹ := by
          rw [← h1, ← Matrix.mul_assoc, hiT, one_mul]
  have hD : D = (A⁻¹)ᵀ + C * A⁻¹ * B := by
    have : D = (A⁻¹)ᵀ * (Aᵀ * D) := by rw [← Matrix.mul_assoc, hiT, one_mul]
    rw [this, sub_eq_iff_eq_add.1 h3, Matrix.mul_add, mul_one, ← Matrix.mul_assoc,
      ← transpose_mul, hX.eq]
  have hY : (A⁻¹ * B).IsSymm := by
    have h4 : Bᵀ * (A⁻¹)ᵀ = A⁻¹ * B := by
      have h5 : Bᵀ * ((A⁻¹)ᵀ + C * A⁻¹ * B) = ((A⁻¹)ᵀ + C * A⁻¹ * B)ᵀ * B := by
        rw [← hD]; exact h2
      rw [transpose_add, transpose_mul, hX.eq, transpose_transpose, Matrix.mul_add,
        Matrix.add_mul, ← Matrix.mul_assoc Bᵀ] at h5
      exact add_right_cancel h5
    unfold Matrix.IsSymm
    rw [transpose_mul, h4]
  have e : fromBlocks A B C D = fromBlocks 1 0 (C * A⁻¹) 1 * fromBlocks A 0 0 (A⁻¹)ᵀ *
      fromBlocks 1 (A⁻¹ * B) 0 1 := by
    simp only [fromBlocks_multiply, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    rw [← Matrix.mul_assoc A, hAi, one_mul, Matrix.mul_assoc C, hiA, mul_one,
      ← Matrix.mul_assoc C, add_comm _ (A⁻¹)ᵀ, ← hD]
  rw [e]
  exact P_mul (P_mul (P_low hX) (Q_all A hA)) (P_up hY)

/-- Some real `t` makes `A + t C` invertible: the polynomial `det (A + X C)` is nonzero at `i`. -/
lemma exists_shift {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin n) ℝ) : ∃ t : ℝ, (A + t • C).det ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.1 h
  by_contra! hc
  let p : Polynomial ℝ := (A.map (fun a => Polynomial.C a) +
    (Polynomial.X : Polynomial ℝ) • C.map (fun a => Polynomial.C a)).det
  have hp : p = 0 := by
    refine Polynomial.funext fun t => ?_
    rw [Polynomial.eval_zero, ← hc t]
    change Polynomial.evalRingHom t p = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
    exact mul_comm _ _
  have hI : (A.map (algebraMap ℝ ℂ) + Complex.I • C.map (algebraMap ℝ ℂ)).det = 0 := by
    have : Polynomial.eval₂RingHom (algebraMap ℝ ℂ) Complex.I p = 0 := by rw [hp, map_zero]
    rw [RingHom.map_det] at this
    rw [← this]
    congr 1
    ext i j
    simp
    exact mul_comm _ _
  have hN : (Aᵀ * A + Cᵀ * C).det = 0 := by
    have e : (A.map (algebraMap ℝ ℂ) + Complex.I • C.map (algebraMap ℝ ℂ))ᴴ *
        (A.map (algebraMap ℝ ℂ) + Complex.I • C.map (algebraMap ℝ ℂ))
        = (Aᵀ * A + Cᵀ * C).map (algebraMap ℝ ℂ) := by
      have hAH : (A.map (algebraMap ℝ ℂ))ᴴ = Aᵀ.map (algebraMap ℝ ℂ) := by ext; simp
      have hCH : (C.map (algebraMap ℝ ℂ))ᴴ = Cᵀ.map (algebraMap ℝ ℂ) := by ext; simp
      have h1' : Aᵀ.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ)
          = Cᵀ.map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
      rw [Matrix.map_add _ (fun a b => map_add (algebraMap ℝ ℂ) a b), Matrix.map_mul, Matrix.map_mul, conjTranspose_add,
        conjTranspose_smul, hAH, hCH, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h1', smul_smul]
      simp
    have := congrArg det e
    rw [det_mul, hI, mul_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
    exact (map_eq_zero _).1 this.symm
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 hN
  apply hv
  have hs : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = 0 := by
    have := congrArg (fun w => v ⬝ᵥ w) hv0
    simp only [dotProduct_zero, add_mulVec, dotProduct_add, ← mulVec_mulVec] at this
    rw [dotProduct_mulVec v Aᵀ, dotProduct_mulVec v Cᵀ, vecMul_transpose, vecMul_transpose] at this
    exact this
  have hnn (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hAv : A *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith [hnn (A *ᵥ v), hnn (C *ᵥ v)])
  have hCv : C *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith [hnn (A *ᵥ v), hnn (C *ᵥ v)])
  have h4 : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg transpose h3
    simpa using this
  calc v = (Dᵀ * A - Bᵀ * C) *ᵥ v := by rw [h4, one_mulVec]
    _ = 0 := by rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hAv, hCv]; simp

lemma up_mem {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    fromBlocks 1 C 0 1 ∈ symplecticGroup (Fin n) ℝ :=
  SymplecticGroup.fromBlocks_mem_iff.2 (by simp [hC.eq])

lemma low_mem {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm) :
    fromBlocks 1 0 C 1 ∈ symplecticGroup (Fin n) ℝ :=
  SymplecticGroup.fromBlocks_mem_iff.2 (by simp [hC.eq])

lemma P_of_mem {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : M ∈ symplecticGroup (Fin n) ℝ) : P M := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  obtain ⟨t, ht⟩ := exists_shift h
  have hS : (t • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := isSymm_one.smul t
  refine P_cancel (P_up hS) ?_
  have hm := mul_mem (up_mem hS) h
  have e : fromBlocks 1 (t • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 1 * fromBlocks A B C D
      = fromBlocks (A + t • C) (B + t • D) C D := by
    simp [fromBlocks_multiply]
  rw [e] at hm ⊢
  exact P_of_det ht hm

end OMA.P_mo_303008_c2

open Matrix OMA.S_mo_303008_c2 OMA.P_mo_303008_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_303008_c2.main := by
  intro n g
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨C, hC, h | h⟩ := hx
      · rw [h]; exact up_mem hC
      · rw [h]; exact low_mem hC
    | one => rw [Units.val_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [Units.val_mul]; exact mul_mem hx hy
    | inv x _ hx =>
      have := (⟨x.val, hx⟩ : symplecticGroup (Fin n) ℝ)⁻¹.2
      rw [SymplecticGroup.coe_inv'] at this
      rw [coe_units_inv]
      exact this
  · intro hg
    obtain ⟨g', hg', e⟩ := P_of_mem hg
    rwa [← Units.ext e]
