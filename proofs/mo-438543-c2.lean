import OMAStatements.S_mo_438543_c2

namespace OMA.P_mo_438543_c2
open Matrix OMA.S_mo_438543_c2

variable {m : ℕ}

lemma row_dot {L : Matrix (Fin m) (Fin m) ℝ} (hL : L * Lᵀ = 1) (i j : Fin m) :
    L.row i ⬝ᵥ L.row j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hL i) j
  rw [Matrix.one_apply] at this
  rw [← this]; rfl

lemma row_eig {L G : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ} (hL : L * Lᵀ = 1)
    (hG : G = Lᵀ * diagonal d * L) (i : Fin m) : G *ᵥ L.row i = d i • L.row i := by
  have h1 : L.row i = Lᵀ *ᵥ Pi.single i 1 := by
    ext k; simp [Matrix.row]
  have h2 : G * Lᵀ = Lᵀ * diagonal d := by
    rw [hG, Matrix.mul_assoc, hL, Matrix.mul_one]
  rw [h1, mulVec_mulVec, h2, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  ext k
  rw [mulVec_diagonal]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma eq_zero_of_rows {L : Matrix (Fin m) (Fin m) ℝ} (hL : Lᵀ * L = 1) (x : Fin m → ℝ)
    (h : ∀ i, L.row i ⬝ᵥ x = 0) : x = 0 := by
  have h1 : L *ᵥ x = 0 := by ext i; exact h i
  rw [← one_mulVec x, ← hL, ← mulVec_mulVec, h1, mulVec_zero]

lemma dot_tr (X : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℝ) :
    (Xᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (X *ᵥ b) := by
  rw [mulVec_transpose, dotProduct_mulVec]

lemma self_zero {a : Fin m → ℝ} (h : a ⬝ᵥ a = 0) : a = 0 := dotProduct_self_eq_zero.mp h

lemma elim_dot (a b c d : Fin m → ℝ) :
    (Sum.elim a b : Fin m ⊕ Fin m → ℝ) ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]

end OMA.P_mo_438543_c2

open Matrix OMA.S_mo_438543_c2 OMA.P_mo_438543_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_438543_c2.main := by
  intro m G H X L M d e Γ d3 hL hM _ hG hH _ hE
  have hL1 : L * Lᵀ = 1 := (mem_orthogonalGroup_iff (Fin m) ℝ).mp hL
  have hL2 : Lᵀ * L = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hL
  have hM1 : M * Mᵀ = 1 := (mem_orthogonalGroup_iff (Fin m) ℝ).mp hM
  have hM2 : Mᵀ * M = 1 := (mem_orthogonalGroup_iff' (Fin m) ℝ).mp hM
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hE
  obtain ⟨e1, e2, e3, e4⟩ := hE
  have gv := row_eig hL1 hG
  have hw := row_eig hM1 hH
  have vv := row_dot hL1
  have ww := row_dot hM1
  -- the action of the blocks
  have xx : ∀ i, X *ᵥ (Xᵀ *ᵥ L.row i) = (1 - d i ^ 2) • L.row i := by
    intro i
    have h := congrArg (fun A => A *ᵥ L.row i) e1
    simp only [add_mulVec, ← mulVec_mulVec, gv, mulVec_smul, one_mulVec, smul_smul] at h
    rw [sub_smul, one_smul, pow_two]
    exact eq_sub_of_add_eq' h
  have hx : ∀ i, H *ᵥ (Xᵀ *ᵥ L.row i) = -(d i) • (Xᵀ *ᵥ L.row i) := by
    intro i
    have h := congrArg (fun A => A *ᵥ L.row i) e3
    simp only [add_mulVec, ← mulVec_mulVec, gv, mulVec_smul, zero_mulVec] at h
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h
  have xtx : ∀ y, Xᵀ *ᵥ (X *ᵥ y) + H *ᵥ (H *ᵥ y) = y := by
    intro y
    have h := congrArg (fun A => A *ᵥ y) e4
    simpa only [add_mulVec, ← mulVec_mulVec, one_mulVec] using h
  have xw : ∀ j, e j ^ 2 = 1 → X *ᵥ M.row j = 0 := by
    intro j hj
    apply self_zero
    have h := xtx (M.row j)
    rw [hw, mulVec_smul, hw, smul_smul, ← pow_two, hj, one_smul] at h
    have h' : Xᵀ *ᵥ (X *ᵥ M.row j) = 0 := by simpa using h
    rw [← dot_tr, h', zero_dotProduct]
  have xvxv : ∀ i j, (Xᵀ *ᵥ L.row i) ⬝ᵥ (Xᵀ *ᵥ L.row j) = if i = j then 1 - d j ^ 2 else 0 := by
    intro i j
    rw [dot_tr, xx, dotProduct_smul, vv]
    split_ifs <;> simp
  have xv0 : ∀ i, d i ^ 2 = 1 → Xᵀ *ᵥ L.row i = 0 := by
    intro i hi
    apply self_zero
    rw [xvxv]; simp [hi]
  have xvw : ∀ i j, e j ^ 2 = 1 → (Xᵀ *ᵥ L.row i) ⬝ᵥ M.row j = 0 := by
    intro i j hj
    rw [dot_tr, xw j hj, dotProduct_zero]
  have wxv : ∀ i j, e j ^ 2 = 1 → M.row j ⬝ᵥ (Xᵀ *ᵥ L.row i) = 0 := by
    intro i j hj
    rw [dotProduct_comm, xvw i j hj]
  have horth : ∀ k l, k ≠ l → blockVec X L M d e k ⬝ᵥ blockVec X L M d e l = 0 := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩) hne <;>
    simp only [blockVec, elim_dot, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg,
      vv, ww, xvxv, zero_dotProduct, dotProduct_zero, smul_eq_mul]
    · have : i ≠ j := by rintro rfl; exact hne rfl
      simp [this]
    · split_ifs with h
      · subst h; ring
      · simp
    · simp [xvw i j hj]
    · split_ifs with h
      · subst h; ring
      · simp
    · have : i ≠ j := by rintro rfl; exact hne rfl
      simp [this]
    · simp [xvw i j hj]
    · simp [wxv j i hi]
    · simp [wxv j i hi]
    · have : i ≠ j := by rintro rfl; exact hne rfl
      simp [this]
  have hself : ∀ k, blockVec X L M d e k ⬝ᵥ blockVec X L M d e k ≠ 0 := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩) <;>
    simp only [blockVec, elim_dot, smul_dotProduct, dotProduct_smul, neg_dotProduct, dotProduct_neg,
      vv, ww, xvxv, zero_dotProduct, smul_eq_mul, if_true]
    · intro h
      apply hi
      linarith
    · intro h
      apply hi
      linarith
    · norm_num
  have hli : LinearIndependent ℝ (blockVec X L M d e) := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    have h := congrArg (fun z => blockVec X L M d e k ⬝ᵥ z) hg
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero] at h
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [horth k l hl.symm, smul_zero])
      (fun h' => absurd hk h')] at h
    exact (mul_eq_zero.mp h).resolve_right (hself k)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (blockVec X L M d e)) := by
    by_contra hcon
    have hlt : Submodule.span ℝ (Set.range (blockVec X L M d e)) < ⊤ :=
      lt_top_iff_ne_top.mpr (fun h => hcon h.ge)
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    apply hf
    set z : Fin m ⊕ Fin m → ℝ := fun k => f (Pi.single k 1) with hz
    have hfz : ∀ u, f u = u ⬝ᵥ z := by
      intro u
      rw [LinearMap.pi_apply_eq_sum_univ f u]
      simp only [dotProduct, hz, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      ext l
      simp [Pi.single_apply, eq_comm]
    have h0 : ∀ k, blockVec X L M d e k ⬝ᵥ z = 0 := by
      intro k
      rw [← hfz]
      exact hle (Submodule.subset_span ⟨k, rfl⟩)
    obtain ⟨x, y, hxy⟩ : ∃ x y : Fin m → ℝ, z = Sum.elim x y :=
      ⟨z ∘ Sum.inl, z ∘ Sum.inr, by simp⟩
    rw [hxy] at h0
    have hp : ∀ i, (1 + d i) * (L.row i ⬝ᵥ x) + (Xᵀ *ᵥ L.row i) ⬝ᵥ y = 0 := by
      intro i
      by_cases hi : d i = -1
      · rw [xv0 i (by rw [hi]; norm_num), hi]; simp
      · simpa only [blockVec, elim_dot, smul_dotProduct, smul_eq_mul] using h0 (.inl ⟨i, hi⟩)
    have hq : ∀ i, (1 - d i) * (L.row i ⬝ᵥ x) - (Xᵀ *ᵥ L.row i) ⬝ᵥ y = 0 := by
      intro i
      by_cases hi : d i = 1
      · rw [xv0 i (by rw [hi]; norm_num), hi]; simp
      · simpa only [blockVec, elim_dot, smul_dotProduct, smul_eq_mul, neg_dotProduct,
          ← sub_eq_add_neg] using h0 (.inr (.inl ⟨i, hi⟩))
    have hvx : ∀ i, L.row i ⬝ᵥ x = 0 := fun i => by linarith [hp i, hq i]
    have hx0 : x = 0 := eq_zero_of_rows hL2 x hvx
    have hXy : X *ᵥ y = 0 := by
      apply eq_zero_of_rows hL2
      intro i
      rw [← dot_tr]
      have := hp i
      rw [hvx i] at this
      linarith
    have hHt : Hᵀ = H := by
      rw [hH]; simp [Matrix.mul_assoc]
    have hy0 : y = 0 := by
      apply eq_zero_of_rows hM2
      intro j
      by_cases hj : e j ^ 2 = 1
      · simpa only [blockVec, elim_dot, zero_dotProduct, zero_add] using h0 (.inr (.inr ⟨j, hj⟩))
      · have h := xtx y
        rw [hXy, mulVec_zero, zero_add] at h
        have h2 : M.row j ⬝ᵥ (H *ᵥ (H *ᵥ y)) = e j ^ 2 * (M.row j ⬝ᵥ y) := by
          rw [← dot_tr, ← dot_tr, hHt, hw, mulVec_smul, hw, smul_smul, smul_dotProduct,
            smul_eq_mul, pow_two]
        rw [h] at h2
        have h3 : (e j ^ 2 - 1) * (M.row j ⬝ᵥ y) = 0 := by linarith
        exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hj)
    refine LinearMap.ext fun u => ?_
    rw [hfz, hxy, hx0, hy0]
    simp
  refine ⟨Module.Basis.mk hli hspan, fun k => by rw [Module.Basis.mk_apply], ?_, ?_⟩
  · intro k
    rw [Module.Basis.mk_apply]
    rcases k with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
    · simp only [blockVec, eigenvalue, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        mulVec_smul, gv, xx, hx]
      ext (k | k) <;> simp <;> ring
    · simp only [blockVec, eigenvalue, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        mulVec_smul, mulVec_neg, gv, xx, hx]
      ext (k | k) <;> simp <;> ring
    · simp only [blockVec, eigenvalue, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        mulVec_zero, xw j hj, hw]
      ext (k | k) <;> simp
  · intro k l hkl
    rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
    exact horth k l hkl
