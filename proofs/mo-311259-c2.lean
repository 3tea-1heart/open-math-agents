import OMAStatements.S_mo_311259_c2

namespace OMA.P_mo_311259_c2

open Matrix Filter Topology
open OMA.S_mo_311259_c2

section abstract_part

variable {n : Type*} [Fintype n] [DecidableEq n]

def K (B : Matrix n n ℝ) (m : ℝ) : Matrix n n ℝ := (m ^ 2) • (1 : Matrix n n ℝ) + B * B

lemma K_mulVec (B : Matrix n n ℝ) (m : ℝ) (x : n → ℝ) :
    K B m *ᵥ x = (m ^ 2) • x + B *ᵥ (B *ᵥ x) := by
  simp [K, add_mulVec, smul_mulVec, mulVec_mulVec]

lemma quad (B : Matrix n n ℝ) (hB : Bᵀ = B) (m : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (K B m *ᵥ x) = m ^ 2 * (x ⬝ᵥ x) + (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [K_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, hB]

omit [DecidableEq n] in
lemma dot_self_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma K_inj (B : Matrix n n ℝ) (hB : Bᵀ = B) (hinj : ∀ x, B *ᵥ x = 0 → x = 0) (m : ℝ)
    (x : n → ℝ) (hx : K B m *ᵥ x = 0) : x = 0 := by
  apply hinj
  have h := quad B hB m x
  rw [hx, dotProduct_zero] at h
  have h1 := mul_nonneg (sq_nonneg m) (dot_self_nonneg x)
  have h2 := dot_self_nonneg (B *ᵥ x)
  exact dotProduct_self_eq_zero.1 (by linarith)

lemma K_det (B : Matrix n n ℝ) (hB : Bᵀ = B) (hinj : ∀ x, B *ᵥ x = 0 → x = 0) (m : ℝ) :
    (K B m).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  exact hv (K_inj B hB hinj m v h0)

lemma K_cont (B : Matrix n n ℝ) : Continuous (K B) := by
  unfold K; fun_prop

lemma R_cont (B : Matrix n n ℝ) (hB : Bᵀ = B) (hinj : ∀ x, B *ᵥ x = 0 → x = 0)
    (p q : n → ℝ) : Continuous fun m => p ⬝ᵥ ((K B m)⁻¹ *ᵥ q) := by
  have h : ∀ m, p ⬝ᵥ ((K B m)⁻¹ *ᵥ q)
      = ((K B m).det)⁻¹ * (p ⬝ᵥ ((K B m).adjugate *ᵥ q)) := by
    intro m
    rw [inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp_rw [h]
  have h1 := K_cont B
  exact (h1.matrix_det.inv₀ (K_det B hB hinj)).mul
    (continuous_const.dotProduct (h1.matrix_adjugate.matrix_mulVec continuous_const))

lemma K_R (B : Matrix n n ℝ) (hB : Bᵀ = B) (hinj : ∀ x, B *ᵥ x = 0 → x = 0) (m : ℝ)
    (q : n → ℝ) : K B m *ᵥ ((K B m)⁻¹ *ᵥ q) = q := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (K_det B hB hinj m).isUnit, one_mulVec]

lemma key (B : Matrix n n ℝ) (hB : Bᵀ = B) (hinj : ∀ x, B *ᵥ x = 0 → x = 0)
    (p : n → ℝ) (hp : p ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∃ u w : n → ℝ, K B m *ᵥ u = p ∧ K B m *ᵥ w = u ∧ 0 < p ⬝ᵥ u ∧
      p ⬝ᵥ u = 2 * m ^ 2 * (p ⬝ᵥ w) := by
  set u : ℝ → n → ℝ := fun m => (K B m)⁻¹ *ᵥ p with hu
  have hKu : ∀ m, K B m *ᵥ u m = p := fun m => K_R B hB hinj m p
  set φ : ℝ → ℝ := fun m => p ⬝ᵥ u m with hφ
  have hφc : Continuous φ := R_cont B hB hinj p p
  have hφq : ∀ m, φ m = m ^ 2 * (u m ⬝ᵥ u m) + (B *ᵥ u m) ⬝ᵥ (B *ᵥ u m) := by
    intro m
    rw [← quad B hB, hKu, dotProduct_comm]
  have hu0 : ∀ m, u m ≠ 0 := by
    intro m h
    apply hp
    rw [← hKu m, h, mulVec_zero]
  have hupos : ∀ m, 0 < u m ⬝ᵥ u m := fun m =>
    lt_of_le_of_ne (dot_self_nonneg _) fun h => hu0 m (dotProduct_self_eq_zero.1 h.symm)
  have hφpos : ∀ m, 0 < m → 0 < φ m := by
    intro m hm
    rw [hφq]
    have := mul_pos (pow_pos hm 2) (hupos m)
    have := dot_self_nonneg (B *ᵥ u m)
    linarith
  set P := p ⬝ᵥ p with hP
  have hPpos : 0 < P :=
    lt_of_le_of_ne (dot_self_nonneg _) fun h => hp (dotProduct_self_eq_zero.1 h.symm)
  -- decay
  have hdec : ∀ m, 0 < m → m * φ m ≤ P / m := by
    intro m hm
    have h1 : m ^ 2 * (u m ⬝ᵥ u m) ≤ φ m := by
      rw [hφq]; linarith [dot_self_nonneg (B *ᵥ u m)]
    have h2 : 0 ≤ (p - m ^ 2 • u m) ⬝ᵥ (p - m ^ 2 • u m) := dot_self_nonneg _
    have h3 : (p - m ^ 2 • u m) ⬝ᵥ (p - m ^ 2 • u m)
        = P - 2 * m ^ 2 * φ m + m ^ 2 * (m ^ 2 * (u m ⬝ᵥ u m)) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (u m) p]
      ring
    rw [h3] at h2
    have h4 : m ^ 2 * (m ^ 2 * (u m ⬝ᵥ u m)) ≤ m ^ 2 * φ m :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
    rw [le_div_iff₀ hm]
    nlinarith
  set f : ℝ → ℝ := fun m => m * φ m with hf
  have hfc : Continuous f := continuous_id.mul hφc
  have hf1 : 0 < f 1 := by simpa [hf] using hφpos 1 one_pos
  set T := max 1 (P / f 1) with hT
  obtain ⟨m, hmem, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_isMaxOn
    ⟨0, by simp [hT]⟩ hfc.continuousOn
  have h1T : (1:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨zero_le_one, le_max_left _ _⟩
  have hge1 : f 1 ≤ f m := hmax h1T
  have hglob : ∀ x, 0 < x → f x ≤ f m := by
    intro x hx
    by_cases hxT : x ≤ T
    · exact hmax ⟨hx.le, hxT⟩
    · push Not at hxT
      refine le_trans (hdec x hx) (le_trans ?_ hge1)
      have : P / f 1 < x := lt_of_le_of_lt (le_max_right _ _) hxT
      rw [div_le_iff₀ hx]
      rw [div_lt_iff₀ hf1] at this
      linarith
  have hm0 : 0 < m := by
    rcases hmem.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hge1
      simp [hf] at hge1 hf1
      linarith
  set w := (K B m)⁻¹ *ᵥ u m with hw
  have hKw : K B m *ᵥ w = u m := K_R B hB hinj m _
  refine ⟨m, hm0, u m, w, hKu m, hKw, hφpos m hm0, ?_⟩
  -- the difference formula
  set ψ : ℝ → ℝ := fun x => p ⬝ᵥ ((K B x)⁻¹ *ᵥ u m) with hψ
  have hψc : Continuous ψ := R_cont B hB hinj p (u m)
  have hdiff : ∀ x, φ x - φ m = (m ^ 2 - x ^ 2) * ψ x := by
    intro x
    have h1 : u x - u m = (m ^ 2 - x ^ 2) • ((K B x)⁻¹ *ᵥ u m) := by
      rw [← sub_eq_zero]
      apply K_inj B hB hinj x
      rw [mulVec_sub, mulVec_sub, mulVec_smul, K_R B hB hinj x (u m), hKu x]
      have h2 := hKu m
      rw [K_mulVec] at h2
      rw [K_mulVec]
      nth_rewrite 1 [← h2]
      module
    simp only [hφ, hψ]
    rw [← dotProduct_sub, h1, dotProduct_smul, smul_eq_mul]
  set g : ℝ → ℝ := fun x => φ x - m * (x + m) * ψ x with hg
  have hgc : Continuous g := by fun_prop
  have hfg : ∀ x, f x - f m = (x - m) * g x := by
    intro x
    have := hdiff x
    simp only [hf, hg]
    linear_combination m * this
  have hder : HasDerivAt f (g m) m := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hgc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x - m ≠ 0 := sub_ne_zero.2 hx
    rw [slope_def_field, hfg]
    field_simp
  have hloc : IsLocalMax f m := by
    filter_upwards [lt_mem_nhds hm0] with x hx using hglob x hx
  have h0 := hloc.hasDerivAt_eq_zero hder
  have h0' : φ m - m * (m + m) * (p ⬝ᵥ w) = 0 := h0
  have h0'' : p ⬝ᵥ u m - m * (m + m) * (p ⬝ᵥ w) = 0 := h0'
  linear_combination h0''

/-- A Jordan chain of length two gives a defective eigenvalue. -/
lemma defective_of_chain (N : Matrix n n ℂ) (z : ℂ) (x y : n → ℂ) (hx : x ≠ 0)
    (h1 : N *ᵥ x = z • x) (h2 : N *ᵥ y = z • y + x) : IsDefectiveEigenvalue N z := by
  have hxe : x ∈ Module.End.eigenspace (toLin' N) z := by
    rw [Module.End.mem_eigenspace_iff, toLin'_apply, h1]
  refine ⟨Module.End.hasEigenvalue_of_hasEigenvector ⟨hxe, hx⟩, ?_⟩
  rw [← charpoly_toLin' N, ← LinearMap.finrank_maxGenEigenspace_eq]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (Module.End.eigenspace_le_maxGenEigenspace) ?_
  intro h
  have hy : y ∈ Module.End.maxGenEigenspace (toLin' N) z := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    simp [pow_two, h1, h2]
  rw [← h, Module.End.mem_eigenspace_iff, toLin'_apply, h2] at hy
  exact hx (by simpa using hy)

end abstract_part

lemma B_symm (d : ℕ) : (B d)ᵀ = B d := by
  ext i j
  simp only [transpose_apply, B, of_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp only [or_comm]

lemma B_inj (d : ℕ) (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : B d *ᵥ x = 0) : x = 0 := by
  by_contra hne
  refine det_ne_zero_of_sum_row_lt_diag (A := B d) ?_ (exists_mulVec_eq_zero_iff.1 ⟨x, hne, hx⟩)
  intro k
  have hle : ∑ j ∈ Finset.univ.erase k, ‖B d k j‖ ≤
      ∑ j : Fin d, ((if k.val + 1 = j.val then (1:ℝ) else 0)
        + (if j.val + 1 = k.val then (1:ℝ) else 0)) := by
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset k _) ?_)
    · intro j hj
      have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [B, of_apply, if_neg hkj]
      split_ifs <;> first | omega | norm_num
    · intro j _ _
      positivity
  have hs1 : ∑ j : Fin d, (if k.val + 1 = j.val then (1:ℝ) else 0)
      = if k.val + 1 = d then 0 else 1 := by
    split_ifs with h
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · rw [Finset.sum_eq_single (⟨k.val + 1, by omega⟩ : Fin d)]
      · simp
      · intro j _ hj
        exact if_neg fun h' => hj (Fin.ext h'.symm)
      · simp
  have hs2 : ∑ j : Fin d, (if j.val + 1 = k.val then (1:ℝ) else 0)
      = if k.val = 0 then 0 else 1 := by
    split_ifs with h
    · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
    · rw [Finset.sum_eq_single (⟨k.val - 1, by omega⟩ : Fin d)]
      · exact if_pos (by simp only; omega)
      · intro j _ hj
        exact if_neg fun h' => hj (Fin.ext (by simp only; omega))
      · simp
  refine lt_of_le_of_lt hle ?_
  rw [Finset.sum_add_distrib, hs1, hs2]
  have hdiag : ‖B d k k‖ = if k.val = 0 ∨ k.val + 1 = d then 2 else 3 := by
    simp only [B, of_apply, if_true]
    split_ifs <;> norm_num
  rw [hdiag]
  split_ifs <;> first | omega | norm_num

lemma B_rev (d : ℕ) (x : Fin d → ℝ) :
    B d *ᵥ (fun i => x i.rev) = fun i => (B d *ᵥ x) i.rev := by
  ext i
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : B d i j.rev = B d i.rev j := by
    simp only [B, of_apply, Fin.ext_iff, Fin.val_rev]
    have := i.2
    have := j.2
    split_ifs <;> first | rfl | omega
  simp [this]

lemma main_aux (d : ℕ) (hd : 2 ≤ d) :
    ∃ a : ℝ, 0 < a ∧ ∃ z : ℂ, IsDefectiveEigenvalue (M d a) z := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨d - 1, by omega⟩
  have h01 : i0 ≠ i1 := by simp only [i0, i1, ne_eq, Fin.ext_iff]; omega
  have hr0 : i0.rev = i1 := by ext; simp [i0, i1, Fin.val_rev]
  let p : Fin d → ℝ := Pi.single i0 1 - Pi.single i1 1
  have hdot : ∀ x : Fin d → ℝ, p ⬝ᵥ x = x i0 - x i1 := by
    intro x; simp [p, sub_dotProduct]
  have hp0 : p i0 = 1 := by simp [p, h01]
  have hp1 : p i1 = -1 := by simp [p, h01.symm]
  have hpne : p ≠ 0 := by
    intro h; rw [h] at hp0; simp at hp0
  have hprev : (fun i : Fin d => p i.rev) = -p := by
    have hr1 : i1.rev = i0 := by rw [← hr0, Fin.rev_rev]
    ext i
    simp only [p, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
    have e0 : i.rev = i0 ↔ i = i1 := by rw [← hr1, Fin.rev_inj]
    have e1 : i.rev = i1 ↔ i = i0 := by rw [← hr0, Fin.rev_inj]
    simp only [e0, e1]
    ring
  have hBs := B_symm d
  have hBi := B_inj d hd
  obtain ⟨m, hm, u, w, hu, hw, hpos, hcrit⟩ := key (B d) hBs hBi p hpne
  -- antisymmetry
  have hanti : ∀ x y : Fin d → ℝ, (fun i : Fin d => y i.rev) = -y → K (B d) m *ᵥ x = y →
      (fun i : Fin d => x i.rev) = -x := by
    intro x y hy hxy
    rw [← sub_eq_zero]
    apply K_inj (B d) hBs hBi m
    rw [mulVec_sub, mulVec_neg, hxy, K_mulVec, B_rev, B_rev, sub_eq_zero, ← hy, ← hxy, K_mulVec]
    rfl
  have hua := hanti u p hprev hu
  have hwa := hanti w u hua hw
  have hu1 : u i1 = - u i0 := by rw [← hr0]; exact congrFun hua i0
  have hw1 : w i1 = - w i0 := by rw [← hr0]; exact congrFun hwa i0
  rw [hdot, hu1] at hpos hcrit
  rw [hdot, hw1] at hcrit
  have hu0 : 0 < u i0 := by linarith
  -- the action of A
  set a : ℝ := 1 / (m * u i0) with ha
  have ha0 : 0 < a := by positivity
  have hA : ∀ x : Fin d → ℝ, x i1 = - x i0 → A d a *ᵥ x = (-(a * x i0)) • p := by
    intro x hx
    ext i
    rw [A, mulVec_diagonal]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h0 : i = i0
    · subst h0; rw [hp0]; simp [i0]
    · by_cases h1 : i = i1
      · subst h1; rw [hp1, hx, if_pos (by simp only [i1]; omega)]; ring
      · have : ¬ (i.val = 0 ∨ i.val + 1 = d) := by
          simp only [i0, i1, Fin.ext_iff] at h0 h1
          omega
        rw [if_neg this]
        simp [p, h0, h1]
  rw [K_mulVec] at hu hw
  have hmne : m ≠ 0 := hm.ne'
  have hune : u i0 ≠ 0 := hu0.ne'
  -- real Jordan chain
  let X : Fin d ⊕ Fin d → ℝ := Sum.elim u ((1 / m) • (B d *ᵥ u))
  let Y : Fin d ⊕ Fin d → ℝ :=
    Sum.elim ((2 * m) • w) ((2 : ℝ) • (B d *ᵥ w) + (1 / m ^ 2) • (B d *ᵥ u))
  let N := fromBlocks (A d a) (B d) (-B d) 0
  have hX : N *ᵥ X = (-m) • X := by
    simp only [N, X, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hA u hu1, mulVec_smul]
    have e : B d *ᵥ (B d *ᵥ u) = p - m ^ 2 • u := by rw [← hu]; module
    rw [e]
    ext i
    rcases i with i | i
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha]
      field_simp
      ring
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec,
        zero_mulVec, Pi.neg_apply, Pi.zero_apply]
      field_simp
      ring
  have hY : N *ᵥ Y = (-m) • Y + X := by
    simp only [N, X, Y, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [hA ((2 * m) • w) (by simp [hw1]), mulVec_add, mulVec_smul, mulVec_smul]
    have e : B d *ᵥ (B d *ᵥ u) = p - m ^ 2 • u := by rw [← hu]; module
    have e' : B d *ᵥ (B d *ᵥ w) = u - m ^ 2 • w := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hw
    have hc : u i0 = 2 * m ^ 2 * w i0 := by linarith
    have hac : a * (2 * m * w i0) = 1 / m ^ 2 := by
      rw [ha]
      field_simp
      linarith
    rw [e, e']
    ext i
    rcases i with i | i
    · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hac]
      field_simp
      ring
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mulVec,
        zero_mulVec, Pi.neg_apply, Pi.zero_apply, mulVec_smul]
      field_simp
      ring
  have hcast : ∀ x : Fin d ⊕ Fin d → ℝ,
      M d a *ᵥ (fun i => (x i : ℂ)) = fun i => ((N *ᵥ x) i : ℂ) := by
    intro x
    ext i
    exact (RingHom.map_mulVec Complex.ofRealHom N x i).symm
  refine ⟨a, ha0, ((-m : ℝ) : ℂ), defective_of_chain (M d a) _
    (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) ?_ ?_ ?_⟩
  · intro h
    have := congrFun h (Sum.inl i0)
    simp [X, hune] at this
  · rw [hcast, hX]
    ext i
    simp
  · rw [hcast, hY]
    ext i
    simp

end OMA.P_mo_311259_c2

theorem OMA.solution : type_of% @OMA.S_mo_311259_c2.main := by
  intro d hd
  exact OMA.P_mo_311259_c2.main_aux d hd
