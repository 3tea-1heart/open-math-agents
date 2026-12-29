import OMAStatements.S_mo_441200_c2

namespace OMA.P_mo_441200_c2
open LieAlgebra Matrix

/-! ### The dimension of `so n` is never 8 -/

/-- Skew-symmetric matrices are determined by the entries above the diagonal. -/
def soEquiv (n : ℕ) : LieAlgebra.Orthogonal.so (Fin n) ℂ ≃ₗ[ℂ]
    ({p : Fin n × Fin n // p.1 < p.2} → ℂ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' A B := rfl
  map_smul' c A := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
      if h : j < i then - f ⟨(j, i), h⟩ else 0, by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    simp only [transpose_apply, of_apply, neg_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp
    · simp [h, h.not_gt]⟩
  left_inv A := by
    have hA := (LieAlgebra.Orthogonal.mem_so _ _ _).1 A.2
    have hA' : ∀ i j, A.1 j i = - A.1 i j := fun i j => congrFun (congrFun hA i) j
    apply Subtype.ext
    ext i j
    simp only [of_apply]
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h
      have := hA' i i
      simp only [lt_irrefl, dite_false]
      linear_combination (-1/2 : ℂ) * this
    · simp only [h.not_gt, h, dite_false, dite_true]
      rw [hA' j i]
  right_inv f := by
    ext ⟨⟨i, j⟩, h⟩
    have h' : i < j := h
    simp [h']

lemma finrank_so_ne (n : ℕ) : Module.finrank ℂ (LieAlgebra.Orthogonal.so (Fin n) ℂ) ≠ 8 := by
  have h0 : Module.finrank ℂ (LieAlgebra.Orthogonal.so (Fin n) ℂ) =
      Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
    rw [(soEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [h0]
  rcases lt_or_ge n 5 with h | h
  · interval_cases n <;> decide
  · have h5 : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
    have := Fintype.card_le_of_injective
      (fun p : {p : Fin 5 × Fin 5 // p.1 < p.2} =>
        (⟨(Fin.castLE h p.1.1, Fin.castLE h p.1.2), by
          have h' : p.1.1.val < p.1.2.val := p.2
          exact h'⟩ : {p : Fin n × Fin n // p.1 < p.2}))
      (by
        rintro ⟨⟨a, b⟩, hp⟩ ⟨⟨c, d⟩, hq⟩ hpq
        have h1 : a.val = c.val := congrArg (fun q => q.1.1.val) hpq
        have h2 : b.val = d.val := congrArg (fun q => q.1.2.val) hpq
        obtain rfl := Fin.ext h1
        obtain rfl := Fin.ext h2
        rfl)
    omega

/-! ### `sl 3` -/

abbrev N := ZMod 3
abbrev M := Matrix N N ℂ
abbrev L := LieAlgebra.SpecialLinear.sl N ℂ

lemma mem_sl (A : M) : A ∈ L ↔ A.trace = 0 := Iff.rfl

lemma finrank_L : Module.finrank ℂ L = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap N ℂ ℂ)
  have hs : LinearMap.range (Matrix.traceLinearMap N ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Matrix.single 0 0 c, by simp [Matrix.trace_single_eq_same]⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_matrix] at h
  have h3 : Fintype.card N = 3 := ZMod.card 3
  rw [h3] at h
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap N ℂ ℂ)) = 8
  simp at h
  omega

/-- An ideal, seen as a space of matrices. -/
def J (I : LieIdeal ℂ L) : Submodule ℂ M where
  carrier := {A | ∃ h : A.trace = 0, (⟨A, h⟩ : L) ∈ I}
  zero_mem' := ⟨Matrix.trace_zero _ _, I.zero_mem⟩
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨by rw [Matrix.trace_add, hA, hB, add_zero], I.add_mem hA' hB'⟩
  smul_mem' := by
    rintro c A ⟨hA, hA'⟩
    exact ⟨by rw [Matrix.trace_smul, hA, smul_zero], I.smul_mem c hA'⟩

lemma mem_J {I : LieIdeal ℂ L} {A : M} : A ∈ J I ↔ ∃ h : A.trace = 0, (⟨A, h⟩ : L) ∈ I := Iff.rfl

lemma J_lie {I : LieIdeal ℂ L} {A X : M} (hA : A ∈ J I) (hX : X.trace = 0) :
    X * A - A * X ∈ J I := by
  obtain ⟨h, hI⟩ := mem_J.1 hA
  have := lie_mem_right ℂ L I ⟨X, hX⟩ ⟨A, h⟩ hI
  exact mem_J.2 ⟨_, this⟩

lemma tr_single {i j : N} (h : i ≠ j) : (Matrix.single i j (1 : ℂ)).trace = 0 :=
  Matrix.trace_single_eq_of_ne _ _ _ h

lemma J_offdiag {I : LieIdeal ℂ L} {A : M} (hA : A ∈ J I) {i j : N} (h : i ≠ j)
    (hij : A j i ≠ 0) : Matrix.single i j (1 : ℂ) ∈ J I := by
  have h2 := J_lie (J_lie hA (tr_single h)) (tr_single h)
  have hz : Matrix.single i j (1 : ℂ) * Matrix.single i j (1 : ℂ) = 0 := by
    simp [Matrix.single_mul_single_of_ne, h.symm]
  have hm : Matrix.single i j (1 : ℂ) * A * Matrix.single i j (1 : ℂ) =
      A j i • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.single_mul_mul_single, Matrix.smul_single]; simp
  have e : Matrix.single i j (1 : ℂ) * (Matrix.single i j (1 : ℂ) * A - A * Matrix.single i j (1 : ℂ))
      - (Matrix.single i j (1 : ℂ) * A - A * Matrix.single i j (1 : ℂ)) * Matrix.single i j (1 : ℂ)
      = (-2 * A j i) • Matrix.single i j (1 : ℂ) := by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, hz, hm, mul_assoc A, hz, mul_smul, neg_smul,
      two_smul]
    simp
    abel
  rw [e] at h2
  exact (Submodule.smul_mem_iff _ (by simpa using hij)).1 h2

lemma J_diag {I : LieIdeal ℂ L} {A : M} (hA : A ∈ J I) (hd : ∀ i j, i ≠ j → A i j = 0)
    {i j : N} (h : i ≠ j) (hij : A i i ≠ A j j) : Matrix.single i j (1 : ℂ) ∈ J I := by
  have h2 := J_lie hA (tr_single h)
  have e : Matrix.single i j (1 : ℂ) * A - A * Matrix.single i j (1 : ℂ)
      = (A j j - A i i) • Matrix.single i j (1 : ℂ) := by
    have hA' : A = Matrix.diagonal (fun i => A i i) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, hd a b hab]
    rw [hA']
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.single_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs with hab
    · obtain ⟨rfl, rfl⟩ := hab; ring
    · ring
  rw [e] at h2
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.2 hij.symm)).1 h2

lemma J_row {I : LieIdeal ℂ L} {i j k : N} (h : i ≠ j) (hk : i ≠ k)
    (hA : Matrix.single i j (1 : ℂ) ∈ J I) : Matrix.single i k (1 : ℂ) ∈ J I := by
  by_cases hjk : j = k
  · subst hjk; exact hA
  have h2 := J_lie hA (tr_single hjk)
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hk.symm, zero_sub] at h2
  simpa using h2

lemma J_col {I : LieIdeal ℂ L} {i j k : N} (h : i ≠ j) (hk : k ≠ j)
    (hA : Matrix.single i j (1 : ℂ) ∈ J I) : Matrix.single k j (1 : ℂ) ∈ J I := by
  by_cases hik : k = i
  · subst hik; exact hA
  have h2 := J_lie hA (tr_single hik)
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hk.symm, sub_zero] at h2
  simpa using h2

lemma J_all {I : LieIdeal ℂ L} {i j : N} (h : i ≠ j)
    (hA : Matrix.single i j (1 : ℂ) ∈ J I) (k l : N) (hkl : k ≠ l) :
    Matrix.single k l (1 : ℂ) ∈ J I := by
  by_cases hk : k = j
  · subst hk
    exact J_row h.symm hkl (J_offdiag hA h.symm (by simp))
  · exact J_row hk hkl (J_col h hk hA)

lemma J_top {I : LieIdeal ℂ L} {i j : N} (h : i ≠ j)
    (hA : Matrix.single i j (1 : ℂ) ∈ J I) (B : M) (hB : B.trace = 0) : B ∈ J I := by
  have ho := J_all h hA
  have hd : ∀ k : N, Matrix.single k k (1 : ℂ) - Matrix.single 0 0 (1 : ℂ) ∈ J I := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have h2 := J_lie (ho 0 k (Ne.symm hk)) (tr_single hk)
      simpa using h2
  have e : B = ∑ k, ∑ l, (if k = l then B k k • (Matrix.single k k (1 : ℂ) - Matrix.single 0 0 1)
      else B k l • Matrix.single k l (1 : ℂ)) := by
    have e1 : ∀ k l, (if k = l then B k k • (Matrix.single k k (1 : ℂ) - Matrix.single 0 0 1)
      else B k l • Matrix.single k l (1 : ℂ)) =
        Matrix.single k l (B k l) - (if k = l then B k k • Matrix.single 0 0 (1 : ℂ) else 0) := by
      intro k l
      split_ifs with hkl
      · subst hkl; simp [smul_sub, Matrix.smul_single]
      · simp [Matrix.smul_single]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_smul]
    have : ∑ k, B k k = 0 := hB
    rw [this, zero_smul, sub_zero]
    exact Matrix.matrix_eq_sum_single B
  rw [e]
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  split_ifs with hkl
  · exact Submodule.smul_mem _ _ (hd k)
  · exact Submodule.smul_mem _ _ (ho k l hkl)

lemma exists_ne_of_ne_bot {I : LieIdeal ℂ L} (hI : I ≠ ⊥) : ∃ A : L, A ∈ I ∧ A ≠ 0 := by
  by_contra h
  push Not at h
  exact hI ((LieSubmodule.eq_bot_iff I).2 h)

lemma simple_L : LieAlgebra.IsSimple ℂ L where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    obtain ⟨⟨A, hA⟩, hAI, hA0⟩ := exists_ne_of_ne_bot hI
    have hA0' : A ≠ 0 := fun h => hA0 (Subtype.ext h)
    have hAJ : A ∈ J I := mem_J.2 ⟨hA, hAI⟩
    have key : ∃ i j : N, i ≠ j ∧ Matrix.single i j (1 : ℂ) ∈ J I := by
      by_cases hd : ∀ i j, i ≠ j → A i j = 0
      · by_contra hcon
        push Not at hcon
        have hc : ∀ i j, A i i = A j j := by
          intro i j
          by_contra hij
          have hne : i ≠ j := fun h => hij (by rw [h])
          exact hcon i j hne (J_diag hAJ hd hne hij)
        have ht : ∑ k, A k k = 0 := hA
        have h3 : (3 : ℂ) * A 0 0 = 0 := by
          rw [← ht, Finset.sum_congr rfl (fun k _ => hc k 0)]
          simp [ZMod.card]
        apply hA0'
        ext i j
        by_cases hij : i = j
        · subst hij; rw [hc i 0]; simpa using h3
        · exact hd i j hij
      · push Not at hd
        obtain ⟨i, j, hij, h⟩ := hd
        exact ⟨j, i, hij.symm, J_offdiag hAJ hij.symm h⟩
    obtain ⟨i, j, hij, h⟩ := key
    rw [eq_top_iff]
    rintro ⟨B, hB⟩ -
    exact (mem_J.1 (J_top hij h B hB)).2
  non_abelian h := by
    have h1 := h.trivial (⟨Matrix.single 0 1 1, tr_single (by decide)⟩ : L)
      (⟨Matrix.single 1 0 1, tr_single (by decide)⟩ : L)
    have h2 : Matrix.single (0 : N) (1 : N) (1 : ℂ) * Matrix.single 1 0 1
        - Matrix.single 1 0 1 * Matrix.single 0 1 1 = 0 := congrArg Subtype.val h1
    have h3 := congrFun (congrFun h2 0) 0
    simp at h3

/-! ### The basis -/

section weyl
variable (χ : AddChar (ZMod 3) ℂ)

/-- The symmetrised products of the shift and clock matrices. -/
def W (u : N × N) : M := Matrix.of fun i j => if i = j + u.1 then χ (u.2 * j + 2 * u.1 * u.2) else 0

lemma W_mul (u v : N × N) : W χ u * W χ v = χ (u.1 * v.2 - u.2 * v.1) • W χ (u + v) := by
  ext i j
  simp only [W, Matrix.mul_apply, of_apply, Matrix.smul_apply, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [Finset.sum_eq_single (j + v.1), if_pos (rfl : j + v.1 = j + v.1)]
  · have : (i = j + v.1 + u.1) ↔ (i = j + (u.1 + v.1)) := by rw [add_assoc, add_comm v.1]
    by_cases h : i = j + (u.1 + v.1)
    · rw [if_pos (this.2 h), if_pos h, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]
      congr 1
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (-(u.1 * v.2)) * h3
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; simp
  · intro b _ hb
    rw [if_neg hb, mul_zero]
  · simp

end weyl

/-- The standard additive character of `ZMod 3`. -/
noncomputable abbrev χ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

lemma tr_W (w : N × N) : (W χ w).trace = if w = 0 then 3 else 0 := by
  obtain ⟨a, b⟩ := w
  simp only [Matrix.trace, Matrix.diag, W, of_apply]
  by_cases ha : a = 0
  · subst ha
    have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 3)
    have e : ∀ i : N, (if i = i + 0 then χ (b * i + 2 * 0 * b) else 0) = χ (i * b) := by
      intro i
      rw [if_pos (add_zero i).symm]
      congr 1; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), h]
    by_cases hb : b = 0
    · subst hb; simp [ZMod.card]
    · have : ((0 : N), b) ≠ 0 := fun h => hb (congrArg Prod.snd h)
      rw [if_neg hb, if_neg this]; simp
  · have : (a, b) ≠ 0 := fun h => ha (congrArg Prod.fst h)
    rw [if_neg this]
    refine Finset.sum_eq_zero fun i _ => if_neg fun h => ha ?_
    simpa using h

noncomputable def δ : ℂ := χ 1 - χ (-1)

lemma δ_ne : δ ≠ 0 := by
  intro h
  have := ZMod.injective_stdAddChar (N := 3) (sub_eq_zero.1 h)
  exact absurd this (by decide)

abbrev Idx := {v : N × N // v ≠ 0}

noncomputable def x (v : Idx) : L :=
  ⟨δ⁻¹ • W χ v.1, by
    rw [mem_sl, Matrix.trace_smul, tr_W, if_neg v.2, smul_zero]⟩

lemma x_indep : LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  have h1 : ∑ v, g v • (δ⁻¹ • W χ v.1) = 0 := by
    have := congrArg (L.subtype : L → M) hg
    rw [map_sum] at this
    simpa [x] using this
  have h2 := congrArg (fun A => (W χ (-u.1) * A).trace) h1
  simp only [Finset.mul_sum, Matrix.mul_smul, W_mul, Matrix.trace_sum, Matrix.trace_smul, tr_W,
    mul_zero, Matrix.trace_zero, smul_eq_mul] at h2
  rw [Finset.sum_eq_single u] at h2
  · have hc : χ ((-u.1).1 * u.1.2 - (-u.1).2 * u.1.1) ≠ 0 :=
      (AddChar.val_isUnit χ _).ne_zero
    have := δ_ne
    rw [neg_add_cancel, if_pos rfl] at h2
    generalize χ ((-u.1).1 * u.1.2 - (-u.1).2 * u.1.1) = c at hc h2
    simpa [hc, this] using h2
  · intro v _ hv
    rw [if_neg]
    · simp
    · intro h
      exact hv (Subtype.ext (neg_add_eq_zero.1 h).symm)
  · simp

noncomputable def xb : Module.Basis Idx ℂ L :=
  haveI : Nonempty Idx := ⟨⟨(1, 0), by decide⟩⟩
  basisOfLinearIndependentOfCardEqFinrank x_indep (by rw [finrank_L]; decide)

lemma xb_apply (v : Idx) : xb v = x v := by
  simp [xb]

lemma x_lie (u v : Idx) : (⁅x u, x v⁆ : L).1 =
    ((χ (u.1.1 * v.1.2 - u.1.2 * v.1.1) - χ (-(u.1.1 * v.1.2 - u.1.2 * v.1.1))) * δ⁻¹) •
      (δ⁻¹ • W χ (u.1 + v.1)) := by
  change (δ⁻¹ • W χ u.1) * (δ⁻¹ • W χ v.1) - (δ⁻¹ • W χ v.1) * (δ⁻¹ • W χ u.1) = _
  have e : v.1.1 * u.1.2 - v.1.2 * u.1.1 = -(u.1.1 * v.1.2 - u.1.2 * v.1.1) := by ring
  simp only [Matrix.smul_mul, Matrix.mul_smul, W_mul, add_comm v.1 u.1, e, smul_smul, ← sub_smul]
  congr 1; ring

lemma x_table (u v : Idx) : ⁅x u, x v⁆ = 0 ∨ ∃ k, ⁅x u, x v⁆ = x k ∨ ⁅x u, x v⁆ = -x k := by
  have h := x_lie u v
  have hs : ∀ s : ZMod 3, s = 0 ∨ s = 1 ∨ s = -1 := by decide
  by_cases h0 : u.1 + v.1 = 0
  · left
    apply Subtype.ext
    have e : v.1 = -u.1 := (neg_eq_of_add_eq_zero_right h0).symm
    have e2 : u.1.1 * v.1.2 - u.1.2 * v.1.1 = 0 := by rw [e, Prod.snd_neg, Prod.fst_neg]; ring
    rw [h, e2]; simp
  rcases hs (u.1.1 * v.1.2 - u.1.2 * v.1.1) with hc | hc | hc
  · left
    apply Subtype.ext
    rw [h, hc]; simp
  · right
    refine ⟨⟨_, h0⟩, Or.inl (Subtype.ext ?_)⟩
    rw [h, hc]
    change (δ * δ⁻¹) • _ = _
    rw [mul_inv_cancel₀ δ_ne, one_smul]; rfl
  · right
    refine ⟨⟨_, h0⟩, Or.inr (Subtype.ext ?_)⟩
    have e : χ (-1) - χ (- -1) = -δ := by rw [neg_neg, δ]; ring
    rw [h, hc, e, neg_mul, mul_inv_cancel₀ δ_ne, neg_smul, one_smul]; rfl

end OMA.P_mo_441200_c2

open OMA.P_mo_441200_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_441200_c2.main := by
  refine ⟨L, inferInstance, inferInstance, ?_, simple_L, ?_, ?_⟩
  · exact Module.finite_of_finrank_pos (by rw [finrank_L]; norm_num)
  · intro n
    refine ⟨fun e => finrank_so_ne n ?_⟩
    rw [← e.toLinearEquiv.finrank_eq, finrank_L]
  · refine ⟨Fintype.card Idx, xb.reindex (Fintype.equivFin Idx), ?_⟩
    intro i j
    simp only [Module.Basis.reindex_apply, xb_apply]
    rcases x_table ((Fintype.equivFin Idx).symm i) ((Fintype.equivFin Idx).symm j) with h | ⟨k, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fintype.equivFin Idx k, by simpa using h⟩
