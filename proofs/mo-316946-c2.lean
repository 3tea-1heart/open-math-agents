import OMAStatements.S_mo_316946_c2

namespace OMA.P_mo_316946_c2

open OMA.S_mo_316946_c2 InnerProductSpace ComplexConjugate Finset

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable orthonormal system with trivial orthogonal complement. -/
lemma exists_seq [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ e : ℕ → H, Orthonormal ℂ e ∧ ∀ x : H, (∀ n, ⟪e n, x⟫_ℂ = 0) → x = 0 := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hc : Countable w := by
    have h := Set.PairwiseDisjoint.countable_of_isOpen (α := H) (ι := w)
      (s := fun i => Metric.ball (b i) (1 / 2)) (a := Set.univ) ?_ ?_ ?_
    · exact Set.countable_univ_iff.mp h
    · intro i _ j _ hij
      apply Metric.ball_disjoint_ball
      have h1 : ‖b i - b j‖ ^ 2 = 2 := by
        have := @norm_sub_sq ℂ H _ _ _ (b i) (b j)
        rw [this, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
        norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (b i - b j)]
    · intro i _
      exact Metric.isOpen_ball
    · intro i _
      exact ⟨b i, Metric.mem_ball_self (by norm_num)⟩
  have hi : Infinite w := by
    by_contra hf
    rw [not_infinite_iff_finite] at hf
    apply hH
    have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    have h := b.dense_span
    rw [IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)] at h
    rw [h] at hfd
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H))
  obtain ⟨φ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  refine ⟨fun n => b (φ n), b.orthonormal.comp φ φ.injective, fun x hx => ?_⟩
  have h0 : b.repr x = 0 := by
    ext i
    rw [b.repr_apply_apply]
    simpa using hx (φ.symm i)
  simpa using h0

lemma mul_conj_norm (x y : H) : ⟪x, y⟫_ℂ * ⟪y, x⟫_ℂ = ((‖⟪y, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm x y, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The case `k = 1`. -/
lemma case_one (T : H →L[ℂ] H) : Lambda 1 (T + ContinuousLinearMap.adjoint T) =
    {z : ℂ | ∃ lam ∈ Lambda 1 T, z = lam + conj lam} := by
  have hs : ∀ j r : {n : ℕ // (n : ℕ∞) < 1}, j = r := by
    rintro ⟨j, hj⟩ ⟨r, hr⟩
    have h1 : j = 0 := by simpa using hj
    have h2 : r = 0 := by simpa using hr
    simp [h1, h2]
  have key : ∀ x : H, ⟪x, (T + ContinuousLinearMap.adjoint T) x⟫_ℂ = ⟪x, T x⟫_ℂ + conj ⟪x, T x⟫_ℂ := by
    intro x
    rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  have i0 : {n : ℕ // (n : ℕ∞) < 1} := ⟨0, by simp⟩
  ext z
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨⟪f i0, T (f i0)⟫_ℂ, ⟨f, hf, fun j r => ?_⟩, ?_⟩
    · rw [hs j i0, hs r i0, if_pos rfl]
    · have := h i0 i0
      rw [if_pos rfl, key] at this
      exact this.symm
  · rintro ⟨lam, ⟨f, hf, h⟩, rfl⟩
    refine ⟨f, hf, fun j r => ?_⟩
    have := h i0 i0
    rw [if_pos rfl] at this
    rw [hs j i0, hs r i0, if_pos rfl, key, this]

/-- The orthogonal projection onto the span of `e 0, ..., e (K-1)`. -/
noncomputable def P (e : ℕ → H) (K : ℕ) : H →L[ℂ] H := ∑ n ∈ range K, rankOne ℂ (e n) (e n)

lemma inner_P (e : ℕ → H) (K : ℕ) (x y : H) :
    ⟪x, P e K y⟫_ℂ = ∑ n ∈ range K, ⟪x, e n⟫_ℂ * ⟪e n, y⟫_ℂ := by
  simp [P, inner_sum, inner_smul_right, mul_comm]

lemma adj_P (e : ℕ → H) (K : ℕ) : ContinuousLinearMap.adjoint (P e K) = P e K := by
  simp [P, map_sum]

/-- Finite `k ≥ 2`. -/
lemma case_fin (e : ℕ → H) (he : Orthonormal ℂ e) (K : ℕ) (hK : 2 ≤ K) :
    ∃ T : H →L[ℂ] H, (2 : ℂ) ∈ Lambda K (T + ContinuousLinearMap.adjoint T) ∧
      ∀ lam ∈ Lambda K T, (2 : ℂ) ≠ lam + conj lam := by
  set A : H →L[ℂ] H := rankOne ℂ (e 0) (e 0) with hA
  have iA : ∀ x y, ⟪x, A y⟫_ℂ = ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ := by
    intro x y
    simp [hA, inner_smul_right, mul_comm]
  have aA : ContinuousLinearMap.adjoint A = A := by simp [hA]
  refine ⟨P e K + Complex.I • A, ?_, ?_⟩
  · have hsum : (P e K + Complex.I • A) + ContinuousLinearMap.adjoint (P e K + Complex.I • A)
        = (2 : ℂ) • P e K := by
      rw [map_add, adj_P, map_smulₛₗ, aA, Complex.conj_I, two_smul]
      module
    rw [hsum]
    refine ⟨fun n => e n.1, he.comp _ Subtype.val_injective, fun j r => ?_⟩
    have hj : j.1 < K := by exact_mod_cast j.2
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_P,
      Finset.sum_eq_single_of_mem j.1 (Finset.mem_range.mpr hj)]
    · rw [orthonormal_iff_ite.mp he, orthonormal_iff_ite.mp he]
      by_cases h : j = r
      · simp [h]
      · have h' : r.1 ≠ j.1 := fun h' => h (Subtype.ext h'.symm)
        simp [h, h']
    · intro n _ hn
      rw [he.2 hn, mul_zero]
  · rintro lam ⟨f, hf, h⟩ h2
    have hre : lam.re = 1 := by
      have := congrArg Complex.re h2
      simp at this
      linarith
    let g : Fin K → H := fun j => f ⟨j.1, by exact_mod_cast j.2⟩
    have hg : Orthonormal ℂ g := hf.comp _ (fun a b hab => by
      have := congrArg Subtype.val hab
      exact Fin.ext this)
    have hT : ∀ j r : Fin K, ⟪g r, P e K (g j)⟫_ℂ + Complex.I * (⟪g r, e 0⟫_ℂ * ⟪e 0, g j⟫_ℂ) =
        if j = r then lam else 0 := by
      intro j r
      have := h ⟨j.1, by exact_mod_cast j.2⟩ ⟨r.1, by exact_mod_cast r.2⟩
      rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.smul_apply,
        inner_smul_right, iA] at this
      simpa [g, Fin.ext_iff] using this
    have hPc : ∀ j r : Fin K, conj ⟪g r, P e K (g j)⟫_ℂ = ⟪g j, P e K (g r)⟫_ℂ := by
      intro j r
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, adj_P]
    have hoff : ∀ j r : Fin K, j ≠ r → ⟪g r, e 0⟫_ℂ * ⟪e 0, g j⟫_ℂ = 0 := by
      intro j r hjr
      have h1 := hT j r
      have h3 := congrArg conj (hT r j)
      rw [if_neg hjr] at h1
      rw [if_neg hjr.symm, map_add, hPc, map_mul, map_mul, inner_conj_symm, inner_conj_symm,
        Complex.conj_I, map_zero] at h3
      have h4 : (2 * Complex.I) * (⟪g r, e 0⟫_ℂ * ⟪e 0, g j⟫_ℂ) = 0 := by
        linear_combination h1 - h3
      simpa using h4
    have hdiag : ∀ j : Fin K, (∑ n ∈ range K, ‖⟪e n, g j⟫_ℂ‖ ^ 2 = 1) ∧
        ‖⟪e 0, g j⟫_ℂ‖ ^ 2 = lam.im := by
      intro j
      have h1 := hT j j
      rw [if_pos rfl, inner_P, Finset.sum_congr rfl (fun n _ => mul_conj_norm (g j) (e n)),
        mul_conj_norm, ← Complex.ofReal_sum] at h1
      constructor
      · have := congrArg Complex.re h1
        rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, hre] at this
        linarith
      · have := congrArg Complex.im h1
        rw [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re] at this
        linarith
    have him : lam.im = 0 := by
      have h1 := hoff ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      rcases mul_eq_zero.mp h1 with h1 | h1
      · rw [← (hdiag ⟨1, by omega⟩).2, norm_inner_symm, h1]; simp
      · rw [← (hdiag ⟨0, by omega⟩).2, h1]; simp
    have hs1 : ∑ j : Fin K, ∑ n ∈ range K, ‖⟪e n, g j⟫_ℂ‖ ^ 2 = K := by
      rw [Finset.sum_congr rfl (fun j _ => (hdiag j).1)]; simp
    rw [Finset.sum_comm] at hs1
    obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun j _ => (hdiag j).2), him] at hs1
    have hle : ∑ n ∈ range M, ∑ j : Fin (M + 1), ‖⟪e (n + 1), g j⟫_ℂ‖ ^ 2 ≤ ∑ n ∈ range M, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      have := hg.sum_inner_products_le (e (n + 1)) (s := Finset.univ)
      rw [he.1] at this
      simpa [norm_inner_symm] using this
    simp at hs1 hle
    linarith

/-- `k = ∞`. -/
lemma case_top (e : ℕ → H) (he : Orthonormal ℂ e) (hc : ∀ x : H, (∀ n, ⟪e n, x⟫_ℂ = 0) → x = 0) :
    ∃ T : H →L[ℂ] H, (0 : ℂ) ∈ Lambda ⊤ (T + ContinuousLinearMap.adjoint T) ∧ Lambda ⊤ T = ∅ := by
  let R : ℕ → H →L[ℂ] H := fun n => ((1 / 2 : ℝ) ^ n : ℝ) • rankOne ℂ (e n) (e n)
  have hR : Summable R := by
    apply Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n) summable_geometric_two
    intro n
    simp [R, norm_smul, he.1 n]
  set A : H →L[ℂ] H := ∑' n, R n with hA
  have aA : ContinuousLinearMap.adjoint A = A := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hA, tsum_star]
    congr 1
    ext1 n
    simp only [R, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
    simp
  have iA : ∀ x, HasSum (fun n => (1 / 2 : ℝ) ^ n * ‖⟪e n, x⟫_ℂ‖ ^ 2) (⟪x, A x⟫_ℂ).re := by
    intro x
    have h1 := (hR.hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ x)
    have h2 := h1.mapL Complex.reCLM
    convert h2 using 1
    · ext n
      simp only [R, ContinuousLinearMap.apply_apply, innerSL_apply_apply, Complex.reCLM_apply,
        ContinuousLinearMap.smul_apply, rankOne_apply]
      rw [inner_smul_right_eq_smul, inner_smul_right, mul_comm ⟪e n, x⟫_ℂ, mul_conj_norm,
        Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rfl
  refine ⟨Complex.I • A, ?_, ?_⟩
  · have hsum : (Complex.I • A) + ContinuousLinearMap.adjoint (Complex.I • A) = 0 := by
      rw [map_smulₛₗ, aA, Complex.conj_I]
      module
    rw [hsum]
    exact ⟨fun n => e n.1, he.comp _ Subtype.val_injective, fun j r => by simp⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro lam ⟨f, hf, h⟩
    let g : ℕ → H := fun j => f ⟨j, ENat.coe_lt_top j⟩
    have hg : Orthonormal ℂ g := hf.comp _ (fun a b hab => congrArg Subtype.val hab)
    have hd : ∀ j, (⟪g j, A (g j)⟫_ℂ).re = lam.im := by
      intro j
      have := h ⟨j, ENat.coe_lt_top j⟩ ⟨j, ENat.coe_lt_top j⟩
      rw [if_pos rfl, ContinuousLinearMap.smul_apply, inner_smul_right] at this
      rw [← this, Complex.I_mul_im]
    have hpos : 0 < lam.im := by
      have h0 := iA (g 0)
      rw [hd] at h0
      have hnn : ∀ n, 0 ≤ (1 / 2 : ℝ) ^ n * ‖⟪e n, g 0⟫_ℂ‖ ^ 2 := fun n => by positivity
      refine lt_of_le_of_ne (h0.nonneg hnn) fun hz => ?_
      rw [← hz, hasSum_zero_iff_of_nonneg hnn] at h0
      have hg0 : g 0 = 0 := hc _ fun n => by
        have := congrFun h0 n
        simpa using this
      have := hg.1 0
      rw [hg0] at this
      simp at this
    have hN : ∀ N : ℕ, N * lam.im ≤ 2 := by
      intro N
      have h1 : HasSum (fun n => ∑ j ∈ range N, (1 / 2 : ℝ) ^ n * ‖⟪e n, g j⟫_ℂ‖ ^ 2)
          (∑ j ∈ range N, (⟪g j, A (g j)⟫_ℂ).re) := hasSum_sum fun j _ => iA (g j)
      rw [Finset.sum_congr rfl (fun j _ => hd j)] at h1
      have h2 := hasSum_le (fun n => ?_) h1 hasSum_geometric_two
      · simpa using h2
      · rw [← Finset.mul_sum]
        have := hg.sum_inner_products_le (e n) (s := range N)
        rw [he.1] at this
        have h3 : ∑ j ∈ range N, ‖⟪e n, g j⟫_ℂ‖ ^ 2 ≤ 1 := by
          simpa [norm_inner_symm] using this
        exact mul_le_of_le_one_right (by positivity) h3
    obtain ⟨N, hN'⟩ := exists_nat_gt (2 / lam.im)
    rw [div_lt_iff₀ hpos] at hN'
    linarith [hN N]

end OMA.P_mo_316946_c2

open OMA.P_mo_316946_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_316946_c2.main := by
  intro H _ _ _ _ hH k hk
  constructor
  · intro h
    obtain ⟨e, he, hc⟩ := exists_seq hH
    by_contra hk1
    induction k using ENat.recTopCoe with
    | top =>
      obtain ⟨T, h0, hT⟩ := case_top e he hc
      rw [h T, hT] at h0
      simp at h0
    | coe K =>
      have hK : 2 ≤ K := by
        have h1 : 1 ≤ K := by exact_mod_cast hk
        have h2 : K ≠ 1 := fun h2 => hk1 (by simp [h2])
        omega
      obtain ⟨T, h0, hT⟩ := case_fin e he K hK
      rw [h T] at h0
      obtain ⟨lam, hl, h2⟩ := h0
      exact hT lam hl h2
  · rintro rfl T
    exact case_one T
