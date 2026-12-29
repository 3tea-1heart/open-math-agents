import OMAStatements.S_mo_290828_c2
open MeasureTheory ProbabilityTheory Filter Topology
open OMA.S_mo_290828_c2

namespace OMA.P_mo_290828_c2

/-- The largest eigenvalue of a nonnegative symmetric matrix lies between the row sum bounds. -/
lemma eig_bounds {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hs : A.IsSymm)
    (h0 : ∀ i j, 0 ≤ A i j) (a b : ℝ) (ha : ∀ i, a ≤ ∑ j, A i j) (hb : ∀ i, ∑ j, A i j ≤ b) :
    a ≤ largestEigenvalue A ∧ largestEigenvalue A ≤ b := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  have hne : (spectrum ℝ A).Nonempty := by
    rw [hH.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  constructor
  · have hle : ∀ x ∈ spectrum ℝ A, x ≤ sSup (spectrum ℝ A) := fun x hx =>
      le_csSup hfin.bddAbove hx
    set M := sSup (spectrum ℝ A) with hM
    have hpsd : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) M - A).PosSemidef := by
      rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
      constructor
      · refine Matrix.IsHermitian.sub ?_ hH
        rw [Matrix.algebraMap_eq_diagonal]
        exact Matrix.isHermitian_diagonal _
      · rw [← spectrum.singleton_sub_eq]
        rintro x ⟨u, hu, v, hv, rfl⟩
        rw [Set.mem_singleton_iff] at hu
        subst hu
        have := hle v hv
        simpa using this
    have h1 := hpsd.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
    have h2 : ∀ i, (Matrix.mulVec (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) M - A)
        (fun _ => (1 : ℝ))) i = M - ∑ j, A i j := by
      intro i
      rw [Matrix.sub_mulVec]
      simp [Matrix.mulVec, dotProduct, Matrix.algebraMap_matrix_apply]
    have h3 : 0 ≤ ∑ i, (M - ∑ j, A i j) := by
      simpa [dotProduct, h2] using h1
    have h4 : ∑ i : Fin n, (M - ∑ j, A i j) ≤ ∑ i : Fin n, (M - a) :=
      Finset.sum_le_sum fun i _ => by linarith [ha i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    have h5 : (0 : ℝ) < n := by exact_mod_cast hn
    change a ≤ M
    by_contra hc
    push Not at hc
    nlinarith
  · refine csSup_le hne fun x hx => ?_
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hx
    obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
    have hv1 : ∀ i, ∑ j, A i j * v j = x * v i := by
      intro i
      have := congrFun hv.apply_eq_smul i
      simpa [Matrix.mulVec, dotProduct] using this
    obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v i|)
    have hpos : 0 < |v i| := by
      rcases (abs_nonneg (v i)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hv.2
        funext j
        have := hi j
        rw [← h] at this
        simpa using this
    have h1 : x * |v i| ≤ b * |v i| := by
      calc x * |v i| ≤ |x| * |v i| := by gcongr; exact le_abs_self x
        _ = |∑ j, A i j * v j| := by rw [hv1, abs_mul]
        _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, A i j * |v i| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (h0 i j)]
          exact mul_le_mul_of_nonneg_left (hi j) (h0 i j)
        _ = (∑ j, A i j) * |v i| := by rw [Finset.sum_mul]
        _ ≤ b * |v i| := by gcongr; exact hb i
    exact le_of_mul_le_mul_right h1 hpos

/-- The ordered pair with entries `i` and `j`. -/
def pr {n : ℕ} (i : Fin n) (j : {j : Fin n // j ≠ i}) : {e : Fin n × Fin n // e.1 < e.2} :=
  if h : i < j.1 then ⟨(i, j.1), h⟩ else ⟨(j.1, i), lt_of_le_of_ne (not_lt.mp h) j.2⟩

lemma pr_inj {n : ℕ} (i : Fin n) : Function.Injective (pr i) := by
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  unfold pr at h
  split_ifs at h with h1 h2 h2 <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at h ⊢
  · exact h.2
  · exact absurd h.1.symm hk
  · exact absurd h.1 hj
  · exact h.1

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : Set.Icc (0 : ℝ) 1} {n : ℕ} {X : Ω → Matrix (Fin n) (Fin n) ℝ}

lemma pr_val (h : IsSymmetricBernoulli P p X) (i : Fin n) (j : {j : Fin n // j ≠ i}) (ω : Ω) :
    X ω (pr i j).1.1 (pr i j).1.2 = X ω i j.1 := by
  unfold pr
  split_ifs
  · rfl
  · exact (h.symm ω).apply _ _

lemma ae01 (h : IsSymmetricBernoulli P p X) (e : {e : Fin n × Fin n // e.1 < e.2}) :
    ∀ᵐ ω ∂P, X ω e.1.1 e.1.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [(h.law _ _ e.2).ae_iff (p := fun x => x ∈ Set.Icc (0 : ℝ) 1)
    (measurableSet_Icc.mem)]
  rw [ae_iff, bernoulliMeasure_def]
  simp

lemma sg (h : IsSymmetricBernoulli P p X) (e : {e : Fin n × Fin n // e.1 < e.2}) :
    HasSubgaussianMGF (fun ω => X ω e.1.1 e.1.2 - (p : ℝ)) (1 / 4) P := by
  have h1 := hasSubgaussianMGF_of_mem_Icc (h.law _ _ e.2).aemeasurable (ae01 h e)
  have h2 : ∫ ω, X ω e.1.1 e.1.2 ∂P = p := by
    rw [(h.law _ _ e.2).integral_eq, integral_bernoulliMeasure]
    simp
  rw [h2] at h1
  convert h1 using 1
  ext
  norm_num

lemma tail (h : IsSymmetricBernoulli P p X) (i : Fin n) (δ : ℝ) (hδ : 0 ≤ δ) :
    P {ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ))}
      ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / (n / 2))) ∧
    P {ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, ((p : ℝ) - X ω i j.1)}
      ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / (n / 2))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hexp : Real.exp (-δ ^ 2 / (2 * ((∑ _j : {j : Fin n // j ≠ i}, (1 / 4 : NNReal) : NNReal) : ℝ)))
      ≤ Real.exp (-δ ^ 2 / (n / 2)) ∨ n = 1 := by
    by_cases h1 : n = 1
    · exact Or.inr h1
    left
    have hc : ((∑ _j : {j : Fin n // j ≠ i}, (1 / 4 : NNReal) : NNReal) : ℝ) = (n - 1) / 4 := by
      have : 1 ≤ n := i.pos
      have hcard : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
        simp [Fintype.card_subtype_compl]
      rw [Finset.sum_const, Finset.card_univ, hcard, NNReal.coe_nsmul, nsmul_eq_mul,
        Nat.cast_sub this]
      push_cast
      ring
    rw [hc]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := i.pos; omega)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hind := (h.indep.precomp (pr_inj i))
  have key : ∀ Y : {j : Fin n // j ≠ i} → Ω → ℝ, iIndepFun Y P →
      (∀ j, HasSubgaussianMGF (Y j) (1 / 4) P) →
      P {ω | δ ≤ ∑ j, Y j ω} ≤ ENNReal.ofReal (Real.exp (-δ ^ 2 / (n / 2))) := by
    intro Y hY hsY
    rcases hexp with hexp | h1
    · have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY (s := Finset.univ)
        (fun j _ => hsY j) hδ
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
      exact this.trans hexp
    · subst h1
      have : IsEmpty {j : Fin 1 // j ≠ i} := ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
      rcases hδ.eq_or_lt with h0 | h0
      · subst h0
        simp
      · simp [not_le.mpr h0]
  constructor
  · refine key (fun j ω => X ω i j.1 - (p : ℝ)) ?_ ?_
    · have := hind.comp (fun _ x => x - (p : ℝ)) (fun _ => by fun_prop)
      simpa only [Function.comp_def, pr_val h] using this
    · intro j
      simpa only [pr_val h] using sg h (pr i j)
  · refine key (fun j ω => (p : ℝ) - X ω i j.1) ?_ ?_
    · have := hind.comp (fun _ x => (p : ℝ) - x) (fun _ => by fun_prop)
      simpa only [Function.comp_def, pr_val h] using this
    · intro j
      have := (sg h (pr i j)).neg
      simp only [pr_val h] at this
      convert this using 1
      funext ω
      simp

lemma bound (h : IsSymmetricBernoulli P p X) (ε : ℝ) (hε : 0 < ε) (hn : 2 ≤ ε * n) :
    P {ω | ε ≤ |largestEigenvalue (X ω) / n - (p : ℝ)|}
      ≤ ENNReal.ofReal (n * (2 * Real.exp (-(ε ^ 2 / 2 * n)))) := by
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; norm_num at hn
    · exact h0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hp0 := p.2.1
  have hp1 := p.2.2
  have hae : ∀ᵐ ω ∂P, ∀ e : {e : Fin n × Fin n // e.1 < e.2},
      X ω e.1.1 e.1.2 ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mpr (ae01 h)
  set δ := ε * n / 2 with hδ
  have hsub : P {ω | ε ≤ |largestEigenvalue (X ω) / n - (p : ℝ)|} ≤
      P (⋃ i : Fin n, ({ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ))} ∪
        {ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, ((p : ℝ) - X ω i j.1)})) := by
    apply measure_mono_ae
    filter_upwards [hae] with ω hω hE
    by_contra hc
    have hc' : ∀ i : Fin n, ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ)) < δ ∧
        ∑ j : {j : Fin n // j ≠ i}, ((p : ℝ) - X ω i j.1) < δ := by
      intro i
      have h1 : ω ∉ ⋃ i : Fin n, ({ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ))} ∪
        {ω | δ ≤ ∑ j : {j : Fin n // j ≠ i}, ((p : ℝ) - X ω i j.1)}) := hc
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at h1
      exact h1 i
    have hrow : ∀ i, ∑ j, X ω i j = 1 - p + n * p +
        ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ)) := by
      intro i
      have h1 : ∑ j, (X ω i j - (p : ℝ)) = (X ω i i - p) +
          ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ)) :=
        Fintype.sum_eq_add_sum_subtype_ne _ i
      rw [Finset.sum_sub_distrib, h.diag] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hneg : ∀ i : Fin n, ∑ j : {j : Fin n // j ≠ i}, ((p : ℝ) - X ω i j.1) =
        - ∑ j : {j : Fin n // j ≠ i}, (X ω i j.1 - (p : ℝ)) := by
      intro i
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h0 : ∀ i j, 0 ≤ X ω i j := by
      intro i j
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hω ⟨(i, j), hij⟩).1
      · subst hij; rw [h.diag]; exact zero_le_one
      · rw [← (h.symm ω).apply]; exact (hω ⟨(j, i), hij⟩).1
    have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
    obtain ⟨i1, hi1⟩ := Finite.exists_max (fun i => ∑ j, X ω i j)
    obtain ⟨i2, hi2⟩ := Finite.exists_min (fun i => ∑ j, X ω i j)
    obtain ⟨hl, hu⟩ := eig_bounds hnpos (X ω) (h.symm ω) h0 _ _ hi2 hi1
    have e1 := (hc' i1).1
    have e2 := (hc' i2).2
    rw [hneg] at e2
    have r1 := hrow i1
    have r2 := hrow i2
    have hE' : ε ≤ |largestEigenvalue (X ω) / n - (p : ℝ)| := hE
    apply absurd hE'
    rw [not_le, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnR]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnR]
      nlinarith
  refine hsub.trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hδ0 : 0 ≤ δ := by positivity
  have hex : -δ ^ 2 / ((n : ℝ) / 2) = -(ε ^ 2 / 2 * n) := by
    rw [hδ]; field_simp
  calc _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * Real.exp (-(ε ^ 2 / 2 * n))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (measure_union_le _ _).trans ?_
        have := tail h i δ hδ0
        rw [hex] at this
        rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        exact add_le_add this.1 this.2
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul hnR.le, ENNReal.ofReal_natCast]

end

end OMA.P_mo_290828_c2

open OMA.P_mo_290828_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_290828_c2.main := by
  intro p Ω _ P _ X hX ε hε
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.exp (-(ε ^ 2 / 2 * n)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hc : 0 < ε ^ 2 / 2 := by positivity
    have h2 : Tendsto (fun n : ℕ => ε ^ 2 / 2 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have h3 := (h1.comp h2).const_mul (4 / ε ^ 2)
    rw [mul_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp, pow_one]
    field_simp
    ring
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le) ?_
  have h2 : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h2.eventually_ge_atTop 2] with n hn
  exact bound (hX n) ε hε hn
