import OMAReductions.R_finance_symmetric_body_three_copies_R1

-- Step finance-symmetric-body-three-copies.R1.H2: hypothesis H2 of reduction finance-symmetric-body-three-copies.R1
-- Credit: @chrisneeley

open MeasureTheory OMA.S_finance_symmetric_body_three_copies

private lemma uniformOn_isProbabilityMeasure {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  have hvol_pos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)
  have hvol_ne_top : volume K ≠ ⊤ := hK.1.measure_lt_top.ne
  refine ⟨?_⟩
  simp [uniformOn, Measure.smul_apply, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_ne_top]

private lemma uniformOn_ae_mem {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsConvexBody K) :
    ∀ᵐ x ∂(uniformOn K), x ∈ K := by
  rw [ae_iff, uniformOn, Measure.smul_apply]
  change (volume K)⁻¹ • (volume.restrict K) Kᶜ = 0
  rw [Measure.restrict_apply hK.1.measurableSet.compl]
  simp

theorem OMA.solution : OMA.R_finance_symmetric_body_three_copies_R1.H2 := by
  intro d K hK f hf ε δ hε hδ
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := uniformOn K
  have : IsProbabilityMeasure ν := uniformOn_isProbabilityMeasure hK
  have hν_ae : ∀ᵐ x ∂ν, x ∈ K := uniformOn_ae_mem hK
  obtain ⟨C, hC⟩ := hK.1.exists_bound_of_continuousOn hf.continuous.continuousOn
  let μ : ℝ := ∫ x, f x ∂ν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => f x - μ
  let B : ℝ := max C 0 + |μ|
  have hB_nonneg : 0 ≤ B := by positivity
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf.continuous.aestronglyMeasurable (max C 0)
      (hν_ae.mono fun x hx => (hC x hx).trans (le_max_left C 0))
  have hg_cont : Continuous g := hf.continuous.sub continuous_const
  have hg_ae_bound : ∀ᵐ x ∂ν, ‖g x‖ ≤ B := by
    refine hν_ae.mono fun x hx => ?_
    have h1 : |f x| ≤ max C 0 := by simpa [Real.norm_eq_abs] using (hC x hx).trans (le_max_left C 0)
    have h2 : |f x - μ| ≤ |f x| + |μ| := abs_sub (f x) μ
    change |f x - μ| ≤ max C 0 + |μ|
    linarith
  have hg_int : Integrable g ν := hf_int.sub (integrable_const μ)
  have hg_mean : ∫ x, g x ∂ν = 0 := by
    rw [integral_sub hf_int (integrable_const μ), integral_const]
    simp [μ]
  have hg_sq_int : Integrable (fun x => (g x) ^ 2) ν := by
    refine Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable (B ^ 2) ?_
    refine hg_ae_bound.mono fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (g x)]
    have hx' : |g x| ≤ B := by simpa [Real.norm_eq_abs] using hx
    exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hg_sq_le : ∫ x, (g x) ^ 2 ∂ν ≤ B ^ 2 := by
    calc ∫ x, (g x) ^ 2 ∂ν
        ≤ ∫ _x, B ^ 2 ∂ν := by
          refine integral_mono_ae hg_sq_int (integrable_const (B ^ 2)) ?_
          refine hg_ae_bound.mono fun x hx => ?_
          dsimp only
          rw [← sq_abs (g x)]
          have hx' : |g x| ≤ B := by simpa [Real.norm_eq_abs] using hx
          exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
      _ = B ^ 2 := by simp
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B ^ 2 / (δ * ε ^ 2))
  let N : ℕ := max N0 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N0 1)
  have hN_gt : B ^ 2 / (δ * ε ^ 2) < (N : ℝ) :=
    hN0.trans_le (Nat.cast_le.mpr (le_max_left N0 1))
  refine ⟨N, hN_pos, ?_⟩
  let P : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin N => ν)
  have hP_eval_bound : ∀ i : Fin N, ∀ᵐ z ∂P, ‖g (z i)‖ ≤ B := fun i =>
    (measurePreserving_eval (fun _ : Fin N => ν) i).quasiMeasurePreserving.ae hg_ae_bound
  have hP_prod_int : ∀ i j : Fin N, Integrable (fun z => g (z i) * g (z j)) P := by
    intro i j
    refine Integrable.of_bound
      ((hg_cont.comp (continuous_apply i)).mul (hg_cont.comp (continuous_apply j))).aestronglyMeasurable
      (B ^ 2) ?_
    filter_upwards [hP_eval_bound i, hP_eval_bound j] with z hi hj
    rw [norm_mul, sq]
    exact mul_le_mul hi hj (norm_nonneg _) hB_nonneg
  have hP_cross : ∀ i j : Fin N, i ≠ j → ∫ z, g (z i) * g (z j) ∂P = 0 := by
    intro i j hij
    let h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun k x => if k = i then g x else if k = j then g x else 1
    have hprod : (fun z : Fin N → EuclideanSpace ℝ (Fin d) => g (z i) * g (z j)) =
        (fun z => ∏ k : Fin N, h k (z k)) := by
      funext z
      rw [← Finset.mul_prod_erase Finset.univ (fun k => h k (z k)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => h k (z k))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, h k (z k) = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [h, hki, hkj]
      simp [h, hij.symm, hrest]
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hg_mean])
  have hP_diag : ∀ i : Fin N, ∫ z, g (z i) * g (z i) ∂P = ∫ x, (g x) ^ 2 ∂ν := by
    intro i
    let h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun k x => if k = i then (g x) ^ 2 else 1
    have hprod : (fun z : Fin N → EuclideanSpace ℝ (Fin d) => g (z i) * g (z i)) =
        (fun z => ∏ k : Fin N, h k (z k)) := by
      funext z
      rw [Finset.prod_eq_single i]
      · simp [h, sq]
      · intro k _ hki; simp [h, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod, Finset.prod_eq_single i]
    · simp [h]
    · intro k _ hki; simp [h, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hP_sq_int : Integrable (fun z => (∑ i : Fin N, g (z i)) ^ 2) P := by
    have heq : (fun z : Fin N → EuclideanSpace ℝ (Fin d) => (∑ i : Fin N, g (z i)) ^ 2) =
        fun z => ∑ i : Fin N, ∑ j : Fin N, g (z i) * g (z j) := by
      funext z; rw [sq, Finset.sum_mul_sum]
    rw [heq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hP_prod_int i j
  have hP_var : ∫ z, (∑ i : Fin N, g (z i)) ^ 2 ∂P ≤ (N : ℝ) * B ^ 2 := by
    have heq : (fun z : Fin N → EuclideanSpace ℝ (Fin d) => (∑ i : Fin N, g (z i)) ^ 2) =
        fun z => ∑ i : Fin N, ∑ j : Fin N, g (z i) * g (z j) := by
      funext z; rw [sq, Finset.sum_mul_sum]
    rw [heq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hP_prod_int i j]
    have hinner : ∀ i : Fin N,
        ∫ z, (∑ j : Fin N, g (z i) * g (z j)) ∂P = ∫ x, (g x) ^ 2 ∂ν := by
      intro i
      rw [integral_finsetSum _ fun j _ => hP_prod_int i j]
      rw [Finset.sum_eq_single i]
      · exact hP_diag i
      · intro j _ hji; exact hP_cross i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hg_sq_le (Nat.cast_nonneg N)
  let S : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {z | ∑ i : Fin N, f (z i) < (N : ℝ) * (μ - ε)}
  let T : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
    {z | ((N : ℝ) * ε) ^ 2 ≤ (∑ i : Fin N, g (z i)) ^ 2}
  have hST : S ⊆ T := by
    intro z hz
    have hsum : ∑ i : Fin N, g (z i) = (∑ i : Fin N, f (z i)) - (N : ℝ) * μ := by
      simp [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hlt : ∑ i : Fin N, g (z i) < -((N : ℝ) * ε) := by
      have : ∑ i : Fin N, f (z i) < (N : ℝ) * (μ - ε) := hz
      linarith
    have hNε_nonneg : 0 ≤ (N : ℝ) * ε := by positivity
    change ((N : ℝ) * ε) ^ 2 ≤ (∑ i : Fin N, g (z i)) ^ 2
    nlinarith
  have hmarkov : ((N : ℝ) * ε) ^ 2 * P.real T ≤ ∫ z, (∑ i : Fin N, g (z i)) ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hP_sq_int (((N : ℝ) * ε) ^ 2)
  have hP_S_le : P.real S ≤ P.real T := measureReal_mono hST
  have hNε_pos : 0 < ((N : ℝ) * ε) ^ 2 := by positivity
  have hP_S_real_lt : P.real S < δ := by
    have h1 : ((N : ℝ) * ε) ^ 2 * P.real S ≤ (N : ℝ) * B ^ 2 :=
      (mul_le_mul_of_nonneg_left hP_S_le hNε_pos.le).trans (hmarkov.trans hP_var)
    have h2 : B ^ 2 < (N : ℝ) * (δ * ε ^ 2) := (div_lt_iff₀ (by positivity)).mp hN_gt
    have h3 : (N : ℝ) * B ^ 2 < ((N : ℝ) * ε) ^ 2 * δ := by
      have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      nlinarith
    nlinarith
  have hP_S_ne_top : P S ≠ ⊤ := measure_ne_top P S
  rw [← ENNReal.ofReal_toReal hP_S_ne_top]
  exact ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr hP_S_real_lt
