import OMAStatements.S_mo_111229_c2

open MeasureTheory Filter Topology Asymptotics
open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_111229_c2

namespace OMA.P_mo_111229_c2

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma int_scale {n : ℕ} (F : V n → ℝ) (q : V n) (l : ℝ) (hl : 0 < l) :
    ∫ x, F (l • (x - q)) = (l ^ n)⁻¹ * ∫ x, F x := by
  rw [integral_sub_right_eq_self (fun x => F (l • x)) q, Measure.integral_comp_smul]
  simp [abs_of_pos hl]

lemma norm_sum_sq_le {E : Type*} [NormedAddCommGroup E] (s : Finset ℕ) (a : ℕ → E)
    (h : ∀ i j, a i ≠ 0 → a j ≠ 0 → i = j) : ‖∑ i ∈ s, a i‖ ^ 2 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := by
  by_cases hs : ∃ i ∈ s, a i ≠ 0
  · obtain ⟨i, his, hi⟩ := hs
    rw [Finset.sum_eq_single_of_mem i his
      (fun j _ hj => by by_contra h0; exact hj (h j i h0 hi))]
    exact Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun j _ => sq_nonneg _) his
  · push Not at hs
    rw [Finset.sum_eq_zero hs]; simp; exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

lemma exists_bump {n : ℕ} (hn : 2 ≤ n) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) (U : Set (V n))
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ h : V n → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ h x) ∧
      (∃ W : Set (V n), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ x ∈ W, K ≤ h x) ∧
      ∫ x, h x ^ 2 ≤ ε ∧ ∫ x, ‖fderiv ℝ h x‖ ^ 2 ≤ ε := by
  obtain ⟨q, hq⟩ := hne
  let b : ContDiffBump (0 : V n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hbs : ContDiff ℝ ∞ (b : V n → ℝ) := b.contDiff
  have hbc : HasCompactSupport (b : V n → ℝ) := b.hasCompactSupport
  have hdc : HasCompactSupport (fderiv ℝ (b : V n → ℝ)) := hbc.fderiv ℝ
  have hdcont : Continuous (fderiv ℝ (b : V n → ℝ)) := hbs.continuous_fderiv (by simp)
  have hd0 : ∀ y : V n, fderiv ℝ (b : V n → ℝ) y ≠ 0 → 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
    intro y hy
    constructor
    · by_contra hlt
      apply hy
      have : (b : V n → ℝ) =ᶠ[𝓝 y] fun _ => 1 :=
        b.eventuallyEq_one_of_mem_ball (by simpa [b] using hlt)
      rw [this.fderiv_eq]; simp
    · have h1 := support_fderiv_subset ℝ (f := (b : V n → ℝ)) hy
      rw [b.tsupport_eq] at h1
      simpa [b] using h1
  set B := ∫ x, (b x) ^ 2 with hB
  set D := ∫ x, ‖fderiv ℝ (b : V n → ℝ) x‖ ^ 2 with hD
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hD0 : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hBi : Integrable (fun x => (b x) ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hbc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hDi : Integrable (fun x => ‖fderiv ℝ (b : V n → ℝ) x‖ ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact hdc.comp_left (g := fun t => ‖t‖ ^ 2) (by simp)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, K ^ 2 * B / ε < 4 ^ s := pow_unbounded_of_one_lt _ (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, K ^ 2 * D / ε < M := exists_nat_gt _
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  let l : ℕ → ℝ := fun i => 4 ^ (s + i)
  have hl : ∀ i, 0 < l i := fun i => by positivity
  have hl1 : ∀ i, (4 : ℝ) ^ s ≤ l i := fun i =>
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hl11 : ∀ i, (1 : ℝ) ≤ l i := fun i => one_le_pow₀ (by norm_num)
  let T : ℕ → V n → V n := fun i x => l i • (x - q)
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i => by fun_prop
  have hTf : ∀ i x, HasFDerivAt (T i) (l i • ContinuousLinearMap.id ℝ (V n)) x := fun i x =>
    ((hasFDerivAt_id x).sub_const q).const_smul (l i)
  let a : ℕ → V n → ℝ := fun i x => b (T i x)
  have has : ∀ i, ContDiff ℝ ∞ (a i) := fun i => hbs.comp (hTs i)
  have haf : ∀ i x, HasFDerivAt (a i) (l i • fderiv ℝ (b : V n → ℝ) (T i x)) x := by
    intro i x
    have e : (fderiv ℝ (b : V n → ℝ) (T i x)).comp (l i • ContinuousLinearMap.id ℝ (V n)) =
        l i • fderiv ℝ (b : V n → ℝ) (T i x) := by
      apply ContinuousLinearMap.ext; intro v; simp
    rw [← e]
    exact ((hbs.differentiable (by simp)) (T i x)).hasFDerivAt.comp x (hTf i x)
  have hac : ∀ i, HasCompactSupport (a i) := by
    intro i
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q 2)
    intro x hx
    have h1 : T i x ∈ Function.support (b : V n → ℝ) := hx
    rw [b.support_eq] at h1
    have h2 : l i * ‖x - q‖ < 2 := by
      simpa [T, b, norm_smul, abs_of_pos (hl i)] using h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [hl11 i, norm_nonneg (x - q)]
  let h : V n → ℝ := fun x => (K / M) * ∑ i ∈ Finset.range M, a i x
  have hhs : ContDiff ℝ ∞ h := contDiff_const.mul (ContDiff.sum fun i _ => has i)
  have hhf : ∀ x, HasFDerivAt h
      ((K / M) • ∑ i ∈ Finset.range M, l i • fderiv ℝ (b : V n → ℝ) (T i x)) x := by
    intro x
    exact (HasFDerivAt.fun_sum fun i _ => haf i x).const_mul (K / M)
  have ha2 : ∀ i, ∫ x, (a i x) ^ 2 = (l i ^ n)⁻¹ * B := fun i =>
    int_scale (fun y => (b y) ^ 2) q (l i) (hl i)
  have hai : ∀ i, Integrable (fun x => (a i x) ^ 2) := by
    intro i
    apply Continuous.integrable_of_hasCompactSupport (by have := (has i).continuous; fun_prop)
    exact (hac i).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hd2 : ∀ i, ∫ x, ‖l i • fderiv ℝ (b : V n → ℝ) (T i x)‖ ^ 2 = l i ^ 2 * ((l i ^ n)⁻¹ * D) := by
    intro i
    rw [← int_scale (fun y => ‖fderiv ℝ (b : V n → ℝ) y‖ ^ 2) q (l i) (hl i),
      ← integral_const_mul]
    congr 1; ext x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hdi : ∀ i, Integrable (fun x => ‖l i • fderiv ℝ (b : V n → ℝ) (T i x)‖ ^ 2) := by
    intro i
    have e : (fun x => l i • fderiv ℝ (b : V n → ℝ) (T i x)) = fderiv ℝ (a i) := by
      ext1 x; exact (haf i x).fderiv.symm
    have hc : Continuous (fderiv ℝ (a i)) := (has i).continuous_fderiv (by simp)
    have : (fun x => ‖l i • fderiv ℝ (b : V n → ℝ) (T i x)‖ ^ 2) =
      fun x => ‖fderiv ℝ (a i) x‖ ^ 2 := by
      ext x; rw [← congrFun e x]
    rw [this]
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact ((hac i).fderiv ℝ).comp_left (g := fun t => ‖t‖ ^ 2) (by simp)
  have hhc : HasCompactSupport h := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q 2)
    intro x hx
    by_contra hx2
    apply hx
    have : ∀ i ∈ Finset.range M, a i x = 0 := by
      intro i _
      by_contra h0
      have h1 : T i x ∈ Function.support (b : V n → ℝ) := h0
      rw [b.support_eq] at h1
      have h2 : l i * ‖x - q‖ < 2 := by
        simpa [T, b, norm_smul, abs_of_pos (hl i)] using h1
      apply hx2
      rw [Metric.mem_closedBall, dist_eq_norm]
      nlinarith [hl11 i, norm_nonneg (x - q)]
    simp only [h]
    rw [Finset.sum_eq_zero this, mul_zero]
  refine ⟨h, hhs, hhc, ?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => b.nonneg)
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU q hq
    refine ⟨Metric.ball q (min r (l M)⁻¹), Metric.isOpen_ball,
      ⟨q, Metric.mem_ball_self (lt_min hr (inv_pos.2 (hl M)))⟩,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hrU, ?_⟩
    intro x hx
    have hx1 : ‖x - q‖ < (l M)⁻¹ := by
      rw [← dist_eq_norm]; exact (Metric.mem_ball.1 hx).trans_le (min_le_right _ _)
    have : ∀ i ∈ Finset.range M, a i x = 1 := by
      intro i hi
      apply b.one_of_mem_closedBall
      have h3 : l i ≤ l M := pow_le_pow_right₀ (by norm_num) (by have := Finset.mem_range.1 hi; omega)
      have h4 : l M * ‖x - q‖ < 1 := by
        have := mul_lt_mul_of_pos_left hx1 (hl M)
        rwa [mul_inv_cancel₀ (hl M).ne'] at this
      have : l i * ‖x - q‖ ≤ 1 := by nlinarith [norm_nonneg (x - q)]
      simpa [T, b, norm_smul, abs_of_pos (hl i)] using this
    simp only [h]
    rw [Finset.sum_congr rfl this]
    simp; field_simp; exact le_rfl
  · have h1 : ∀ x, h x ^ 2 ≤ (K / M) ^ 2 * (M * ∑ i ∈ Finset.range M, a i x ^ 2) := by
      intro x
      simp only [h]; rw [mul_pow]
      gcongr
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range M) (f := fun i => a i x)
    calc ∫ x, h x ^ 2 ≤ ∫ x, (K / M) ^ 2 * (M * ∑ i ∈ Finset.range M, a i x ^ 2) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          · exact ((integrable_finsetSum _ fun i _ => hai i).const_mul _).const_mul _
          · exact ae_of_all _ h1
      _ = (K / M) ^ 2 * (M * ∑ i ∈ Finset.range M, (l i ^ n)⁻¹ * B) := by
          rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hai i]
          simp_rw [ha2]
      _ ≤ (K / M) ^ 2 * (M * ∑ i ∈ Finset.range M, (4 ^ s)⁻¹ * B) := by
          gcongr with i _; exact (hl1 i).trans (le_self_pow₀ (hl11 i) (by omega))
      _ = K ^ 2 * B / 4 ^ s := by simp; field_simp
      _ ≤ ε := by
          rw [div_lt_iff₀ hε] at hs
          rw [div_le_iff₀ (by positivity)]; linarith
  · have h1 : ∀ x, ‖fderiv ℝ h x‖ ^ 2 ≤
        (K / M) ^ 2 * ∑ i ∈ Finset.range M, ‖l i • fderiv ℝ (b : V n → ℝ) (T i x)‖ ^ 2 := by
      intro x
      rw [(hhf x).fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      gcongr
      apply norm_sum_sq_le
      have key : ∀ i j, l i • fderiv ℝ (b : V n → ℝ) (T i x) ≠ 0 →
          l j • fderiv ℝ (b : V n → ℝ) (T j x) ≠ 0 → ¬ i < j := by
        intro i j hi hj hij
        obtain ⟨h3, h4⟩ := hd0 _ (right_ne_zero_of_smul hi)
        obtain ⟨h5, h6⟩ := hd0 _ (right_ne_zero_of_smul hj)
        simp only [T, norm_smul, Real.norm_eq_abs, abs_of_pos (hl _)] at h3 h4 h5 h6
        have h7 : 4 * l i ≤ l j := by
          have : l i * 4 = 4 ^ (s + i + 1) := (pow_succ _ _).symm
          rw [mul_comm, this]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith [norm_nonneg (x - q)]
      intro i j hi hj
      have := key i j hi hj; have := key j i hj hi; omega
    have h2 : ∀ i, l i ^ 2 * ((l i ^ n)⁻¹ * D) ≤ D := by
      intro i
      have : l i ^ 2 ≤ l i ^ n := pow_le_pow_right₀ (hl11 i) hn
      have h3 : 0 < l i ^ n := by have := hl i; positivity
      rw [← mul_assoc]
      apply mul_le_of_le_one_left hD0
      rw [← div_eq_mul_inv, div_le_one h3]; exact this
    calc ∫ x, ‖fderiv ℝ h x‖ ^ 2 ≤
          ∫ x, (K / M) ^ 2 * ∑ i ∈ Finset.range M, ‖l i • fderiv ℝ (b : V n → ℝ) (T i x)‖ ^ 2 := by
          apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          · exact (integrable_finsetSum _ fun i _ => hdi i).const_mul _
          · exact ae_of_all _ h1
      _ = (K / M) ^ 2 * ∑ i ∈ Finset.range M, l i ^ 2 * ((l i ^ n)⁻¹ * D) := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => hdi i]
          simp_rw [hd2]
      _ ≤ (K / M) ^ 2 * ∑ i ∈ Finset.range M, D := by
          gcongr with i _; exact h2 i
      _ = K ^ 2 * D / M := by simp; field_simp
      _ ≤ ε := by
          rw [div_lt_iff₀ hε] at hM
          rw [div_le_iff₀ hM0]; linarith

lemma toLp_norm_le {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : V n → F) (hf : MemLp f 2 volume) (c : ℝ) (hc : 0 ≤ c)
    (h : ∫ x, ‖f x‖ ^ 2 ≤ c ^ 2) : ‖hf.toLp f‖ ≤ c := by
  apply le_of_sq_le_sq _ hc
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

lemma exists_singular {n : ℕ} (hn : 2 ≤ n) :
    ∃ (g : V n → ℝ) (G : V n → V n), MemLp g 2 volume ∧ MemLp G 2 volume ∧
      (∀ φ : V n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ i : Fin n,
        ∫ x, g x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, G x i * φ x) ∧
      ∀ U : Set (V n), IsOpen U → U.Nonempty → ∀ K : ℝ,
        ∃ W : Set (V n), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ᵐ x ∂volume, x ∈ W → K ≤ g x := by
  have H := fun j : ℕ => exists_bump hn ((Nat.unpair j).2 + 1 : ℝ) (((1/2 : ℝ) ^ j) ^ 2)
    (by positivity) (by positivity)
    (Metric.ball (TopologicalSpace.denseSeq (V n) (Nat.unpair j).1) (1 / ((Nat.unpair j).2 + 1 : ℝ)))
    Metric.isOpen_ball (Metric.nonempty_ball.2 (by positivity))
  choose h hsm hcs h0 W0 hL hL' using H
  choose W hWo hWne hWs hWK using W0
  let Dh : ℕ → V n → V n := fun j x => (InnerProductSpace.toDual ℝ (V n)).symm (fderiv ℝ (h j) x)
  have hDc : ∀ j, Continuous (Dh j) := fun j =>
    (InnerProductSpace.toDual ℝ (V n)).symm.continuous.comp ((hsm j).continuous_fderiv (by simp))
  have hDs : ∀ j, HasCompactSupport (Dh j) := fun j =>
    ((hcs j).fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ (V n)).symm) (by simp)
  have hDi : ∀ j x i, Dh j x i = fderiv ℝ (h j) x (EuclideanSpace.single i 1) := by
    intro j x i
    have h1 : ⟪Dh j x, EuclideanSpace.single i 1⟫ = fderiv ℝ (h j) x (EuclideanSpace.single i 1) :=
      InnerProductSpace.toDual_symm_apply
    rw [← h1]; simp [EuclideanSpace.inner_single_right]
  have hm : ∀ j, MemLp (h j) 2 volume := fun j =>
    (hsm j).continuous.memLp_of_hasCompactSupport (hcs j)
  have hM : ∀ j, MemLp (Dh j) 2 volume := fun j =>
    (hDc j).memLp_of_hasCompactSupport (hDs j)
  have hn1 : ∀ j, ‖(hm j).toLp (h j)‖ ≤ (1/2 : ℝ) ^ j := fun j =>
    toLp_norm_le _ _ _ (by positivity) (by simpa using hL j)
  have hn2 : ∀ j, ‖(hM j).toLp (Dh j)‖ ≤ (1/2 : ℝ) ^ j := fun j =>
    toLp_norm_le _ _ _ (by positivity) (by simpa [Dh] using hL' j)
  have hs1 : Summable fun j => (hm j).toLp (h j) :=
    Summable.of_norm_bounded summable_geometric_two hn1
  have hs2 : Summable fun j => (hM j).toLp (Dh j) :=
    Summable.of_norm_bounded summable_geometric_two hn2
  let g : Lp ℝ 2 (volume : Measure (V n)) := ∑' j, (hm j).toLp (h j)
  let G : Lp (V n) 2 (volume : Measure (V n)) := ∑' j, (hM j).toLp (Dh j)
  refine ⟨g, G, Lp.memLp g, Lp.memLp G, ?_, ?_⟩
  · intro φ hφ hφc i
    have hdφ : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφc : HasCompactSupport fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      hφc.fderiv_apply ℝ _
    have m1 : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 volume :=
      hdφ.memLp_of_hasCompactSupport hdφc
    have m2 : MemLp (fun x => φ x • (EuclideanSpace.single i 1 : V n)) 2 volume := by
      apply Continuous.memLp_of_hasCompactSupport
      · have := hφ.continuous; fun_prop
      · exact hφc.smul_right
    have e1 : ∀ (u : V n → ℝ) (hu : MemLp u 2 volume), ⟪m1.toLp _, hu.toLp u⟫ =
        ∫ x, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      intro u hu
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [m1.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
      rw [h1, h2]; simp
    have e2 : ∀ (u : V n → V n) (hu : MemLp u 2 volume), ⟪m2.toLp _, hu.toLp u⟫ =
        ∫ x, u x i * φ x := by
      intro u hu
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [m2.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_smul_left]; simp [EuclideanSpace.inner_single_left, mul_comm]
    have e3 : ∀ j, ⟪m1.toLp _, (hm j).toLp (h j)⟫ = -⟪m2.toLp _, (hM j).toLp (Dh j)⟫ := by
      intro j
      rw [e1, e2]
      simp_rw [hDi]
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · apply Continuous.integrable_of_hasCompactSupport
        · exact (((hsm j).continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
        · exact hφc.mul_left
      · apply Continuous.integrable_of_hasCompactSupport
        · exact (hsm j).continuous.mul hdφ
        · exact hdφc.mul_left
      · apply Continuous.integrable_of_hasCompactSupport
        · exact (hsm j).continuous.mul hφ.continuous
        · exact hφc.mul_left
      · exact fun x _ => (hsm j).differentiable (by simp) x
      · exact fun x _ => hφ.differentiable (by simp) x
    have t1 := (innerSL ℝ (m1.toLp _)).hasSum hs1.hasSum
    have t2 := ((innerSL ℝ (m2.toLp _)).hasSum hs2.hasSum).neg
    have t1' : HasSum (fun j => -⟪m2.toLp _, (hM j).toLp (Dh j)⟫) ⟪m1.toLp _, g⟫ := by
      rw [← funext e3]; exact t1
    have t3 : ⟪m1.toLp _, g⟫ = -⟪m2.toLp _, G⟫ := t1'.unique t2
    rw [← e1 g (Lp.memLp g), ← e2 G (Lp.memLp G), Lp.toLp_coeFn, Lp.toLp_coeFn]
    exact t3
  · intro U hU hUne K
    obtain ⟨p, hp⟩ := hUne
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p hp
    obtain ⟨k1, hk1⟩ := exists_nat_gt (2 / r)
    obtain ⟨k2, hk2⟩ := exists_nat_ge K
    obtain ⟨m, hm'⟩ : ∃ m, TopologicalSpace.denseSeq (V n) m ∈ Metric.ball p (r / 2) := by
      have := (TopologicalSpace.denseRange_denseSeq (V n)).exists_mem_open
        Metric.isOpen_ball (Metric.nonempty_ball.2 (half_pos hr) : (Metric.ball p (r/2)).Nonempty)
      exact this
    let k := max k1 k2
    let j := Nat.pair m k
    have hj : Nat.unpair j = (m, k) := Nat.unpair_pair m k
    refine ⟨W j, hWo j, hWne j, ?_, ?_⟩
    · refine (hWs j).trans (Set.Subset.trans ?_ hrU)
      rw [hj]
      intro x hx
      rw [Metric.mem_ball] at hx hm' ⊢
      have h1 : 1 / ((k : ℝ) + 1) < r / 2 := by
        have : (k1 : ℝ) ≤ k := by exact_mod_cast le_max_left _ _
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hr] at hk1
        nlinarith
      have := dist_triangle x (TopologicalSpace.denseSeq (V n) m) p
      simp only at hx
      linarith
    · have hle : (hm j).toLp (h j) ≤ g := by
        apply hs1.le_tsum j
        intro i _
        rw [← Lp.coeFn_nonneg]
        filter_upwards [(hm i).coeFn_toLp] with x hx
        rw [hx]; exact h0 i x
      rw [← Lp.coeFn_le] at hle
      filter_upwards [hle, (hm j).coeFn_toLp] with x h1 h2 hxW
      rw [h2] at h1
      refine le_trans ?_ h1
      refine le_trans ?_ (hWK j x hxW)
      rw [hj]
      have : (k2 : ℝ) ≤ k := by exact_mod_cast le_max_right _ _
      simp only; linarith

lemma not_control {n : ℕ} (hn : 2 ≤ n) : ¬ BoundaryControl n := by
  intro H
  obtain ⟨g, G, hg, hG, hwk, hbig⟩ := exists_singular hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set E : Set (V n) := Metric.ball 0 1 with hE
  have hEo : IsOpen E := Metric.isOpen_ball
  have hEf : volume E < ⊤ := measure_ball_lt_top
  have hwE : ∀ c : ℝ, IsWeakGradient E (fun x => c * g x) (fun x => c • G x) := by
    intro c φ h1 h2 h3 i
    have z : ∀ x, x ∉ E → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)
    have z' : ∀ x, x ∉ E → fderiv ℝ φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (h3 (tsupport_fderiv_subset ℝ h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [z' x hx]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [z x hx])]
    have e1 : ∀ x, c * g x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      c * (g x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := fun x => by ring
    have e2 : ∀ x, (c • G x) i * φ x = c * (G x i * φ x) := fun x => by simp; ring
    simp_rw [e1, e2]
    rw [integral_const_mul, integral_const_mul, hwk φ h1 h2 i]; ring
  have hmem : ∀ c : ℝ, MemH1 E (fun x => c * g x) (fun x => c • G x) := fun c =>
    ⟨(hg.restrict E).const_mul c, (hG.restrict E).const_smul c, hwE c⟩
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨A, r, hA, hr, hO⟩ := H E hEo hEf ((convex_ball (0 : V n) 1).addHaar_frontier volume)
    (fun k x => (1 / ((k : ℝ) + 1)) * g x) (fun k x => (1 / ((k : ℝ) + 1)) • G x)
    (fun x => 0 * g x) (fun x => (0 : ℝ) • G x) (fun k => hmem _) (hmem 0)
    ⟨by
      intro w _
      have e : ∀ c : ℝ, ∫ x in E, c * g x * w x = c * ∫ x in E, g x * w x := by
        intro c; rw [← integral_const_mul]; congr 1; ext x; ring
      simp_rw [e]
      exact hlim.mul_const _, by
      intro w _
      have e : ∀ c : ℝ, ∫ x in E, ⟪c • G x, w x⟫ = c * ∫ x in E, ⟪G x, w x⟫ := by
        intro c; rw [← integral_const_mul]; congr 1; ext x; rw [real_inner_smul_left]
      simp_rw [e]
      exact hlim.mul_const _⟩
    (ae_of_all _ fun x => hlim.mul_const _)
  have hfr : ∀ ε > 0, A ε ⊆ frontier (E \ A ε) := by
    intro ε hε
    obtain ⟨hAc, hAE, -, N, hN, hu⟩ := hA ε hε
    have hint : interior (A ε) = ∅ := by
      by_contra hne
      have hne := Set.nonempty_iff_ne_empty.2 hne
      rw [Metric.tendstoUniformlyOn_iff] at hu
      obtain ⟨k, hk⟩ := (hu 1 one_pos).exists
      obtain ⟨W, hWo, hWne, hWs, hW⟩ := hbig _ isOpen_interior hne (k + 1)
      have : volume W = 0 := by
        have h1 : ∀ᵐ x ∂volume, x ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [h1, hW] with x hx1 hx2 hxW
        have h3 := hk x ⟨interior_subset (hWs hxW), hx1⟩
        have h4 := hx2 hxW
        rw [Real.dist_eq, zero_mul, zero_sub, abs_neg] at h3
        have h5 := (abs_lt.1 h3).2
        rw [one_div, inv_mul_lt_iff₀ (by positivity)] at h5
        linarith
      exact (hWo.measure_pos volume hWne).ne' this
    intro x hx
    rw [(hEo.sdiff hAc).frontier_eq]
    refine ⟨?_, fun h => h.2 hx⟩
    have hd : Dense (A ε)ᶜ := interior_eq_empty_iff_dense_compl.1 hint
    rw [Set.sdiff_eq]
    exact (hd.open_subset_closure_inter hEo) (hAE hx)
  have hb : ∀ ε > 0, volume.real E ≤ (volume (frontier (E \ A ε))).toReal + ε := by
    intro ε hε
    obtain ⟨hAc, hAE, hm, -⟩ := hA ε hε
    have hfin : volume (frontier (E \ A ε)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : V n)) (r := 1)).ne
        (measure_mono ?_)
      refine frontier_subset_closure.trans ?_
      exact (closure_mono Set.sdiff_subset).trans Metric.closure_ball_subset_closedBall
    have h1 : volume E ≤ volume (frontier (E \ A ε)) + ENNReal.ofReal ε := by
      calc volume E ≤ volume (A ε ∪ (E \ A ε)) := measure_mono (by simp)
        _ ≤ volume (A ε) + volume (E \ A ε) := measure_union_le _ _
        _ ≤ _ := add_le_add (measure_mono (hfr ε hε)) hm
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [ENNReal.toReal_add hfin (by finiteness), ENNReal.toReal_ofReal hε.le] at h2
  have hpos : 0 < volume.real E :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' hEf.ne
  have ht : Tendsto (fun ε => (volume (frontier (E \ A ε))).toReal + ε) (𝓝[>] 0) (𝓝 (0 + 0)) :=
    (hO.trans_tendsto hr).add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hb)
  linarith

lemma rep1D (a b : ℝ) (hab : a < b) (u v : ℝ → ℝ) (hu : IntegrableOn u (Set.Ioo a b))
    (hv : IntegrableOn v (Set.Ioo a b))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ x in Set.Ioo a b, u x * deriv φ x = -∫ x in Set.Ioo a b, v x * φ x) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → u x = c + ∫ t in Set.Ioo a x, v t := by
  have hvi : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]; exact hv
  let W : ℝ → ℝ := fun x => ∫ t in a..x, v t
  have hWac : AbsolutelyContinuousOnInterval W a b :=
    hvi.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  have hWc : ContinuousOn W (Set.Icc a b) := by
    have := hWac.continuousOn; rwa [Set.uIcc_of_le hab.le] at this
  have hWi : IntegrableOn W (Set.Ioo a b) :=
    (hWc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hzi : IntegrableOn (fun x => u x - W x) (Set.Ioo a b) := hu.sub hWi
  have key : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Set.Ioo a b →
      ∫ x in Set.Ioo a b, η x = 0 → ∫ x in Set.Ioo a b, (u x - W x) * η x = 0 := by
    intro η h1 h2 h3 h4
    by_cases hne : (tsupport η).Nonempty
    swap
    · have : ∀ x, η x = 0 := fun x => image_eq_zero_of_notMem_tsupport fun h => hne ⟨x, h⟩
      simp [this]
    obtain ⟨a', ha'⟩ := h2.isCompact.exists_isLeast hne
    obtain ⟨b', hb'⟩ := h2.isCompact.exists_isGreatest hne
    have haa := h3 ha'.1
    have hbb := h3 hb'.1
    let ψ : ℝ → ℝ := fun x => ∫ t in a..x, η t
    have hηc : Continuous η := h1.continuous
    have hψd : ∀ x, HasDerivAt ψ (η x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hηc.intervalIntegrable _ _)
        hηc.aestronglyMeasurable.stronglyMeasurableAtFilter hηc.continuousAt
    have hψ' : deriv ψ = η := funext fun x => (hψd x).deriv
    have hψs : ContDiff ℝ ∞ ψ := by
      rw [contDiff_infty_iff_deriv, hψ']
      exact ⟨fun x => (hψd x).differentiableAt, h1⟩
    have hz1 : ∀ x, x < a' → η x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (ha'.2 h) (not_le.2 hx)
    have hz2 : ∀ x, b' < x → η x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => absurd (hb'.2 h) (not_le.2 hx)
    have hψa : ∀ x, x < a' → ψ x = 0 := by
      intro x hx
      apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ fun t ht => hz1 t ?_
      have := ht.2
      exact this.trans_lt (max_lt haa.1 hx)
    have hψb0 : ψ b = 0 := by
      have : ψ b = ∫ x in Set.Ioo a b, η x := by
        simp only [ψ]
        rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      rw [this, h4]
    have hψb : ∀ x, b' < x → ψ x = 0 := by
      intro x hx
      have e : ψ x = ψ b + ∫ t in b..x, η t :=
        (intervalIntegral.integral_add_adjacent_intervals (hηc.intervalIntegrable _ _)
          (hηc.intervalIntegrable _ _)).symm
      rw [e, hψb0, zero_add]
      apply intervalIntegral.integral_zero_ae
      refine ae_of_all _ fun t ht => hz2 t ?_
      exact (lt_min hbb.2 hx).trans ht.1
    have hsub : Function.support ψ ⊆ Set.Icc a' b' := by
      intro x hx
      by_contra hc
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
      rcases hc with hc | hc
      · exact hx (hψa x hc)
      · exact hx (hψb x hc)
    have hts : tsupport ψ ⊆ Set.Icc a' b' := closure_minimal hsub isClosed_Icc
    have hψcs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
    have hψt : tsupport ψ ⊆ Set.Ioo a b := hts.trans fun x hx =>
      ⟨haa.1.trans_le hx.1, hx.2.trans_lt hbb.2⟩
    have e1 := hw ψ hψs hψcs hψt
    rw [hψ'] at e1
    have hψac : AbsolutelyContinuousOnInterval ψ a b :=
      ContDiffOn.absolutelyContinuousOnInterval (hψs.of_le (by simp)).contDiffOn
    have e2 := hWac.integral_mul_deriv_eq_deriv_mul hψac
    rw [hψ', hψb0, hψa a haa.1] at e2
    have e3 : ∫ x in a..b, deriv W x * ψ x = ∫ x in a..b, v x * ψ x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hvi.ae_hasDerivAt_integral] with x hx hxm
      rw [(hx (Set.uIoc_subset_uIcc hxm) a Set.left_mem_uIcc).deriv]
    rw [e3, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at e2
    obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous hηc
    have i1 : IntegrableOn (fun x => u x * η x) (Set.Ioo a b) :=
      hu.mul_bdd hηc.aestronglyMeasurable (ae_of_all _ hC)
    have i2 : IntegrableOn (fun x => W x * η x) (Set.Ioo a b) :=
      hWi.mul_bdd hηc.aestronglyMeasurable (ae_of_all _ hC)
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, e1, e2]; ring
  -- a normalized bump
  let ρ0 : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  let ρ : ℝ → ℝ := ρ0.normed volume
  have hρs : ContDiff ℝ ∞ ρ := ρ0.contDiff_normed
  have hρc : HasCompactSupport ρ := ρ0.hasCompactSupport_normed
  have hρt : tsupport ρ ⊆ Set.Ioo a b := by
    rw [show tsupport ρ = _ from ρ0.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    simp only [ρ0] at hx
    constructor <;> [linarith [hx.1]; linarith [hx.2]]
  have hρ1 : ∫ x in Set.Ioo a b, ρ x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hρt h)]
    exact ρ0.integral_normed
  let c := ∫ x in Set.Ioo a b, (u x - W x) * ρ x
  have bdd : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      IntegrableOn (fun x => (u x - W x) * φ x) (Set.Ioo a b) := by
    intro φ h1 h2
    obtain ⟨C, hC⟩ := h2.exists_bound_of_continuous h1.continuous
    exact hzi.mul_bdd h1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hz : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → u x - W x - c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact (hzi.sub (integrableOn_const (by simp))).locallyIntegrableOn
    · intro φ h1 h2 h3
      have hφi : IntegrableOn φ (Set.Ioo a b) :=
        (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
      have hρi : IntegrableOn ρ (Set.Ioo a b) :=
        (hρs.continuous.integrable_of_hasCompactSupport hρc).integrableOn
      set m := ∫ x in Set.Ioo a b, φ x with hm
      have k := key (fun x => φ x - m * ρ x) (h1.sub (contDiff_const.mul hρs))
        (h2.sub hρc.mul_left) ?_ ?_
      · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo a b) fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]]
        have e : ∀ x, φ x • (u x - W x - c) =
            ((u x - W x) * (φ x - m * ρ x) + m * ((u x - W x) * ρ x)) - c * φ x := by
          intro x; simp only [smul_eq_mul]; ring
        simp_rw [e]
        rw [integral_sub, integral_add, k, integral_const_mul, integral_const_mul, ← hm]
        · simp only [c]; ring
        · exact bdd _ (h1.sub (contDiff_const.mul hρs)) (h2.sub hρc.mul_left)
        · exact (bdd ρ hρs hρc).const_mul m
        · exact (bdd _ (h1.sub (contDiff_const.mul hρs)) (h2.sub hρc.mul_left)).add
            ((bdd ρ hρs hρc).const_mul m)
        · exact hφi.const_mul c
      · refine (tsupport_sub _ _).trans (Set.union_subset h3 ?_)
        exact (tsupport_mul_subset_right).trans hρt
      · rw [integral_sub hφi (hρi.const_mul m), integral_const_mul, hρ1]; simp [hm]
  refine ⟨c, ?_⟩
  filter_upwards [hz] with x hx hxm
  have h1 := hx hxm
  have h2 : W x = ∫ t in Set.Ioo a x, v t := by
    simp only [W]
    rw [intervalIntegral.integral_of_le hxm.1.le, integral_Ioc_eq_integral_Ioo]
  rw [← h2]; linarith

/-- the coordinate of the line -/
def co : V 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma co_apply (x : V 1) : co x = x 0 := rfl

lemma co_mp : MeasurePreserving co :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

noncomputable def io (t : ℝ) : V 1 := EuclideanSpace.single 0 t

lemma io_co (x : V 1) : io (co x) = x := by
  ext i; fin_cases i; simp [io, co_apply]

lemma co_io (t : ℝ) : co (io t) = t := by simp [io, co_apply]

lemma setint_co (S : Set ℝ) (F : V 1 → ℝ) :
    ∫ x in co ⁻¹' S, F x = ∫ t in S, F (io t) := by
  rw [← co_mp.setIntegral_preimage_emb co.measurableEmbedding (fun t => F (io t)) S]
  simp_rw [io_co]

lemma inton_co (S : Set ℝ) (F : V 1 → ℝ) (h : IntegrableOn F (co ⁻¹' S)) :
    IntegrableOn (fun t => F (io t)) S := by
  rw [← co_mp.integrableOn_comp_preimage co.measurableEmbedding]
  have e : (fun t => F (io t)) ∘ co = F := funext fun x => congrArg F (io_co x)
  rw [e]; exact h

lemma inton_of_memLp {F : Type*} [NormedAddCommGroup F] {E S : Set (V 1)} (hSE : S ⊆ E)
    (hS : volume S ≠ ⊤) {u : V 1 → F} (hu : MemLp u 2 (volume.restrict E)) : IntegrableOn u S := by
  have h1 : MemLp u 2 (volume.restrict S) := hu.mono_measure (Measure.restrict_mono hSE le_rfl)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.lt_top⟩
  exact h1.integrable (by norm_num)

lemma vol_co (S : Set ℝ) (hS : MeasurableSet S) : volume (co ⁻¹' S) = volume S :=
  co_mp.measure_preimage hS.nullMeasurableSet

lemma memLp_coord {E : Set (V 1)} {G : V 1 → V 1} (hG : MemLp G 2 (volume.restrict E)) :
    MemLp (fun x => G x 0) 2 (volume.restrict E) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp_memLp' hG

lemma rep (E : Set (V 1)) (hEm : MeasurableSet E) (u : V 1 → ℝ) (G : V 1 → V 1) (h : MemH1 E u G) (a b : ℝ) (hab : a < b)
    (hE : co ⁻¹' (Set.Ioo a b) ⊆ E) :
    ∃ c : ℝ, ∀ᵐ x ∂volume, x ∈ co ⁻¹' (Set.Ioo a b) →
      u x = c + ∫ y in co ⁻¹' (Set.Ioo a (co x)), G y 0 := by
  obtain ⟨hu, hG, hw⟩ := h
  have hfin : volume (co ⁻¹' (Set.Ioo a b)) ≠ ⊤ := by
    rw [vol_co _ measurableSet_Ioo]; simp
  obtain ⟨c, hc⟩ := rep1D a b hab (fun t => u (io t)) (fun t => G (io t) 0)
    (inton_co _ _ (inton_of_memLp hE hfin hu))
    (inton_co _ (fun x => G x 0) (inton_of_memLp hE hfin (memLp_coord hG))) (by
      intro φ h1 h2 h3
      have hcc : Continuous (co : V 1 → ℝ) := by
        change Continuous (fun x : V 1 => x 0); fun_prop
      have hcs : ContDiff ℝ ∞ (co : V 1 → ℝ) := by
        change ContDiff ℝ ∞ (fun x : V 1 => x 0); fun_prop
      have hic : Continuous io := by
        have : io = fun t : ℝ => t • io 1 := by
          funext t; ext i; fin_cases i; simp [io]
        rw [this]; fun_prop
      let Φ : V 1 → ℝ := fun x => φ (co x)
      have hts : tsupport Φ ⊆ co ⁻¹' (tsupport φ) :=
        closure_minimal (fun x hx => subset_tsupport φ hx) ((isClosed_tsupport φ).preimage hcc)
      have hΦc : HasCompactSupport Φ := by
        apply HasCompactSupport.of_support_subset_isCompact (h2.isCompact.image hic)
        intro x hx
        exact ⟨co x, subset_tsupport φ hx, io_co x⟩
      have k := hw Φ (h1.comp hcs) hΦc (hts.trans ((Set.preimage_mono h3).trans hE)) 0
      have hd : ∀ x, fderiv ℝ Φ x (EuclideanSpace.single 0 1) = deriv φ (co x) := by
        intro x
        have e1 : HasFDerivAt (co : V 1 → ℝ) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
        have e2 := ((h1.differentiable (by simp)) (co x)).hasDerivAt.comp_hasFDerivAt x e1
        rw [show fderiv ℝ Φ x = _ from e2.fderiv]
        simp
      have hz : ∀ x, x ∉ co ⁻¹' (Set.Ioo a b) → φ (co x) = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (h3 h)
      have hz' : ∀ x, x ∉ co ⁻¹' (Set.Ioo a b) → deriv φ (co x) = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (h3 (tsupport_deriv_subset (𝕜 := ℝ) h))
      simp_rw [hd] at k
      have r1 : ∫ x in E, u x * deriv φ (co x) =
          ∫ x in co ⁻¹' (Set.Ioo a b), u x * deriv φ (co x) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEm hE
        intro x hx; rw [hz' x hx.2, mul_zero]
      have r2 : ∫ x in E, G x 0 * Φ x = ∫ x in co ⁻¹' (Set.Ioo a b), G x 0 * φ (co x) := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hEm hE
        intro x hx; simp only [Φ]; rw [hz x hx.2, mul_zero]
      rw [r1, r2, setint_co _ (fun x => u x * deriv φ (co x)),
        setint_co _ (fun x => G x 0 * φ (co x))] at k
      simpa only [co_io] using k)
  refine ⟨c, ?_⟩
  have := co_mp.quasiMeasurePreserving.ae hc
  filter_upwards [this] with x hx hxm
  have h1 := hx hxm
  rw [io_co] at h1
  rw [h1, setint_co _ (fun y => G y 0)]

lemma inner_ind {E S : Set (V 1)} (hSE : S ⊆ E) (hSm : MeasurableSet S)
    (hS : (volume.restrict E) S ≠ ⊤) {G : V 1 → V 1} (hG : MemLp G 2 (volume.restrict E)) :
    ⟪indicatorConstLp 2 hSm hS (EuclideanSpace.single 0 1 : V 1), hG.toLp G⟫ =
      ∫ x in S, G x 0 := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner, Measure.restrict_restrict hSm,
    Set.inter_eq_left.2 hSE]
  apply integral_congr_ae
  have h1 := hG.coeFn_toLp
  have h2 := ae_mono (Measure.restrict_mono hSE le_rfl) h1
  filter_upwards [h2] with x hx
  rw [hx]; simp [EuclideanSpace.inner_single_left]

lemma abs_int_le {E S : Set (V 1)} (hSE : S ⊆ E) (hSm : MeasurableSet S)
    (hS : volume S ≠ ⊤) {G : V 1 → V 1} (hG : MemLp G 2 (volume.restrict E)) :
    |∫ x in S, G x 0| ≤ √(volume.real S) * ‖hG.toLp G‖ := by
  have hS' : (volume.restrict E) S ≠ ⊤ := ne_top_of_le_ne_top hS (Measure.restrict_apply_le _ _)
  rw [← inner_ind hSE hSm hS' hG]
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  refine norm_indicatorConstLp_le.trans (le_of_eq ?_)
  rw [measureReal_restrict_apply hSm, Set.inter_eq_left.2 hSE, Real.sqrt_eq_rpow]
  simp

lemma bounded_of_weak {E : Set (V 1)} (Df : ℕ → V 1 → V 1) (D0 : V 1 → V 1)
    (h : ∀ k, MemLp (Df k) 2 (volume.restrict E))
    (hw : ∀ W : V 1 → V 1, MemLp W 2 (volume.restrict E) →
      Tendsto (fun k => ∫ x in E, ⟪Df k x, W x⟫) atTop (𝓝 (∫ x in E, ⟪D0 x, W x⟫))) :
    ∃ C, ∀ k, ‖(h k).toLp (Df k)‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => innerSL ℝ ((h k).toLp (Df k))) (by
    intro x
    have h1 := (hw x (Lp.memLp x)).norm.bddAbove_range
    obtain ⟨C, hC⟩ := h1
    refine ⟨C, fun k => ?_⟩
    have h2 := hC ⟨k, rfl⟩
    refine le_trans (le_of_eq ?_) h2
    congr 1
    change ⟪(h k).toLp (Df k), x⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h k).coeFn_toLp] with y hy
    rw [hy])
  exact ⟨C, fun k => by simpa using hC k⟩

lemma interval_unif (E : Set (V 1)) (hEm : MeasurableSet E) (f : ℕ → V 1 → ℝ) (Df : ℕ → V 1 → V 1)
    (f0 : V 1 → ℝ) (D0 : V 1 → V 1) (h : ∀ k, MemH1 E (f k) (Df k)) (h0 : MemH1 E f0 D0)
    (hw : WeaklyConvergesH1 E f Df f0 D0)
    (hae : ∀ᵐ x ∂volume.restrict E, Tendsto (fun k => f k x) atTop (𝓝 (f0 x)))
    (a b : ℝ) (hab : a < b) (hE : co ⁻¹' (Set.Ioo a b) ⊆ E) :
    UniformlyOnModNull (co ⁻¹' (Set.Ioo a b)) f f0 := by
  obtain ⟨C, hC⟩ := bounded_of_weak Df D0 (fun k => (h k).2.1) hw.2
  choose c hc using fun k => rep E hEm (f k) (Df k) (h k) a b hab hE
  obtain ⟨c0, hc0⟩ := rep E hEm f0 D0 h0 a b hab hE
  let S : ℝ → ℝ → Set (V 1) := fun s t => co ⁻¹' (Set.Ico s t)
  let S0 : ℝ → Set (V 1) := fun t => co ⁻¹' (Set.Ioo a t)
  have hS0m : ∀ t, MeasurableSet (S0 t) := fun t => co.measurable measurableSet_Ioo
  have hSm : ∀ s t, MeasurableSet (S s t) := fun s t => co.measurable measurableSet_Ico
  have hS0f : ∀ t, volume (S0 t) ≠ ⊤ := fun t => by
    simp only [S0]; rw [vol_co _ measurableSet_Ioo]; simp
  have hSf : ∀ s t, volume (S s t) ≠ ⊤ := fun s t => by
    simp only [S]; rw [vol_co _ measurableSet_Ico]; simp
  have hS0E : ∀ t, t < b → S0 t ⊆ E := fun t ht =>
    (Set.preimage_mono (Set.Ioo_subset_Ioo_right ht.le)).trans hE
  have hSE : ∀ s t, a < s → t < b → S s t ⊆ E := fun s t hs ht =>
    (Set.preimage_mono (Set.Ico_subset_Ioo_left hs |>.trans (Set.Ioo_subset_Ioo_right ht.le))).trans hE
  -- increments
  have hinc : ∀ (G : V 1 → V 1) (hG : MemLp G 2 (volume.restrict E)) (s t : ℝ), a < s → s ≤ t →
      t < b → |(∫ x in S0 t, G x 0) - ∫ x in S0 s, G x 0| ≤ √(t - s) * ‖hG.toLp G‖ := by
    intro G hG s t hs hst ht
    have hu : S0 t = S0 s ∪ S s t := by
      simp only [S0, S]; rw [← Set.preimage_union, Set.Ioo_union_Ico_eq_Ioo hs hst]
    have hd : Disjoint (S0 s) (S s t) := by
      apply Disjoint.preimage
      rw [Set.disjoint_left]; intro x hx hx'; exact absurd hx.2 (not_lt.2 hx'.1)
    have hGc := memLp_coord hG
    rw [hu, setIntegral_union hd (hSm s t)
      (inton_of_memLp (hS0E s (hst.trans_lt ht)) (hS0f s) hGc)
      (inton_of_memLp (hSE s t hs ht) (hSf s t) hGc), add_sub_cancel_left]
    refine (abs_int_le (hSE s t hs ht) (hSm s t) (hSf s t) hG).trans (le_of_eq ?_)
    congr 2
    simp only [S]
    rw [measureReal_def, vol_co _ measurableSet_Ico]
    simp [hst]
  -- pointwise convergence of the primitives
  have hpt : ∀ t, a < t → t < b →
      Tendsto (fun k => ∫ x in S0 t, Df k x 0) atTop (𝓝 (∫ x in S0 t, D0 x 0)) := by
    intro t _ ht
    have hfin : (volume.restrict E) (S0 t) ≠ ⊤ :=
      ne_top_of_le_ne_top (hS0f t) (Measure.restrict_apply_le _ _)
    let w := indicatorConstLp 2 (hS0m t) hfin (EuclideanSpace.single 0 1 : V 1)
    have e : ∀ (G : V 1 → V 1) (hG : MemLp G 2 (volume.restrict E)),
        ∫ x in E, ⟪G x, w x⟫ = ∫ x in S0 t, G x 0 := by
      intro G hG
      rw [← inner_ind (hS0E t ht) (hS0m t) hfin hG, real_inner_comm, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp] with y hy
      rw [hy]
    have := hw.2 w (Lp.memLp w)
    rw [e D0 h0.2.1] at this
    exact this.congr fun k => e _ (h k).2.1
  let N : Set (V 1) := {x | ¬ ((∀ k, x ∈ co ⁻¹' (Set.Ioo a b) →
      f k x = c k + ∫ y in S0 (co x), Df k y 0) ∧ (x ∈ co ⁻¹' (Set.Ioo a b) →
      f0 x = c0 + ∫ y in S0 (co x), D0 y 0) ∧
      (x ∈ E → Tendsto (fun k => f k x) atTop (𝓝 (f0 x))))}
  have hN : volume N = 0 := by
    have h1 := ae_all_iff.2 hc
    have h2 := (ae_restrict_iff' hEm).1 hae
    have : ∀ᵐ x ∂volume, x ∉ N := by
      filter_upwards [h1, hc0, h2] with x a1 a2 a3
      simp only [N, Set.mem_ofPred_eq, not_not]
      exact ⟨a1, a2, a3⟩
    exact measure_eq_zero_iff_ae_notMem.2 this
  refine ⟨N, hN, ?_⟩
  -- a good point
  obtain ⟨x0, hx0, hx0N⟩ : ∃ x, x ∈ co ⁻¹' (Set.Ioo a b) ∧ x ∉ N := by
    by_contra hcon
    push Not at hcon
    have h1 : volume (co ⁻¹' (Set.Ioo a b)) ≤ volume N := measure_mono hcon
    rw [hN, vol_co _ measurableSet_Ioo, Real.volume_Ioo] at h1
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    linarith
  simp only [N, Set.mem_ofPred_eq, not_not] at hx0N
  obtain ⟨g1, g2, g3⟩ := hx0N
  have hcl : Tendsto c atTop (𝓝 c0) := by
    have t1 := (g3 (hE hx0)).sub (hpt (co x0) hx0.1 hx0.2)
    rw [g2 hx0, add_sub_cancel_right] at t1
    refine t1.congr fun k => ?_
    rw [g1 k hx0, add_sub_cancel_right]
  set C0 := ‖h0.2.1.toLp D0‖ with hC0
  have hC0' : 0 ≤ C0 := norm_nonneg _
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, √δ * (C + C0) < ε / 3 := by
    refine ⟨(ε / (6 * (C + C0 + 1))) ^ 2, by positivity, ?_⟩
    rw [Real.sqrt_sq (by positivity), div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨T, hTs, hTf, hTc⟩ := Metric.finite_approx_of_totallyBounded
    (totallyBounded_Ioo a b) δ hδ
  have ev1 : ∀ᶠ k in atTop, ∀ t ∈ T, dist (∫ x in S0 t, Df k x 0) (∫ x in S0 t, D0 x 0) < ε / 3 :=
    (hTf.eventually_all).2 fun t ht =>
      (Metric.tendsto_nhds.1 (hpt t (hTs ht).1 (hTs ht).2)) _ (by positivity)
  have ev2 := (Metric.tendsto_nhds.1 hcl) (ε / 3) (by positivity)
  filter_upwards [ev1, ev2] with k k1 k2 x hx
  obtain ⟨hxI, hxN⟩ := hx
  simp only [N, Set.mem_ofPred_eq, not_not] at hxN
  rw [hxN.2.1 hxI, hxN.1 k hxI]
  obtain ⟨t, htT, htx⟩ := Set.mem_iUnion₂.1 (hTc hxI)
  have ht := hTs htT
  have q1 : ∀ (G : V 1 → V 1) (hG : MemLp G 2 (volume.restrict E)),
      |(∫ y in S0 (co x), G y 0) - ∫ y in S0 t, G y 0| ≤ √δ * ‖hG.toLp G‖ := by
    intro G hG
    rw [Metric.mem_ball, Real.dist_eq] at htx
    have := abs_lt.1 htx
    rcases le_total t (co x) with hle | hle
    · refine (hinc G hG t (co x) ht.1 hle hxI.2).trans ?_
      gcongr; linarith
    · rw [abs_sub_comm]
      refine (hinc G hG (co x) t hxI.1 hle ht.2).trans ?_
      gcongr; linarith
  have r1 := q1 _ (h k).2.1
  have r2 := q1 _ h0.2.1
  have r3 := k1 t htT
  have r4 : √δ * ‖(h k).2.1.toLp (Df k)‖ ≤ √δ * C := by gcongr; exact hC k
  rw [Real.dist_eq] at r3 k2 ⊢
  rw [mul_add] at hδ'
  rw [abs_lt] at r3 k2 ⊢
  rw [abs_le] at r1 r2
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, k2.1, k2.2]

lemma unif_mono {n : ℕ} {A B : Set (V n)} (hAB : A ⊆ B) {u : ℕ → V n → ℝ} {v : V n → ℝ}
    (h : UniformlyOnModNull B u v) : UniformlyOnModNull A u v := by
  obtain ⟨N, hN, hu⟩ := h
  exact ⟨N, hN, hu.mono (Set.sdiff_subset_sdiff_left hAB)⟩

lemma unif_biUnion {n : ℕ} {ι : Type*} (T : Finset ι) (A : ι → Set (V n)) {u : ℕ → V n → ℝ}
    {v : V n → ℝ} (h : ∀ i ∈ T, UniformlyOnModNull (A i) u v) :
    UniformlyOnModNull (⋃ i ∈ T, A i) u v := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, fun U hU => by simp⟩
  | insert i T _ ih =>
    obtain ⟨N1, hN1, hu1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨N2, hN2, hu2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨N1 ∪ N2, measure_union_null hN1 hN2, ?_⟩
    intro U hU
    filter_upwards [hu1 U hU, hu2 U hU] with k a1 a2 x hx
    rw [Finset.set_biUnion_insert] at hx
    rcases hx.1 with h1 | h1
    · exact a1 x ⟨h1, fun h2 => hx.2 (Or.inl h2)⟩
    · exact a2 x ⟨h1, fun h2 => hx.2 (Or.inr h2)⟩

lemma ball_co (x : V 1) (r : ℝ) : Metric.ball x r = co ⁻¹' (Set.Ioo (co x - r) (co x + r)) := by
  ext y
  rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, Set.mem_preimage,
    Set.mem_Ioo, co_apply, PiLp.sub_apply]
  rw [abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma control_one : BoundaryControl 1 := by
  intro E hEo hEf hEb f Df f0 D0 h h0 hw hae
  have key : ∀ ε > 0, ∃ A : Set (V 1), IsClosed A ∧ A ⊆ E ∧ volume (E \ A) ≤ ENNReal.ofReal ε ∧
      UniformlyOnModNull A f f0 ∧ volume (frontier (E \ A)) = 0 := by
    intro ε hε
    obtain ⟨K, hKE, hKc, hK⟩ := hEo.measurableSet.exists_isCompact_sdiff_lt hEf.ne
      (ENNReal.ofReal_pos.2 hε).ne'
    have hr : ∀ x : V 1, ∃ r > 0, x ∈ K → Metric.closedBall x r ⊆ E := by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨r, hr, hrE⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hEo.mem_nhds (hKE hx))
        exact ⟨r, hr, fun _ => hrE⟩
      · exact ⟨1, one_pos, fun h => absurd h hx⟩
    choose r hr hrE using hr
    obtain ⟨T, hTK, hT⟩ := hKc.elim_nhds_subcover (fun x => Metric.ball x (r x))
      (fun x _ => Metric.ball_mem_nhds x (hr x))
    let A : Set (V 1) := ⋃ x ∈ T, Metric.closedBall x (r x)
    have hAc : IsClosed A := T.finite_toSet.isClosed_biUnion fun x _ => Metric.isClosed_closedBall
    have hAE : A ⊆ E := Set.iUnion₂_subset fun x hx => hrE x (hTK x hx)
    have hKA : K ⊆ A := hT.trans (Set.iUnion₂_mono fun x _ => Metric.ball_subset_closedBall)
    refine ⟨A, hAc, hAE, (measure_mono (Set.sdiff_subset_sdiff_right hKA)).trans hK.le, ?_, ?_⟩
    · apply unif_biUnion
      intro x hx
      obtain ⟨N, hN, hu⟩ := interval_unif E hEo.measurableSet f Df f0 D0 h h0 hw hae
        (co x - r x) (co x + r x) (by linarith [hr x])
        (by rw [← ball_co]; exact Metric.ball_subset_closedBall.trans (hrE x (hTK x hx)))
      refine ⟨N ∪ Metric.sphere x (r x), measure_union_null hN
        (Measure.addHaar_sphere_of_ne_zero _ _ (hr x).ne'), hu.mono ?_⟩
      intro y hy
      refine ⟨?_, fun h2 => hy.2 (Or.inl h2)⟩
      rw [← ball_co]
      exact lt_of_le_of_ne hy.1 fun h2 => hy.2 (Or.inr h2)
    · have hs : frontier (E \ A) ⊆ frontier E ∪ ⋃ x ∈ T, Metric.sphere x (r x) := by
        intro y hy
        rw [(hEo.sdiff hAc).frontier_eq] at hy
        by_cases hyE : y ∈ E
        · right
          have hyA : y ∈ A := by by_contra h2; exact hy.2 ⟨hyE, h2⟩
          obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 hyA
          refine Set.mem_iUnion₂.2 ⟨x, hx, ?_⟩
          by_contra hns
          have hyb : y ∈ Metric.ball x (r x) := lt_of_le_of_ne hxy hns
          obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy.1 _ Metric.isOpen_ball hyb
          exact hz2.2 (Set.mem_iUnion₂.2 ⟨x, hx, Metric.ball_subset_closedBall hz1⟩)
        · left
          rw [hEo.frontier_eq]
          exact ⟨closure_mono Set.sdiff_subset hy.1, hyE⟩
      refine measure_mono_null hs (measure_union_null hEb ?_)
      exact (measure_biUnion_null_iff T.countable_toSet).2 fun x _ =>
        Measure.addHaar_sphere_of_ne_zero _ _ (hr x).ne'
  choose! A hA1 hA2 hA3 hA4 hA5 using key
  refine ⟨A, fun _ => 0, fun ε hε => ⟨hA1 ε hε, hA2 ε hε, hA3 ε hε, hA4 ε hε⟩,
    tendsto_const_nhds, ?_⟩
  rw [isBigO_zero_right_iff]
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp [hA5 ε hε]

end OMA.P_mo_111229_c2

theorem OMA.solution : type_of% @OMA.S_mo_111229_c2.main := by
  intro n hn
  constructor
  · intro h
    by_contra hne
    exact OMA.P_mo_111229_c2.not_control (by omega) h
  · rintro rfl
    exact OMA.P_mo_111229_c2.control_one
