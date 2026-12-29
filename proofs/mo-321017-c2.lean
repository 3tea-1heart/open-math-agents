import OMAStatements.S_mo_321017_c2
import Mathlib
open MeasureTheory Topology Matrix
open scoped RealInnerProductSpace
namespace OMA.P_mo_321017_c2
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable abbrev e {d : ℕ} (j : Fin d) : E d := EuclideanSpace.single j 1
noncomputable def jac {d : ℕ} (w : Fin d → E d → ℝ) (x : E d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => fderiv ℝ (w i) x (e j)

lemma contDiff_partial {d : ℕ} {f : E d → ℝ} {n : ℕ∞} (hf : ContDiff ℝ (n + 1 : ℕ∞) f) (v : E d) :
    ContDiff ℝ n (fun x => fderiv ℝ f x v) := by
  have : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact this.clm_apply contDiff_const

lemma cs_partial {d : ℕ} {f : E d → ℝ} (hf : HasCompactSupport f) (v : E d) :
    HasCompactSupport (fun x => fderiv ℝ f x v) := by
  exact (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E d →L[ℝ] ℝ => L v) (by simp)

lemma symm2 {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ 2 f) (x v u : E d) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u = fderiv ℝ (fun y => fderiv ℝ f y u) x v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [fderiv_clm_apply h1 (differentiableAt_const _), fderiv_clm_apply h1 (differentiableAt_const _)]
  simpa using h u v

lemma pw_zero {d : ℕ} (o : Fin d) (w : Fin d → E d → ℝ) (hw : ∀ i, ContDiff ℝ 2 (w i)) (x : E d) :
    ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      fderiv ℝ (fun y => ∏ i ∈ Finset.univ.erase o, fderiv ℝ (w i) y (e (σ i))) x (e (σ o)) = 0 := by
  have hd : ∀ i v, DifferentiableAt ℝ (fun y => fderiv ℝ (w i) y v) x := fun i v =>
    ((contDiff_partial (n := 1) (by simpa [one_add_one_eq_two] using hw i) v).differentiable (by simp)) x
  have h1 : ∀ σ : Equiv.Perm (Fin d), fderiv ℝ (fun y => ∏ i ∈ Finset.univ.erase o, fderiv ℝ (w i) y (e (σ i))) x (e (σ o))
      = ∑ k ∈ Finset.univ.erase o, (∏ i ∈ (Finset.univ.erase o).erase k, fderiv ℝ (w i) x (e (σ i))) *
        fderiv ℝ (fun y => fderiv ℝ (w k) y (e (σ k))) x (e (σ o)) := by
    intro σ
    rw [fderiv_finsetProd (fun i _ => hd i _)]
    simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hko : k ≠ o := by simpa using hk
  set F : Equiv.Perm (Fin d) → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ((∏ i ∈ (Finset.univ.erase o).erase k, fderiv ℝ (w i) x (e (σ i))) *
        fderiv ℝ (fun y => fderiv ℝ (w k) y (e (σ k))) x (e (σ o))) with hF
  have h2 : ∀ σ, F (σ * Equiv.swap o k) = - F σ := by
    intro σ
    have : ∏ i ∈ (Finset.univ.erase o).erase k, fderiv ℝ (w i) x (e ((σ * Equiv.swap o k) i))
       = ∏ i ∈ (Finset.univ.erase o).erase k, fderiv ℝ (w i) x (e (σ i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      simp [Equiv.swap_apply_of_ne_of_ne hi.2 hi.1]
    simp only [hF, this, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hko.symm]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [symm2 (hw k) x (e (σ o)) (e (σ k))]
    push_cast; ring
  have h3 : ∑ σ, F σ = - ∑ σ, F σ := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap o k))]
    exact Finset.sum_congr rfl fun σ _ => by simpa using h2 σ
  change ∑ σ, F σ = 0
  linarith

lemma int_smooth {d : ℕ} (o : Fin d) (w : Fin d → E d → ℝ) (hw : ∀ i, ContDiff ℝ 2 (w i))
    (hc : ∀ i, HasCompactSupport (w i)) : ∫ x, (jac w x).det = 0 := by
  have hw1 : ∀ i v, ContDiff ℝ 1 (fun y => fderiv ℝ (w i) y v) := fun i v =>
    contDiff_partial (n := 1) (by simpa [one_add_one_eq_two] using hw i) v
  set P : Equiv.Perm (Fin d) → E d → ℝ := fun σ y => ∏ i ∈ Finset.univ.erase o, fderiv ℝ (w i) y (e (σ i)) with hP
  have hPc : ∀ σ, ContDiff ℝ 1 (P σ) := fun σ => contDiff_prod fun i _ => hw1 i _
  have hdet : ∀ x, (jac w x).det = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (P σ x * fderiv ℝ (w o) x (e (σ o))) := by
    intro x
    rw [← det_transpose, det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hP]; simp only []
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ o)]
    rfl
  have hcd : Continuous (w o) := (hw o).continuous
  have hint : ∀ σ, Integrable (fun x => P σ x * fderiv ℝ (w o) x (e (σ o))) := fun σ =>
    ((hPc σ).continuous.mul (hw1 o _).continuous).integrable_of_hasCompactSupport
      ((cs_partial (hc o) _).mul_left)
  have hint2 : ∀ σ v, Integrable (fun x => fderiv ℝ (P σ) x v * w o x) := fun σ v =>
    ((((hPc σ).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hcd).integrable_of_hasCompactSupport
      ((hc o).mul_left)
  simp_rw [hdet]
  rw [integral_finsetSum _ (fun σ _ => (hint σ).const_mul _)]
  have h4 : ∀ σ : Equiv.Perm (Fin d), ∫ x, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (P σ x * fderiv ℝ (w o) x (e (σ o)))
      = - ∫ x, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (fderiv ℝ (P σ) x (e (σ o)) * w o x) := by
    intro σ
    rw [integral_const_mul, integral_const_mul, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hint2 σ _) (hint σ) (((hPc σ).continuous.mul hcd).integrable_of_hasCompactSupport (hc o).mul_left)
      (fun x _ => (hPc σ).differentiable (by norm_num) x) (fun x _ => (hw o).differentiable (by norm_num) x)]
    ring
  simp_rw [h4]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun σ _ => (hint2 σ _).const_mul _)]
  rw [neg_eq_zero]
  rw [← integral_zero (E d) ℝ]
  congr 1; ext x
  have := pw_zero o w hw x
  calc _ = (∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * fderiv ℝ (P σ) x (e (σ o))) * w o x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ => by ring
    _ = 0 := by rw [this, zero_mul]

noncomputable def bmp (d : ℕ) (n : ℕ) : ContDiffBump (0 : E d) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    have : (0:ℝ) ≤ n := n.cast_nonneg
    linarith⟩

noncomputable def mol {d : ℕ} (n : ℕ) (g : E d → ℝ) : E d → ℝ :=
  convolution ((bmp d n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mol_contDiff {d : ℕ} (n : ℕ) {g : E d → ℝ} (hg : Continuous g) : ContDiff ℝ 2 (mol n g) :=
  (bmp d n).hasCompactSupport_normed.contDiff_convolution_left (n := 2) _
    (bmp d n).contDiff_normed hg.locallyIntegrable

lemma mol_fderiv {d : ℕ} (n : ℕ) {g : E d → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (x v : E d) : fderiv ℝ (mol n g) x v = mol n (fun y => fderiv ℝ g y v) x := by
  have hli : LocallyIntegrable ((bmp d n).normed volume) (volume : Measure (E d)) :=
    (bmp d n).continuous_normed.locallyIntegrable
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hli hg x
  unfold mol
  rw [h.fderiv]
  exact convolution_precompR_apply _ hli (hc.fderiv (𝕜 := ℝ)) (hg.continuous_fderiv (by norm_num)) x v

lemma mol_bound {d : ℕ} (n : ℕ) {g : E d → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (x : E d) :
    |mol n g x| ≤ C := by
  unfold mol
  rw [convolution_def]
  calc |∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) ((bmp d n).normed volume t) (g (x - t))|
      ≤ ∫ t, (bmp d n).normed volume t * C := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le ((bmp d n).integrable_normed.mul_const C)
        refine Filter.Eventually.of_forall fun t => ?_
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg ((bmp d n).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hC _) ((bmp d n).nonneg_normed t)
    _ = C := by rw [integral_mul_const, (bmp d n).integral_normed, one_mul]

lemma mol_tendsto {d : ℕ} {g : E d → ℝ} (hg : Continuous g) (x : E d) :
    Filter.Tendsto (fun n => mol n g x) Filter.atTop (𝓝 (g x)) := by
  apply ContDiffBump.convolution_tendsto_right_of_continuous _ hg
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma mol_cs {d : ℕ} (n : ℕ) {g : E d → ℝ} (hc : HasCompactSupport g) : HasCompactSupport (mol n g) :=
  HasCompactSupport.convolution _ (bmp d n).hasCompactSupport_normed hc

lemma mol_zero {d : ℕ} (n : ℕ) {g : E d → ℝ} {R : ℝ} (hR : ∀ x, R < ‖x‖ → g x = 0) (x : E d)
    (hx : R + 1 < ‖x‖) : mol n g x = 0 := by
  unfold mol
  rw [convolution_def]
  rw [← integral_zero (E d) ℝ]
  congr 1; ext t
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases ht : ‖t‖ < 1
  · rw [hR, mul_zero]
    have := norm_sub_norm_le x t
    linarith
  · have : t ∉ Function.support ((bmp d n).normed volume) := by
      rw [ContDiffBump.support_normed_eq]
      simp only [Metric.mem_ball, dist_zero_right, not_lt]
      refine le_trans ?_ (not_lt.1 ht)
      change 1 / ((n:ℝ) + 1) ≤ 1
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := n.cast_nonneg
      linarith
    rw [Function.notMem_support.1 this, zero_mul]

lemma int_C1 {d : ℕ} (o : Fin d) (w : Fin d → E d → ℝ) (hw : ∀ i, ContDiff ℝ 1 (w i))
    (hc : ∀ i, HasCompactSupport (w i)) : ∫ x, (jac w x).det = 0 := by
  have hcp : ∀ i j, Continuous (fun y => fderiv ℝ (w i) y (e j)) := fun i j =>
    ((hw i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hB : ∃ C : ℝ, ∀ i j x, |fderiv ℝ (w i) x (e j)| ≤ C := by
    have : ∀ i j, ∃ C : ℝ, ∀ x, |fderiv ℝ (w i) x (e j)| ≤ C := fun i j => by
      simpa using (hcp i j).bounded_above_of_compact_support (cs_partial (hc i) (e j))
    choose C hC using this
    refine ⟨∑ i, ∑ j, C i j, fun i j x => (hC i j x).trans ?_⟩
    have h0 : ∀ i j, 0 ≤ C i j := fun i j => (abs_nonneg _).trans (hC i j 0)
    exact (Finset.single_le_sum (f := fun j => C i j) (fun j _ => h0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, C i j) (fun i _ => Finset.sum_nonneg fun j _ => h0 i j) (Finset.mem_univ i))
  obtain ⟨C, hC⟩ := hB
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, R < ‖x‖ → ∀ j, fderiv ℝ (w o) x (e j) = 0 := by
    obtain ⟨R, hR⟩ := (hc o).fderiv (𝕜 := ℝ) |>.isCompact.isBounded.subset_closedBall 0
    refine ⟨R, fun x hx j => ?_⟩
    have : x ∉ tsupport (fderiv ℝ (w o)) := fun h => by
      have := hR h
      simp at this; linarith
    rw [image_eq_zero_of_notMem_tsupport this]; rfl
  have hjac : ∀ n x i j, jac (fun i => mol n (w i)) x i j = mol n (fun y => fderiv ℝ (w i) y (e j)) x := by
    intro n x i j
    exact mol_fderiv n (hw i) (hc i) x (e j)
  have h0 : ∀ n, ∫ x, (jac (fun i => mol n (w i)) x).det = 0 := fun n =>
    int_smooth o _ (fun i => mol_contDiff n (hw i).continuous) (fun i => mol_cs n (hc i))
  have hlim : Filter.Tendsto (fun n => ∫ x, (jac (fun i => mol n (w i)) x).det) Filter.atTop
      (𝓝 (∫ x, (jac w x).det)) := by
    apply tendsto_integral_of_dominated_convergence
      ((Metric.closedBall (0 : E d) (R + 1)).indicator fun _ => ((Fintype.card (Fin d)).factorial • C ^ (Fintype.card (Fin d)) : ℝ))
    · intro n
      apply Continuous.aestronglyMeasurable
      apply Continuous.matrix_det
      refine continuous_matrix fun i j => ?_
      simp_rw [hjac]
      exact (mol_contDiff n (hcp i j)).continuous
    · rw [integrable_indicator_iff measurableSet_closedBall]
      exact integrableOn_const (measure_closedBall_lt_top).ne
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E d) (R + 1)
      · rw [Set.indicator_of_mem hx]
        refine det_le (abv := AbsoluteValue.abs) fun i j => ?_
        rw [hjac]
        exact mol_bound n (hC i j) x
      · rw [Set.indicator_of_notMem hx, det_eq_zero_of_row_eq_zero o, norm_zero]
        intro j
        rw [hjac]
        exact mol_zero n (fun y hy => hR y hy j) x (by simpa using hx)
    · refine Filter.Eventually.of_forall fun x => ?_
      have hcd : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M.det) := continuous_id.matrix_det
      refine (hcd.tendsto (jac w x)).comp ?_
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      simp_rw [hjac]
      exact mol_tendsto (hcp i j) x
  simp_rw [h0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)

lemma pushCut {d : ℕ} (φ : E d → ℝ) (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 1)) (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    ∃ g : E d → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ x ∈ Metric.ball (0 : E d) r, g x = φ x := by
  let ψ : ContDiffBump (0 : E d) := ⟨r, (1 + r) / 2, h0, by linarith⟩
  refine ⟨fun x => ψ x * φ x, ?_, ψ.hasCompactSupport.mul_right, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : E d) 1
    · exact ψ.contDiff.contDiffAt.mul (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    · have : x ∉ tsupport ψ := by
        rw [ψ.tsupport_eq]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le, Metric.mem_ball, not_lt] at hx ⊢
        change (1 + r) / 2 < _
        linarith
      have h2 : (fun x => ψ x * φ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y hy
        rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · have : ψ x = 1 := ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [this]

lemma weak {n : ℕ} (φ : E (n + 1) → ℝ) (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 1))
    (H : E (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hH : ∀ x ∈ Metric.ball (0 : E (n + 1)) 1, ∀ i j, H x i j = fderiv ℝ (fderiv ℝ φ) x (e i) (e j))
    (χ : E (n + 1) → ℝ) (hχ : ContDiff ℝ 1 χ) (r : ℝ) (h0 : 0 < r) (h1 : r < 1)
    (hs : ∀ x, r ≤ ‖x‖ → χ x = 0) :
    Integrable (fun x => ∑ j, (H x).adjugate j 0 * fderiv ℝ χ x (e j)) ∧
    ∫ x, ∑ j, (H x).adjugate j 0 * fderiv ℝ χ x (e j) = 0 := by
  obtain ⟨g, hg, hgc, hgφ⟩ := pushCut φ hφ ((1 + r) / 2) (by linarith) (by linarith)
  have hχc : HasCompactSupport χ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E (n + 1)) r)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hs x hx.le
  let w : Fin (n + 1) → E (n + 1) → ℝ := fun i => if i = 0 then χ else fun x => fderiv ℝ g x (e i)
  have hw : ∀ i, ContDiff ℝ 1 (w i) := by
    intro i
    by_cases hi : i = 0
    · simp only [w, hi, if_true]; exact hχ
    · simp only [w, hi, if_false]
      exact contDiff_partial (n := 1) (by simpa [one_add_one_eq_two] using hg) _
  have hwc : ∀ i, HasCompactSupport (w i) := by
    intro i
    by_cases hi : i = 0
    · simp only [w, hi, if_true]; exact hχc
    · simp only [w, hi, if_false]; exact cs_partial hgc _
  have key : (fun x => ∑ j, (H x).adjugate j 0 * fderiv ℝ χ x (e j)) = fun x => (jac w x).det := by
    ext x
    by_cases hx : ‖x‖ < (1 + r) / 2
    · have hx1 : x ∈ Metric.ball (0 : E (n + 1)) 1 := by simp; linarith
      have hgx : g =ᶠ[𝓝 x] φ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : E (n + 1)) ((1 + r) / 2) by simpa using hx)] with y hy
        exact hgφ y hy
      have hj : jac w x = (H x).updateRow 0 (fun j => fderiv ℝ χ x (e j)) := by
        ext i j
        by_cases hi : i = 0
        · subst hi; simp [jac, w]
        · rw [updateRow_ne hi, hH x hx1]
          simp only [jac, w, hi, if_false]
          rw [symm2 hg, fderiv_clm_apply (((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x) (differentiableAt_const _)]
          simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
          rw [hgx.fderiv.fderiv_eq]
      rw [hj, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
      rfl
    · have hz : fderiv ℝ χ x = 0 := by
        have : χ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show r < ‖x‖ by linarith)] with y hy
          exact hs y (le_of_lt hy)
        rw [this.fderiv_eq]; simp
      rw [det_eq_zero_of_row_eq_zero 0]
      · simp [hz]
      · intro j; simp [jac, w, hz]
  rw [key]
  refine ⟨?_, int_C1 0 w hw hwc⟩
  apply Continuous.integrable_of_hasCompactSupport
  · apply Continuous.matrix_det
    exact continuous_matrix fun i j => ((hw i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  · apply HasCompactSupport.intro ((hwc 0).fderiv (𝕜 := ℝ)).isCompact
    intro x hx
    apply det_eq_zero_of_row_eq_zero 0
    intro j
    simp only [jac]
    rw [image_eq_zero_of_notMem_tsupport hx]; rfl

lemma snd_nonneg {d : ℕ} (φ : E d → ℝ) (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 1))
    (hc : ConvexOn ℝ (Metric.ball 0 1) φ) (x : E d) (hx : x ∈ Metric.ball (0 : E d) 1) (v : E d) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  set L : ℝ →ᵃ[ℝ] E d := AffineMap.lineMap x (x + v) with hL
  have hLa : ∀ t, L t = x + t • v := fun t => by simp [hL, AffineMap.lineMap_apply, add_comm]
  have hLd : ∀ t, HasDerivAt L v t := fun t => by
    have : (L : ℝ → E d) = fun t => x + t • v := funext hLa
    rw [this]
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hLc : Continuous L := by
    have : (L : ℝ → E d) = fun t => x + t • v := funext hLa
    rw [this]; fun_prop
  set T := L ⁻¹' Metric.ball (0 : E d) 1 with hT
  have hTo : IsOpen T := Metric.isOpen_ball.preimage hLc
  have h0 : (0 : ℝ) ∈ T := by simpa [hT, hLa] using hx
  have hd : ∀ t ∈ T, HasDerivAt (φ ∘ L) (fderiv ℝ φ (L t) v) t := fun t ht =>
    (((hφ.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t (hLd t)
  have hm : MonotoneOn (deriv (φ ∘ L)) T :=
    (hc.comp_affineMap L).monotoneOn_deriv fun t ht => (hd t ht).differentiableAt
  have h2 : HasDerivAt (fun t => fderiv ℝ φ (L t) v) (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
    have hx' : L 0 = x := by simp [hLa]
    have h3 : DifferentiableAt ℝ (fderiv ℝ φ) (L 0) := by
      rw [hx']
      exact ((hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h4 := (h3.hasFDerivAt.comp_hasDerivAt 0 (hLd 0)).clm_apply (hasDerivAt_const 0 v)
    simpa [hx'] using h4
  rw [hasDerivAt_iff_tendsto_slope] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hTo.mem_nhds h0)] with t ht htT
  rw [slope_def_field, ← (hd t htT).deriv, ← (hd 0 h0).deriv]
  rcases lt_or_gt_of_ne (show t ≠ 0 from ht) with h | h
  · exact div_nonneg_of_nonpos (sub_nonpos.2 (hm htT h0 h.le)) (by linarith)
  · exact div_nonneg (sub_nonneg.2 (hm h0 htT h.le)) (by linarith)

lemma adj_nonneg {n : ℕ} (φ : E (n + 1) → ℝ) (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 1))
    (hc : ConvexOn ℝ (Metric.ball 0 1) φ)
    (H : E (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hH : ∀ x ∈ Metric.ball (0 : E (n + 1)) 1, ∀ i j, H x i j = fderiv ℝ (fderiv ℝ φ) x (e i) (e j))
    (x : E (n + 1)) (hx : x ∈ Metric.ball (0 : E (n + 1)) 1) : 0 ≤ (H x).adjugate 0 0 := by
  have hp : (H x).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      have hsy := (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).isSymmSndFDerivAt (by simp)
      simp only [conjTranspose_apply, star_trivial, hH x hx]
      exact hsy _ _
    · intro v
      have h := snd_nonneg φ hφ hc x hx (∑ i, v i • e i)
      have h2 : star v ⬝ᵥ (H x *ᵥ v) = fderiv ℝ (fderiv ℝ φ) x (∑ i, v i • e i) (∑ i, v i • e i) := by
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, dotProduct, mulVec,
          hH x hx, smul_eq_mul, Finset.mul_sum, Pi.star_apply, star_trivial]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h2]; exact h
  rw [adjugate_fin_succ_eq_det_submatrix]
  simpa using (hp.submatrix (Fin.succAbove 0)).det_nonneg

noncomputable def refl {d : ℕ} (u : E d) : E d ≃ₗᵢ[ℝ] E d := (ℝ ∙ u)ᗮ.reflection

lemma refl_apply {d : ℕ} (u x : E d) (k : Fin d) :
    refl u x k = x k - 2 * (⟪u, x⟫ / ‖u‖ ^ 2) * u k := by
  unfold refl
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [two_smul]
  ring

lemma refl_e {d : ℕ} (j : Fin d) (x : E d) (k : Fin d) :
    refl (e j) x k = if k = j then - x k else x k := by
  rw [refl_apply]
  by_cases h : k = j
  · subst h; simp [EuclideanSpace.inner_single_left]; ring
  · simp [EuclideanSpace.inner_single_left, h]

lemma nsq {d : ℕ} {i j : Fin d} (h : i ≠ j) (a : ℝ) : ‖e i - a • e j‖ ^ 2 = 1 + a ^ 2 := by
  rw [norm_sub_sq_real, norm_smul]
  simp [EuclideanSpace.inner_single_left, inner_smul_right, h]

lemma refl_ij {d : ℕ} {i j : Fin d} (h : i ≠ j) (a : ℝ) (x : E d) (k : Fin d) :
    refl (e i - a • e j) x k = x k - 2 * ((x i - a * x j) / (1 + a ^ 2)) *
      ((if k = i then 1 else 0) - a * (if k = j then 1 else 0)) := by
  rw [refl_apply, nsq h]
  simp [EuclideanSpace.inner_single_left, inner_sub_left, inner_smul_left]

lemma int_refl {d : ℕ} (u : E d) (f : E d → ℝ) : ∫ x, f (refl u x) = ∫ x, f x :=
  (refl u).measurePreserving.integral_comp (refl u).toHomeomorph.measurableEmbedding f

lemma int5 {d : ℕ} {f1 f2 f3 f4 f5 : E d → ℝ} (h1 : Integrable f1) (h2 : Integrable f2) (h3 : Integrable f3)
    (h4 : Integrable f4) (h5 : Integrable f5) : ∫ x, (f1 x + f2 x + f3 x + f4 x + f5 x) =
      (∫ x, f1 x) + (∫ x, f2 x) + (∫ x, f3 x) + (∫ x, f4 x) + ∫ x, f5 x := by
  have h12 : Integrable (fun x => f1 x + f2 x) := h1.add h2
  have h123 : Integrable (fun x => f1 x + f2 x + f3 x) := h12.add h3
  have h1234 : Integrable (fun x => f1 x + f2 x + f3 x + f4 x) := h123.add h4
  rw [integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

/-- The moments of a radial weight. -/
lemma moments {n : ℕ} (wt : ℝ → ℝ) (hwt : Continuous wt) (h0 : ∀ s, 0 ≤ wt s) (h1 : ∀ s, 1 ≤ s → wt s = 0) :
    ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 4 - 7 / 8 * (‖x‖ ^ 2 * x 0 ^ 2)) ≤
      ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (-(1 / (8 * ((n : ℝ) + 2))) * ‖x‖ ^ 4) := by
  have hint : ∀ g : E (n + 2) → ℝ, Continuous g → Integrable (fun x => wt (‖x‖ ^ 2) * g x) := by
    intro g hg
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E (n + 2)) 1)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [h1 _ (by nlinarith), zero_mul]
  have hinv : ∀ (u : E (n + 2)) (g : E (n + 2) → ℝ),
      ∫ x, wt (‖x‖ ^ 2) * g (refl u x) = ∫ x, wt (‖x‖ ^ 2) * g x := by
    intro u g
    rw [← int_refl u (fun x => wt (‖x‖ ^ 2) * g x)]
    simp
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  set A := ∫ x : E (n + 2), wt (‖x‖ ^ 2) * x 0 ^ 4 with hA
  set M := ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 2 * x 1 ^ 2) with hM
  set N := ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (‖x‖ ^ 2 * x 0 ^ 2) with hN
  have hM0 : 0 ≤ M := integral_nonneg fun x => mul_nonneg (h0 _) (by positivity)
  have hA1 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * x 1 ^ 4 = A := by
    rw [hA, ← hinv (e 0 - (1 : ℝ) • e 1) (fun x => x 0 ^ 4)]
    congr 1; ext x
    simp only [refl_ij h01]
    simp; left; ring
  have hT1 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 3 * x 1) = 0 := by
    have := hinv (e 1) (fun x => x 0 ^ 3 * x 1)
    simp only [refl_e, h01, if_false, if_true, mul_neg, integral_neg] at this
    linarith
  have hT2 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 * x 1 ^ 3) = 0 := by
    have := hinv (e 0) (fun x => x 0 * x 1 ^ 3)
    simp only [refl_e, h01.symm, if_false, if_true, neg_mul, mul_neg, integral_neg] at this
    linarith
  have hAM : A = 3 * M := by
    have h := hinv (e 0 - (2 : ℝ) • e 1) (fun x => x 0 ^ 4)
    have h2 : ∀ x : E (n + 2), wt (‖x‖ ^ 2) * (refl (e 0 - (2 : ℝ) • e 1) x 0) ^ 4 =
        81 / 625 * (wt (‖x‖ ^ 2) * x 0 ^ 4) + 432 / 625 * (wt (‖x‖ ^ 2) * (x 0 ^ 3 * x 1))
        + 864 / 625 * (wt (‖x‖ ^ 2) * (x 0 ^ 2 * x 1 ^ 2)) + 768 / 625 * (wt (‖x‖ ^ 2) * (x 0 * x 1 ^ 3))
        + 256 / 625 * (wt (‖x‖ ^ 2) * x 1 ^ 4) := by
      intro x
      rw [refl_ij h01]
      simp only [if_true, h01, if_false]
      ring
    simp only [h2] at h
    have i1 := (hint (fun x => x 0 ^ 4) (by fun_prop)).const_mul (81 / 625)
    have i2 := (hint (fun x => x 0 ^ 3 * x 1) (by fun_prop)).const_mul (432 / 625)
    have i3 := (hint (fun x => x 0 ^ 2 * x 1 ^ 2) (by fun_prop)).const_mul (864 / 625)
    have i4 := (hint (fun x => x 0 * x 1 ^ 3) (by fun_prop)).const_mul (768 / 625)
    have i5 := (hint (fun x => x 1 ^ 4) (by fun_prop)).const_mul (256 / 625)
    replace h := (int5 i1 i2 i3 i4 i5).symm.trans h
    simp only [integral_const_mul] at h
    rw [hT1, hT2, hA1, ← hA, ← hM] at h
    linarith
  have hMj : ∀ j : Fin (n + 2), j ≠ 0 → ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 2 * x j ^ 2) = M := by
    intro j hj
    by_cases hj1 : j = 1
    · rw [hj1]
    rw [hM, ← hinv (e 1 - (1 : ℝ) • e j) (fun x => x 0 ^ 2 * x 1 ^ 2)]
    congr 1; ext x
    simp only [refl_ij (Ne.symm hj1), h01, hj.symm, Ne.symm hj1, if_true, if_false]
    ring
  have hNj : ∀ j : Fin (n + 2), ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (‖x‖ ^ 2 * x j ^ 2) = N := by
    intro j
    by_cases hj : j = 0
    · rw [hj]
    rw [hN, ← hinv (e 0 - (1 : ℝ) • e j) (fun x => ‖x‖ ^ 2 * x 0 ^ 2)]
    congr 1; ext x
    simp only [refl_ij (Ne.symm hj), LinearIsometryEquiv.norm_map, Ne.symm hj, if_true, if_false]
    ring
  have hns : ∀ x : E (n + 2), ‖x‖ ^ 2 = ∑ j, x j ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hN1 : N = A + (n + 1) * M := by
    have : N = ∑ j : Fin (n + 2), ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 2 * x j ^ 2) := by
      rw [← integral_finsetSum _ (fun j _ => hint (fun x => x 0 ^ 2 * x j ^ 2) (by fun_prop)), hN]
      congr 1; ext x
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hns]; ring
    rw [this, Fin.sum_univ_succ, Finset.sum_congr rfl (fun i _ => hMj (Fin.succ i) (Fin.succ_ne_zero i))]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    congr 1
    rw [hA]; congr 1; ext x; ring
  have hN2 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * ‖x‖ ^ 4 = (n + 2) * N := by
    have : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * ‖x‖ ^ 4 = ∑ j : Fin (n + 2), ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (‖x‖ ^ 2 * x j ^ 2) := by
      rw [← integral_finsetSum _ (fun j _ => hint (fun x => ‖x‖ ^ 2 * x j ^ 2) (by fun_prop))]
      congr 1; ext x
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← hns]; ring
    rw [this, Finset.sum_congr rfl (fun i _ => hNj i)]
    simp
  have hL : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (x 0 ^ 4 - 7 / 8 * (‖x‖ ^ 2 * x 0 ^ 2)) = A - 7 / 8 * N := by
    rw [hA, hN, ← integral_const_mul, ← integral_sub (hint (fun x => x 0 ^ 4) (by fun_prop))
      ((hint (fun x => ‖x‖ ^ 2 * x 0 ^ 2) (by fun_prop)).const_mul _)]
    congr 1; ext x; ring
  have hR : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (-(1 / (8 * ((n : ℝ) + 2))) * ‖x‖ ^ 4) = - (N / 8) := by
    have : ∀ x : E (n + 2), wt (‖x‖ ^ 2) * (-(1 / (8 * ((n : ℝ) + 2))) * ‖x‖ ^ 4) =
      (-(1 / (8 * ((n : ℝ) + 2)))) * (wt (‖x‖ ^ 2) * ‖x‖ ^ 4) := fun x => by ring
    simp only [this]
    rw [integral_const_mul, hN2]
    field_simp
  rw [hL, hR]
  have : (0 : ℝ) ≤ n * M := by positivity
  nlinarith

lemma sphere_finite (n : ℕ) : μHE[n + 1] (Metric.sphere (0 : E (n + 2)) 1) < ⊤ := by
  have hv : ‖(e 0 : E (n + 2))‖ = 1 := by simp
  set v : E (n + 2) := e 0 with hvdef
  let F := (ℝ ∙ v)ᗮ
  have hfr : Module.finrank ℝ F = n + 1 := by
    have : Fact (Module.finrank ℝ (E (n + 2)) = (n + 1) + 1) := ⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton (by intro h; simp [h] at hv)
  let f : F → E (n + 2) := fun w => stereoInvFunAux v (w : E (n + 2))
  have hf : ContDiff ℝ 1 f := contDiff_stereoInvFunAux.comp F.subtypeL.contDiff
  have hf2 : ContDiff ℝ 1 (fun w => - f w) := hf.neg
  let B := Metric.closedBall (0 : F) 2
  have hB : μH[((n + 1 : ℕ) : ℝ)] B < ⊤ := by
    have h := isAddHaarMeasure_hausdorffMeasure (E := F)
    rw [hfr] at h
    exact (isCompact_closedBall (0 : F) 2).measure_lt_top
  have him : ∀ g : F → E (n + 2), ContDiff ℝ 1 g → μH[((n + 1 : ℕ) : ℝ)] (g '' B) < ⊤ := by
    intro g hg
    obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (s := B) (by norm_num) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    refine lt_of_le_of_lt (hK.hausdorffMeasure_image_le (by positivity)) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)) hB
  have hhalf : ∀ x : E (n + 2), ‖x‖ = 1 → ⟪v, x⟫ ≤ 0 → x ∈ f '' B := by
    intro x hx hvx
    have hne : x ≠ v := by
      rintro rfl
      rw [real_inner_self_eq_norm_sq, hx] at hvx; norm_num at hvx
    have h := congrArg Subtype.val (stereo_left_inv hv (x := ⟨x, by simpa using hx⟩) hne)
    set y : F := stereoToFun v x
    have hy : f y = x := h
    refine ⟨y, ?_, hy⟩
    have hvy : ⟪v, (y : E (n + 2))⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    have h2 : ⟪v, x⟫ = (‖(y : E (n + 2))‖ ^ 2 + 4)⁻¹ * (‖(y : E (n + 2))‖ ^ 2 - 4) := by
      rw [← hy]
      simp only [f, stereoInvFunAux_apply, inner_smul_right, inner_add_right, hvy, real_inner_self_eq_norm_sq, hv]
      ring
    rw [h2] at hvx
    have h3 : ‖(y : E (n + 2))‖ ^ 2 - 4 ≤ 0 := by
      by_contra h4
      push Not at h4
      have : 0 < (‖(y : E (n + 2))‖ ^ 2 + 4)⁻¹ * (‖(y : E (n + 2))‖ ^ 2 - 4) := by positivity
      linarith
    have h5 : ‖y‖ ≤ 2 := by
      change ‖(y : E (n + 2))‖ ≤ 2
      nlinarith [norm_nonneg (y : E (n + 2))]
    simpa [B] using h5
  have hsub : Metric.sphere (0 : E (n + 2)) 1 ⊆ f '' B ∪ (fun w => - f w) '' B := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    rcases le_total ⟪v, x⟫ 0 with h | h
    · exact Or.inl (hhalf x hx1 h)
    · right
      obtain ⟨y, hy, hyx⟩ := hhalf (-x) (by simpa using hx1) (by simpa using h)
      exact ⟨y, hy, by simp [hyx]⟩
  rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
  have h6 : μH[((n + 1 : ℕ) : ℝ)] (Metric.sphere (0 : E (n + 2)) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_union_le _ _)
      (ENNReal.add_lt_top.2 ⟨him f hf, him _ hf2⟩))
  rw [ENNReal.smul_def]
  exact ENNReal.mul_lt_top (by simp) h6

lemma int_sphere {d m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (R : E d ≃ₗᵢ[ℝ] E d) (f : E d → G) :
    ∫ x in Metric.sphere (0 : E d) 1, f (R x) ∂μHE[m] = ∫ x in Metric.sphere (0 : E d) 1, f x ∂μHE[m] := by
  have h := (R.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m).setIntegral_preimage_emb
    R.toHomeomorph.measurableEmbedding f (Metric.sphere (0 : E d) 1)
  rw [← h]
  congr 2
  ext x; simp

lemma int_sphere_neg {d m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (R : E d ≃ₗᵢ[ℝ] E d) (f : E d → G)
    (h : ∀ x, f (R x) = - f x) : ∫ x in Metric.sphere (0 : E d) 1, f x ∂μHE[m] = 0 := by
  have h1 := int_sphere (m := m) R f
  simp only [h, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ x in Metric.sphere (0 : E d) 1, f x ∂μHE[m] = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; simp
  simpa using h2

noncomputable def VV (n : ℕ) (x : E (n + 2)) : E (n + 2) := (1 / 8 + x 0 ^ 2) • x - x 0 • e 0

lemma VV_apply (n : ℕ) (x : E (n + 2)) (i : Fin (n + 2)) :
    VV n x i = (1 / 8 + x 0 ^ 2) * x i - x 0 * (if i = 0 then 1 else 0) := by
  simp [VV]

lemma VV_smooth (n : ℕ) (k : WithTop ℕ∞) : ContDiff ℝ k (VV n) := by
  unfold VV; fun_prop

lemma shell {d : ℕ} (q G : E d → ℝ) (hq : ContinuousOn q (Metric.closedBall 0 1)) (hG : Continuous G)
    (h : ∀ x, ‖x‖ = 1 → q x = G x) (η : ℝ) (hη : 0 < η) :
    ∃ a : ℝ, 1 / 2 ≤ a ∧ a < 1 ∧ ∀ x ∈ Metric.closedBall (0 : E d) 1, a < ‖x‖ ^ 2 → q x ≤ G x + η := by
  set K := Metric.closedBall (0 : E d) 1 ∩ (fun x => q x - G x) ⁻¹' Set.Ici η with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : E d) 1).of_isClosed_subset
    ((hq.sub hG.continuousOn).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Ici) Set.inter_subset_left
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, le_rfl, by norm_num, fun x hx _ => ?_⟩
    by_contra hc
    have : x ∈ K := ⟨hx, by simp only [Set.mem_preimage, Set.mem_Ici]; linarith⟩
    rw [he] at this; exact this
  · obtain ⟨m, hm, hmax⟩ := hKc.exists_isMaxOn hne (f := fun x => ‖x‖ ^ 2) (by fun_prop)
    have hm1 : ‖m‖ ≤ 1 := by simpa using hm.1
    have hm2 : ‖m‖ ≠ 1 := fun h1 => by
      have := hm.2
      simp only [Set.mem_preimage, Set.mem_Ici, h m h1] at this; linarith
    have hm3 : ‖m‖ < 1 := lt_of_le_of_ne hm1 hm2
    refine ⟨max (1 / 2) (‖m‖ ^ 2), le_max_left _ _, max_lt (by norm_num) (by nlinarith [norm_nonneg m]), fun x hx hxa => ?_⟩
    by_contra hc
    have hxK : x ∈ K := ⟨hx, by simp only [Set.mem_preimage, Set.mem_Ici]; linarith⟩
    have h1 : ‖x‖ ^ 2 ≤ ‖m‖ ^ 2 := hmax hxK
    have := le_max_right (1 / 2 : ℝ) (‖m‖ ^ 2)
    linarith

lemma theta (a b : ℝ) (hab : a < b) : ∃ θ wt : ℝ → ℝ, Continuous wt ∧ (∀ s, 0 ≤ wt s) ∧ (∀ s, wt s ≠ 0 → a < s ∧ s < b) ∧
    0 < wt ((a + b) / 2) ∧ ContDiff ℝ 1 θ ∧ (∀ s, HasDerivAt θ (-wt s) s) ∧ (∀ s, 0 ≤ θ s) ∧ ∀ s, b ≤ s → θ s = 0 := by
  set wt : ℝ → ℝ := fun s => max 0 ((s - a) * (b - s)) with hw
  have hc : Continuous wt := by fun_prop
  have h0 : ∀ s, 0 ≤ wt s := fun s => le_max_left _ _
  have h1 : ∀ s, wt s ≠ 0 → a < s ∧ s < b := by
    intro s hs
    by_contra hcon
    apply hs
    apply max_eq_left
    rcases le_or_gt s a with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have : b ≤ s := by
        by_contra h3; exact hcon ⟨h, not_le.1 h3⟩
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hd : ∀ s, HasDerivAt (fun s => ∫ t in s..b, wt t) (-wt s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hz : ∀ s, b ≤ s → ∫ t in s..b, wt t = 0 := by
    intro s hs
    rw [intervalIntegral.integral_symm, neg_eq_zero]
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le hs] at ht
    by_contra h3
    have := (h1 t h3).2
    linarith [ht.1]
  refine ⟨fun s => ∫ t in s..b, wt t, wt, hc, h0, h1, ?_, ?_, hd, ?_, hz⟩
  · apply lt_max_of_lt_right
    exact mul_pos (by linarith) (by linarith)
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hd s).differentiableAt, ?_⟩
    rw [show deriv (fun s => ∫ t in s..b, wt t) = fun s => - wt s from funext fun s => (hd s).deriv]
    exact hc.neg
  · intro s
    rcases le_total s b with h | h
    · exact intervalIntegral.integral_nonneg h fun t _ => h0 t
    · exact (hz s h).ge

lemma contra {n : ℕ} (φ : E (n + 2) → ℝ) (hφ : ContDiffOn ℝ 2 φ (Metric.ball 0 1))
    (hc : ConvexOn ℝ (Metric.ball 0 1) φ)
    (H : E (n + 2) → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (hHc : ContinuousOn H (Metric.closedBall 0 1))
    (hH : ∀ x ∈ Metric.ball (0 : E (n + 2)) 1, ∀ i j, H x i j = fderiv ℝ (fderiv ℝ φ) x (e i) (e j))
    (hb : ∀ x : E (n + 2), ‖x‖ = 1 → ∑ j, (H x).adjugate j 0 * x j = VV n x 0) : False := by
  set q : E (n + 2) → ℝ := fun x => x 0 * ∑ j, (H x).adjugate j 0 * x j with hq
  set G : E (n + 2) → ℝ := fun x => x 0 ^ 4 - 7 / 8 * (‖x‖ ^ 2 * x 0 ^ 2) with hGd
  have hGc : Continuous G := by fun_prop
  have hqc : ContinuousOn q (Metric.closedBall 0 1) := by
    have h1 : ∀ j, ContinuousOn (fun x => (H x).adjugate j 0) (Metric.closedBall 0 1) := by
      intro j
      have : Continuous (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ => M.adjugate j 0) :=
        (continuous_id.matrix_adjugate).matrix_elem j 0
      exact this.comp_continuousOn hHc
    refine ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum _ fun j _ => (h1 j).mul (by fun_prop))
  have hqG : ∀ x, ‖x‖ = 1 → q x = G x := by
    intro x hx
    simp only [hq, hGd]
    rw [hb x hx, VV_apply, hx]; simp; ring
  set η : ℝ := 1 / (64 * ((n : ℝ) + 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨a, ha1, ha2, hsh⟩ := shell q G hqc hGc hqG η hη0
  set b := (1 + a) / 2 with hbdef
  obtain ⟨θ, wt, hwc, hw0, hw1, hwp, hθc, hθd, hθ0, hθz⟩ := theta a b (by rw [hbdef]; linarith)
  have hb1 : b < 1 := by rw [hbdef]; linarith
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hwz : ∀ s, 1 ≤ s → wt s = 0 := fun s hs => by
    by_contra h; linarith [(hw1 s h).2]
  set χ : E (n + 2) → ℝ := fun x => x 0 * θ (‖x‖ ^ 2) with hχ
  have hχc : ContDiff ℝ 1 χ := by
    apply ContDiff.mul (by fun_prop)
    exact hθc.comp (contDiff_norm_sq ℝ)
  have hχd : ∀ x j, fderiv ℝ χ x (e j) = (if j = 0 then 1 else 0) * θ (‖x‖ ^ 2) - 2 * (x 0 * wt (‖x‖ ^ 2) * x j) := by
    intro x j
    have h1 : HasFDerivAt (fun x : E (n + 2) => x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2)) : E (n + 2) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2)) : E (n + 2) →L[ℝ] ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun x : E (n + 2) => ‖x‖ ^ 2) (2 • (innerSL ℝ x)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h3 := h1.mul ((hθd (‖x‖ ^ 2)).comp_hasFDerivAt x h2)
    have h4 : fderiv ℝ χ x = _ := HasFDerivAt.fderiv h3
    rw [h4]
    simp [EuclideanSpace.inner_single_right, Pi.single_apply, eq_comm]
    ring
  obtain ⟨hJi, hJ0⟩ := weak φ hφ H hH χ hχc (Real.sqrt b) (Real.sqrt_pos.2 hb0)
    (by rw [Real.sqrt_lt' one_pos]; simpa using hb1) (by
      intro x hx
      have : b ≤ ‖x‖ ^ 2 := (Real.sqrt_le_left (norm_nonneg x)).1 hx
      simp only [hχ]; rw [hθz _ this, mul_zero])
  have hJ : ∀ x, ∑ j, (H x).adjugate j 0 * fderiv ℝ χ x (e j) =
      (H x).adjugate 0 0 * θ (‖x‖ ^ 2) - 2 * (wt (‖x‖ ^ 2) * q x) := by
    intro x
    simp only [hχd, mul_sub, Finset.sum_sub_distrib, hq, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ g : E (n + 2) → ℝ, Continuous g → Integrable (fun x => wt (‖x‖ ^ 2) * g x) := by
    intro g hg
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E (n + 2)) 1)
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [hwz _ (by nlinarith), zero_mul]
  have hle : ∀ x, -(2 * (wt (‖x‖ ^ 2) * (G x + η))) ≤ ∑ j, (H x).adjugate j 0 * fderiv ℝ χ x (e j) := by
    intro x
    rw [hJ]
    by_cases hx : ‖x‖ < 1
    · have h1 := mul_nonneg (adj_nonneg φ hφ hc H hH x (by simpa using hx)) (hθ0 (‖x‖ ^ 2))
      have h2 : wt (‖x‖ ^ 2) * q x ≤ wt (‖x‖ ^ 2) * (G x + η) := by
        by_cases hw : wt (‖x‖ ^ 2) = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left (hsh x (by simpa using hx.le) (hw1 _ hw).1) (hw0 _)
      linarith
    · have h1 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
      rw [hwz _ h1, hθz _ (by linarith)]; simp
  have h1 : ∫ x : E (n + 2), -(2 * (wt (‖x‖ ^ 2) * (G x + η))) ≤ 0 := by
    rw [← hJ0]
    exact integral_mono ((hint _ (by fun_prop)).const_mul 2).neg hJi hle
  rw [integral_neg, integral_const_mul] at h1
  have h2 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (G x + η) = (∫ x : E (n + 2), wt (‖x‖ ^ 2) * G x) + ∫ x : E (n + 2), wt (‖x‖ ^ 2) * η := by
    rw [← integral_add (hint G hGc) (hint (fun _ => η) continuous_const)]
    congr 1; ext x; ring
  have h3 := moments wt hwc hw0 hwz (n := n)
  have h4 : ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (-(1 / (8 * ((n : ℝ) + 2))) * ‖x‖ ^ 4) ≤ ∫ x : E (n + 2), wt (‖x‖ ^ 2) * (-(2 * η)) := by
    apply integral_mono (hint _ (by fun_prop)) (hint _ continuous_const)
    intro x
    by_cases hw : wt (‖x‖ ^ 2) = 0
    · simp [hw]
    · apply mul_le_mul_of_nonneg_left _ (hw0 _)
      have h5 : 1 / 2 ≤ ‖x‖ ^ 2 := ha1.trans (hw1 _ hw).1.le
      have h6 : 1 / 4 ≤ ‖x‖ ^ 4 := by nlinarith
      have h7 : (1 / (8 * ((n : ℝ) + 2))) = 8 * η := by rw [hη]; field_simp; norm_num
      rw [h7]
      nlinarith
  rw [integral_mul_const] at h2 h4
  have h8 : 0 < ∫ x : E (n + 2), wt (‖x‖ ^ 2) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := Real.sqrt ((a + b) / 2) • e 0) (by fun_prop)
    · apply HasCompactSupport.intro (isCompact_closedBall (0 : E (n + 2)) 1)
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hwz _ (by nlinarith)
    · intro x; exact hw0 _
    · rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
      simpa using hwp.ne'
  have h9 : 0 < (∫ x : E (n + 2), wt (‖x‖ ^ 2)) * η := mul_pos h8 hη0
  simp only [hGd] at h2 h1
  linarith
end OMA.P_mo_321017_c2

open OMA.S_mo_321017_c2 OMA.P_mo_321017_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_321017_c2.main := by
  intro d hd
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hfr : frontier (Metric.ball (0 : E (n + 2)) 1) = Metric.sphere 0 1 := frontier_ball _ one_ne_zero
  have hcl : closure (Metric.ball (0 : E (n + 2)) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  refine ⟨Metric.ball 0 1, fun x => x, VV n, Metric.isOpen_ball, ⟨0, by simp⟩, Metric.isBounded_ball,
    convex_ball _ _, ?_, VV_smooth n _, ?_, ?_, ?_⟩
  · intro x hx
    rw [hfr] at hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    refine ⟨hx1, fun y => ‖y‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, 2, by norm_num, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      simp only [Metric.mem_ball, dist_zero_right]
      constructor
      · intro h; nlinarith [norm_nonneg y]
      · intro h; nlinarith [norm_nonneg y]
    · rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext y; simp [two_smul]
  · unfold OMA.S_mo_321017_c2.Balanced
    rw [hfr, show n + 2 - 1 = n + 1 by omega]
    refine ⟨?_, ?_, ?_⟩
    · apply Measure.integrableOn_of_bounded (M := 3) (sphere_finite n).ne
        (VV_smooth n 0).continuous.aestronglyMeasurable
      refine (ae_restrict_iff' Metric.isClosed_sphere.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx1 : ‖x‖ = 1 := by simpa using hx
      have h0 : |x 0| ≤ 1 := by rw [← hx1]; exact PiLp.norm_apply_le x 0
      have h02 : x 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
      unfold VV
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hx1, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [EuclideanSpace.norm_single, norm_one]
      linarith
    · apply int_sphere_neg (LinearIsometryEquiv.neg ℝ)
      intro x
      ext i
      simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, VV_apply]
      ring
    · intro i j
      by_cases hij : i = j
      · subst hij; simp
      apply int_sphere_neg (refl (e j))
      intro x
      have hji : ¬ j = i := fun h => hij h.symm
      simp only [VV_apply, refl_e, hij, if_true, if_false]
      by_cases hj : j = 0
      · subst hj
        simp only [hij, if_true, if_false]; ring
      · have : ¬ (0 = j) := fun h => hj h.symm
        simp only [this, hj, if_false]; ring
  · intro x hx
    rw [hfr] at hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have : ⟪VV n x, x⟫ = 1 / 8 := by
      unfold VV
      rw [inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hx1]
      simp [EuclideanSpace.inner_single_left]
      ring
    rw [this]; norm_num
  · rintro ⟨φ, hc, hφ, H, hHc, hH, hb⟩
    rw [hcl] at hHc
    rw [hfr] at hb
    refine contra φ hφ hc H hHc ?_ ?_
    · intro x hx i j
      rw [hH x hx]
      simp [hessian, iteratedFDeriv_two_apply]
    · intro x hx
      rw [← hb x (by simpa using hx) 0]
      simp [mulVec, dotProduct]
