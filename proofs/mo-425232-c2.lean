import OMAStatements.S_mo_425232_c2

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace OMA.P_mo_425232_c2
open OMA.S_mo_425232_c2

lemma ae_ne {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ x : E n, x ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  exact Measure.ae_ne volume 0

lemma locInt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n - 1) :
    LocallyIntegrable (fun x : E n => (‖x‖ ^ k)⁻¹) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E n)
  refine IntegrableOn.mono_set ?_ hR
  rw [integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (r ^ k)⁻¹)]
  have : IntegrableOn (fun y : ℝ => y ^ (n - 1 - k)) (Ioo 0 R) :=
    ((continuous_pow _).integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self
  refine this.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : y ≠ 0 := hy.1.ne'
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hy0), ← pow_add]
  congr 1; omega

lemma polar {n : ℕ} (hn : 1 ≤ n) (f : E n → ℝ) (hf : Integrable f) :
    ∫ x, f x = ∫ θ : Metric.sphere (0 : E n) 1, ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * f (r • (θ : E n)) ∂volume ∂(volume : Measure (E n)).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have hmp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
  have hme := (homeomorphUnitSphereProd (E n)).measurableEmbedding
  let g : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) → ℝ := fun p => f ((p.2 : ℝ) • (p.1 : E n))
  have hg : ∀ x : ({0}ᶜ : Set (E n)), g (homeomorphUnitSphereProd (E n) x) = f x := by
    intro x
    have := homeomorphUnitSphereProd_symm_apply_coe (E n) (homeomorphUnitSphereProd (E n) x)
    simp only [Homeomorph.symm_apply_apply] at this
    simp only [g]
    rw [← this]
  have h1 : ∫ x, f x = ∫ x : ({0}ᶜ : Set (E n)), f x ∂(volume.comap Subtype.val) := by
    have h0 : (volume : Measure (E n)).restrict ({0}ᶜ : Set (E n)) = volume :=
      Measure.restrict_eq_self_of_ae_mem (ae_ne hn)
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, h0]
  have hint : Integrable g ((volume : Measure (E n)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1))) := by
    rw [← hmp.integrable_comp_emb hme]
    have : g ∘ (homeomorphUnitSphereProd (E n)) = f ∘ Subtype.val := by
      funext x; exact hg x
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  rw [h1, ← integral_congr_ae (Eventually.of_forall hg), hmp.integral_comp hme, integral_prod _ hint]
  congr 1
  funext θ
  simp only [finrank_euclideanSpace, Fintype.card_fin, g]
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  rw [← integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ (n - 1) * f (r • (θ : E n)))]
  congr 1
  funext r
  have hr : (0 : ℝ) < r := r.2
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma key_int {n : ℕ} (hn : 1 ≤ n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x : E n => (‖x‖ ^ n)⁻¹ * fderiv ℝ φ x x) := by
  have hcf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have h1 := (locInt hn (n - 1) le_rfl).integrable_smul_left_of_hasCompactSupport
    hcf.norm (hc.fderiv (𝕜 := ℝ)).norm
  refine h1.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have : Continuous (fun x : E n => fderiv ℝ φ x x) := hcf.clm_apply continuous_id
    exact ((measurable_norm.pow_const n).inv).mul this.measurable
  · filter_upwards [ae_ne hn] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [norm_mul, norm_inv, norm_pow, norm_norm, smul_eq_mul]
    calc (‖x‖ ^ n)⁻¹ * ‖fderiv ℝ φ x x‖ ≤ (‖x‖ ^ n)⁻¹ * (‖fderiv ℝ φ x‖ * ‖x‖) := by
          gcongr; exact (fderiv ℝ φ x).le_opNorm x
      _ = ‖fderiv ℝ φ x‖ * (‖x‖ ^ (n - 1))⁻¹ := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp

lemma key {n : ℕ} (hn : 1 ≤ n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x : E n, (‖x‖ ^ n)⁻¹ * fderiv ℝ φ x x = -(sphereArea n * φ 0) := by
  rw [polar hn _ (key_int hn φ hφ hc)]
  have hin : ∀ θ : Metric.sphere (0 : E n) 1, ∫ r in Ioi (0 : ℝ),
      r ^ (n - 1) * ((‖r • (θ : E n)‖ ^ n)⁻¹ * fderiv ℝ φ (r • (θ : E n)) (r • (θ : E n))) = -φ 0 := by
    intro θ
    have hθ : ‖(θ : E n)‖ = 1 := by simp
    have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => φ (r • (θ : E n)))
        (fderiv ℝ φ (r • (θ : E n)) (θ : E n)) r := by
      intro r
      have h1 := (hφ.differentiable (by simp) (r • (θ : E n))).hasFDerivAt
      have h2 : HasDerivAt (fun r : ℝ => r • (θ : E n)) (θ : E n) r := by
        simpa using (hasDerivAt_id r).smul_const (θ : E n)
      exact h1.comp_hasDerivAt r h2
    have hcs : HasCompactSupport (fun r : ℝ => φ (r • (θ : E n))) := by
      refine hc.comp_isClosedEmbedding (g := fun r : ℝ => r • (θ : E n)) ?_
      refine Isometry.isClosedEmbedding ?_
      refine Isometry.of_dist_eq fun a b => ?_
      rw [dist_eq_norm, ← sub_smul, norm_smul, hθ, mul_one, dist_eq_norm]
    have hcd : ContDiff ℝ 1 (fun r : ℝ => φ (r • (θ : E n))) :=
      (hφ.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
    have h3 := hcs.integral_Ioi_deriv_eq hcd 0
    simp only [zero_smul] at h3
    rw [← h3]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    beta_reduce
    rw [(hd r).deriv, norm_smul, hθ, mul_one, Real.norm_of_nonneg hr0.le, map_smul, smul_eq_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  simp only [hin]
  rw [integral_const, Measure.toSphere_real_apply_univ]
  simp [sphereArea]

lemma grad_radial {n : ℕ} (u : ℝ → ℝ) (u' : ℝ) (x : E n) (hx : x ≠ 0) (hu : HasDerivAt u u' ‖x‖) :
    HasGradientAt (fun y : E n => u ‖y‖) ((u' / ‖x‖) • x) x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : HasFDerivAt (fun y : E n => ‖y‖ ^ 2) (2 • (innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.sqrt (by positivity)
  have h3 : HasFDerivAt (fun y : E n => ‖y‖) ((1 / (2 * √(‖x‖ ^ 2))) • (2 • (innerSL ℝ x))) x := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [Real.sqrt_sq (norm_nonneg y)]
  rw [hasGradientAt_iff_hasFDerivAt]
  have h4 := hu.comp_hasFDerivAt x h3
  refine h4.congr_fderiv ?_
  ext v
  simp [Real.sqrt_sq (norm_nonneg x), inner_smul_left]
  field_simp

lemma sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  unfold sphereArea
  have h1 : 0 < volume.real (Metric.ball (0 : E n) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos _ _ one_pos, measure_ball_lt_top⟩
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma grad_eq {n : ℕ} (hn : 1 ≤ n) (w u : ℝ → ℝ) (a : ℝ) (hw : ∀ r, 0 < r → 0 < w r)
    (hu : ∀ r, 0 < r → HasDerivAt u (a / (r ^ (n - 1) * w r)) r) (x : E n) (hx : x ≠ 0) :
    w ‖x‖ • gradient (fun y : E n => u ‖y‖) x = (a * (‖x‖ ^ n)⁻¹) • x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [(grad_radial u _ x hx (hu _ hx')).gradient, smul_smul]
  congr 1
  have := hw _ hx'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

lemma weak_iff {n : ℕ} (hn : 1 ≤ n) (w u : ℝ → ℝ) (a : ℝ) (hw : ∀ r, 0 < r → 0 < w r)
    (hu : ∀ r, 0 < r → HasDerivAt u (a / (r ^ (n - 1) * w r)) r) :
    IsWeakFundamentalSolution w (fun x : E n => u ‖x‖) ↔ a * sphereArea n = 1 := by
  have hint : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, w ‖x‖ * inner ℝ (gradient (fun x : E n => u ‖x‖) x) (gradient φ x) =
        -(a * sphereArea n * φ 0) := by
    intro φ hφ hc
    have : ∫ x, w ‖x‖ * inner ℝ (gradient (fun x : E n => u ‖x‖) x) (gradient φ x) =
        ∫ x : E n, a * ((‖x‖ ^ n)⁻¹ * fderiv ℝ φ x x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_ne hn] with x hx
      rw [← real_inner_smul_left, grad_eq hn w u a hw hu x hx, real_inner_smul_left,
        inner_gradient_right]
      simp [mul_assoc]
    rw [this, integral_const_mul, key hn φ hφ hc]
    ring
  constructor
  · rintro ⟨-, -, h⟩
    let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
    have h1 := h b b.contDiff b.hasCompactSupport
    rw [hint _ b.contDiff b.hasCompactSupport] at h1
    have h2 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h2] at h1
    linarith
  · intro ha
    refine ⟨fun x hx => ?_, ?_, fun φ hφ hc => ?_⟩
    · exact (grad_radial u _ x hx (hu _ (norm_pos_iff.2 hx))).differentiableAt
    · have h1 : LocallyIntegrable (fun x : E n => (a * (‖x‖ ^ n)⁻¹) • x) := by
        refine ((locInt hn (n - 1) le_rfl).smul a).mono ?_ ?_
        · exact (((measurable_norm.pow_const n).inv.const_mul a).smul
            measurable_id).aestronglyMeasurable
        · filter_upwards [ae_ne hn] with x hx
          have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
          simp only [Pi.smul_apply, norm_smul, norm_mul, norm_inv, norm_pow, norm_norm]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          apply le_of_eq
          field_simp
      refine h1.congr ?_
      filter_upwards [ae_ne hn] with x hx
      exact (grad_eq hn w u a hw hu x hx).symm
    · rw [hint φ hφ hc, ha, one_mul]

/-- One coordinate of the classical integration by parts for `|x|^(2-n)`. -/
lemma parts {n : ℕ} (hn : 3 ≤ n) (g : E n → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (i : Fin n) :
    ∫ x : E n, (‖x‖ ^ (n - 2))⁻¹ * fderiv ℝ g x (EuclideanSpace.single i 1) =
      ((n : ℝ) - 2) * ∫ x : E n, (‖x‖ ^ n)⁻¹ * (x i * g x) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hcf : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  set e : E n := EuclideanSpace.single i 1 with he
  have hcfe : Continuous (fun x => fderiv ℝ g x e) := hcf.clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ g x e) := hc.fderiv_apply (𝕜 := ℝ) e
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let h : ℕ → E n → ℝ := fun k x => (‖x‖ ^ 2 + ε k) ^ ((2 - (n : ℝ)) / 2)
  let h' : ℕ → E n → ℝ := fun k x => (2 - (n : ℝ)) * (‖x‖ ^ 2 + ε k) ^ (-(n : ℝ) / 2) * x i
  have hpos : ∀ k (x : E n), 0 < ‖x‖ ^ 2 + ε k := fun k x => by have := hε k; positivity
  have hd : ∀ k (x : E n), HasFDerivAt (h k)
      (((2 - (n : ℝ)) / 2 * (‖x‖ ^ 2 + ε k) ^ ((2 - (n : ℝ)) / 2 - 1)) • (2 • (innerSL ℝ x))) x := by
    intro k x
    have h1 : HasFDerivAt (fun y : E n => ‖y‖ ^ 2 + ε k) (2 • (innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
    exact (Real.hasDerivAt_rpow_const (Or.inl (hpos k x).ne')).comp_hasFDerivAt x h1
  have hd' : ∀ k (x : E n), fderiv ℝ (h k) x e = h' k x := by
    intro k x
    rw [(hd k x).fderiv]
    have : (2 - (n : ℝ)) / 2 - 1 = -(n : ℝ) / 2 := by ring
    rw [this]
    simp [he, h', EuclideanSpace.inner_single_right]
    ring
  have hcont : ∀ k, Continuous (h k) := fun k =>
    continuous_iff_continuousAt.2 fun x => (hd k x).continuousAt
  have hcont' : ∀ k, Continuous (h' k) := fun k => by
    have : Continuous fun x : E n => (‖x‖ ^ 2 + ε k) ^ (-(n : ℝ) / 2) :=
      Continuous.rpow_const (by fun_prop) fun x => Or.inl (hpos k x).ne'
    exact (continuous_const.mul this).mul (by fun_prop)
  have hibp : ∀ k, ∫ x, h k x * fderiv ℝ g x e = -∫ x, h' k x * g x := by
    intro k
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (E n)))
      (f := h k) (g := g) (v := e) ?_ ?_ ?_ (fun x _ => (hd k x).differentiableAt)
      (fun x _ => hg.differentiable (by simp) x)
    · simpa only [hd'] using this
    · simp only [hd']
      exact ((hcont' k).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
    · exact ((hcont k).mul hcfe).integrable_of_hasCompactSupport hcs.mul_left
    · exact ((hcont k).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have e1 : ∀ x : E n, x ≠ 0 → (‖x‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) = (‖x‖ ^ (n - 2))⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_natCast,
      ← Real.rpow_neg (norm_nonneg x)]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ∀ x : E n, x ≠ 0 → (‖x‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖x‖ ^ n)⁻¹ := by
    intro x hx
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_natCast,
      ← Real.rpow_neg (norm_nonneg x)]
    congr 1
    push_cast; ring
  have hbase : ∀ x : E n, Tendsto (fun k => ‖x‖ ^ 2 + ε k) atTop (𝓝 (‖x‖ ^ 2)) := fun x => by
    simpa using hεt.const_add (‖x‖ ^ 2)
  have L1 : Tendsto (fun k => ∫ x, h k x * fderiv ℝ g x e) atTop
      (𝓝 (∫ x : E n, (‖x‖ ^ (n - 2))⁻¹ * fderiv ℝ g x e)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖fderiv ℝ g x e‖ • (‖x‖ ^ (n - 2))⁻¹) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact ((hcont k).mul hcfe).aestronglyMeasurable
    · exact (locInt (by omega) (n - 2) (by omega)).integrable_smul_left_of_hasCompactSupport
        hcfe.norm hcs.norm
    · filter_upwards [ae_ne (n := n) (by omega)] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [norm_mul, smul_eq_mul, mul_comm]
      gcongr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos k x).le _), ← e1 x hx]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hε k]) (by linarith)
    · filter_upwards [ae_ne (n := n) (by omega)] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [← e1 x hx]
      exact ((hbase x).rpow_const (Or.inl (by positivity))).mul_const _
  have L2 : Tendsto (fun k => ∫ x, h' k x * g x) atTop
      (𝓝 (∫ x : E n, (2 - (n : ℝ)) * ((‖x‖ ^ n)⁻¹ * (x i * g x)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ((n : ℝ) - 2) * (‖g x‖ • (‖x‖ ^ (n - 1))⁻¹)) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact ((hcont' k).mul hg.continuous).aestronglyMeasurable
    · exact ((locInt (by omega) (n - 1) le_rfl).integrable_smul_left_of_hasCompactSupport
        hg.continuous.norm hc.norm).const_mul _
    · filter_upwards [ae_ne (n := n) (by omega)] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have b1 : (‖x‖ ^ 2 + ε k) ^ (-(n : ℝ) / 2) ≤ (‖x‖ ^ n)⁻¹ := by
        rw [← e2 x hx]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hε k]) (by linarith)
      have b2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have b3 : ‖(2 : ℝ) - n‖ = n - 2 := by
        rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
      have b4 : (‖x‖ ^ n)⁻¹ * ‖x‖ = (‖x‖ ^ (n - 1))⁻¹ := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
      simp only [h', norm_mul, b3, smul_eq_mul]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos k x).le _), ← b4]
      have : (0 : ℝ) ≤ n - 2 := by linarith
      calc _ ≤ ((n : ℝ) - 2) * (‖x‖ ^ n)⁻¹ * ‖x‖ * ‖g x‖ := by gcongr
        _ = _ := by ring
    · filter_upwards [ae_ne (n := n) (by omega)] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have := ((((hbase x).rpow_const (p := -(n : ℝ) / 2) (Or.inl (by positivity))).const_mul
        (2 - (n : ℝ))).mul_const (x i)).mul_const (g x)
      rw [e2 x hx] at this
      convert this using 2
      ring
  have := tendsto_nhds_unique L1 ((L2.neg).congr fun k => (hibp k).symm)
  rw [this, integral_const_mul]
  ring

/-- The Laplacian. -/
noncomputable def lap {n : ℕ} (φ : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

lemma sum_coord {n : ℕ} (T : E n →L[ℝ] ℝ) (x : E n) :
    ∑ i, x i * T (EuclideanSpace.single i 1) = T x := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  simp [map_sum]

lemma contDiff_pd {n : ℕ} (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (v : E n) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y v) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma lap_term_int {n : ℕ} (hn : 3 ≤ n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Fin n) : Integrable (fun x : E n => (‖x‖ ^ (n - 2))⁻¹ *
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := by
  have h1 := contDiff_pd φ hφ (EuclideanSpace.single i 1)
  have hc1 : HasCompactSupport (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have h2 := (locInt (n := n) (by omega) (n - 2) (by omega)).integrable_smul_left_of_hasCompactSupport
    (contDiff_pd _ h1 (EuclideanSpace.single i 1)).continuous (hc1.fderiv_apply (𝕜 := ℝ) _)
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]; ring

lemma lap_int {n : ℕ} (hn : 3 ≤ n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun x : E n => (‖x‖ ^ (n - 2))⁻¹ * lap φ x) := by
  simp only [lap, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => lap_term_int hn φ hφ hc i

lemma lap_eq {n : ℕ} (hn : 3 ≤ n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ x : E n, (‖x‖ ^ (n - 2))⁻¹ * lap φ x = -(((n : ℝ) - 2) * sphereArea n * φ 0) := by
  simp only [lap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => lap_term_int hn φ hφ hc i]
  have hT : ∀ i : Fin n, Integrable (fun x : E n =>
      (‖x‖ ^ n)⁻¹ * (x i * fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
    intro i
    have h1 := (contDiff_pd φ hφ (EuclideanSpace.single i 1)).continuous
    have h2 := (locInt (n := n) (by omega) (n - 1) le_rfl).integrable_smul_left_of_hasCompactSupport
      h1.norm (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).norm
    refine h2.mono' ?_ ?_
    · have h3 : Continuous fun x : E n => x i * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
        (by fun_prop : Continuous fun x : E n => x i).mul h1
      exact ((measurable_norm.pow_const n).inv.mul h3.measurable).aestronglyMeasurable
    · filter_upwards [ae_ne (n := n) (by omega)] with x hx
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have b2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have b4 : (‖x‖ ^ n)⁻¹ * ‖x‖ = (‖x‖ ^ (n - 1))⁻¹ := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
      rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_norm, smul_eq_mul, ← b4]
      calc _ ≤ (‖x‖ ^ n)⁻¹ * (‖x‖ * ‖fderiv ℝ φ x (EuclideanSpace.single i 1)‖) := by gcongr
        _ = _ := by ring
  rw [Finset.sum_congr rfl fun i _ => parts hn _ (contDiff_pd φ hφ (EuclideanSpace.single i 1))
    (hc.fderiv_apply (𝕜 := ℝ) _) i, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hT i]
  simp only [← Finset.mul_sum, sum_coord]
  rw [key (by omega) φ hφ hc]
  ring

lemma div_eq {n : ℕ} (α : ℝ) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : E n) (hx : x ≠ 0) :
    divergence (fun y : E n => ‖y‖ ^ α • gradient φ y) x =
      ‖x‖ ^ α * lap φ x + α * ‖x‖ ^ (α - 2) * fderiv ℝ φ x x := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := (grad_radial (fun r => r ^ α) _ x hx
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx'.ne'))).hasFDerivAt
  have hG : ContDiff ℝ ∞ (gradient φ) := by
    have : gradient φ = fun y => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ y) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp
      (hφ.fderiv_right (m := ∞) (by simp))
  have hGd := (hG.differentiable (by simp) x).hasFDerivAt
  have hc : ∀ (y : E n) i, gradient φ y i = fderiv ℝ φ y (EuclideanSpace.single i 1) := by
    intro y i
    rw [← inner_gradient_left (𝕜 := ℝ), EuclideanSpace.inner_single_right]
    simp
  have hGi : ∀ i, (fderiv ℝ (gradient φ) x (EuclideanSpace.single i 1)) i =
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
    intro i
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hGd
    have h3 : (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ gradient φ := by
      funext y; simp [hc]
    rw [h3, h2.fderiv]
    simp
  unfold divergence
  have h5 : fderiv ℝ (fun y : E n => ‖y‖ ^ α • gradient φ y) x = _ := (h1.smul hGd).fderiv
  rw [h5]
  have : ∀ i, x i * fderiv ℝ φ x (EuclideanSpace.single i 1) * (α * ‖x‖ ^ (α - 2)) +
      ‖x‖ ^ α * fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
      ((‖x‖ ^ α • fderiv ℝ (gradient φ) x + ((InnerProductSpace.toDual ℝ (E n))
        ((α * ‖x‖ ^ (α - 1) / ‖x‖) • x)).smulRight (gradient φ x)) (EuclideanSpace.single i 1)) i := by
    intro i
    have h4 : ‖x‖ ^ (α - 2) = ‖x‖ ^ (α - 1) / ‖x‖ := by
      rw [← Real.rpow_sub_one hx'.ne']; congr 1; ring
    simp [hGi, hc, h4, inner_smul_left, EuclideanSpace.inner_single_right]
    ring
  rw [← Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_coord, ← Finset.mul_sum]
  unfold lap
  ring

lemma dual_iff {n : ℕ} (hn : 3 ≤ n) (α : ℝ) (c : ℝ) :
    IsDualFundamentalSolution (fun r => r ^ α)
      (fun x : E n => c / ‖x‖ ^ ((n : ℝ) + α - 2)) ↔
        -(c * ((n : ℝ) + α - 2)) * sphereArea n = 1 := by
  have hae : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ →
      (fun x : E n => c * ((‖x‖ ^ (n - 2))⁻¹ * lap φ x) +
        c * α * ((‖x‖ ^ n)⁻¹ * fderiv ℝ φ x x)) =ᵐ[volume]
      (fun x : E n => c / ‖x‖ ^ ((n : ℝ) + α - 2) *
        weightedLaplacian (fun r => r ^ α) φ x * ‖x‖ ^ α) := by
    intro φ hφ
    filter_upwards [ae_ne (n := n) (by omega)] with x hx
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    unfold weightedLaplacian
    rw [div_eq α φ hφ x hx]
    have q1 : ‖x‖ ^ ((n : ℝ) + α - 2) = ‖x‖ ^ (n - 2) * ‖x‖ ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx']
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have q2 : ‖x‖ ^ (α - 2) = ‖x‖ ^ α / ‖x‖ ^ 2 := by
      rw [Real.rpow_sub hx']; norm_num
    have q3 : ‖x‖ ^ n = ‖x‖ ^ (n - 2) * ‖x‖ ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have q4 : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hx' _
    rw [q1, q2, q3]
    field_simp
  have hI : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x : E n, c / ‖x‖ ^ ((n : ℝ) + α - 2) *
        weightedLaplacian (fun r => r ^ α) φ x * ‖x‖ ^ α =
      -(c * ((n : ℝ) + α - 2)) * sphereArea n * φ 0 := by
    intro φ hφ hc
    rw [← integral_congr_ae (hae φ hφ), integral_add ((lap_int hn φ hφ hc).const_mul _)
      ((key_int (by omega) φ hφ hc).const_mul _), integral_const_mul, integral_const_mul,
      lap_eq hn φ hφ hc, key (by omega) φ hφ hc]
    ring
  constructor
  · intro h
    let b : ContDiffBump (0 : E n) := ⟨1, 2, one_pos, one_lt_two⟩
    have h1 := (h b b.contDiff b.hasCompactSupport).2
    rw [hI _ b.contDiff b.hasCompactSupport] at h1
    have h2 : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    rw [h2] at h1
    linarith
  · intro ha φ hφ hc
    refine ⟨?_, ?_⟩
    · exact (((lap_int hn φ hφ hc).const_mul _).add
        ((key_int (by omega) φ hφ hc).const_mul _)).congr (hae φ hφ)
    · rw [hI φ hφ hc, ha, one_mul]

end OMA.P_mo_425232_c2

open OMA.S_mo_425232_c2 OMA.P_mo_425232_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_425232_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn w hwc hw
    have hA := sphereArea_pos hn
    refine (weak_iff hn w
      (fun r => 1 / sphereArea n * ∫ s in (1 : ℝ)..r, 1 / (s ^ (n - 1) * w s))
      (1 / sphereArea n) hw ?_).2 (by field_simp)
    intro r hr
    have hcont : ContinuousOn (fun s : ℝ => 1 / (s ^ (n - 1) * w s)) (Ioi 0) := by
      refine continuousOn_const.div ((continuousOn_pow _).mul hwc) fun s hs => ?_
      have h1 : (0 : ℝ) < s := hs
      have := hw s h1
      positivity
    have h1 : HasDerivAt (fun r => ∫ s in (1 : ℝ)..r, 1 / (s ^ (n - 1) * w s))
        (1 / (r ^ (n - 1) * w r)) r := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · refine (hcont.mono ?_).intervalIntegrable
        intro s hs
        exact lt_of_lt_of_le (lt_min one_pos hr) hs.1
      · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr
      · exact hcont.continuousAt (Ioi_mem_nhds hr)
    have h2 := h1.const_mul (1 / sphereArea n)
    refine h2.congr_deriv ?_
    have := hw r hr
    field_simp
  · intro n hn α hα c
    have hn1 : 1 ≤ n := by omega
    have hA := sphereArea_pos hn1
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : 0 < (n : ℝ) + α - 2 := by linarith
    have hiff : -(c * ((n : ℝ) + α - 2)) * sphereArea n = 1 ↔
        c = -1 / (((n : ℝ) + α - 2) * sphereArea n) := by
      rw [eq_div_iff (by positivity)]
      constructor <;> intro h <;> linarith
    refine ⟨?_, (dual_iff hn α c).trans hiff⟩
    refine (weak_iff hn1 (fun r => r ^ α) (fun r => c / r ^ ((n : ℝ) + α - 2))
      (-(c * ((n : ℝ) + α - 2))) (fun r hr => Real.rpow_pos_of_pos hr _) ?_).trans hiff
    intro r hr
    have h1 := (Real.hasDerivAt_rpow_const (x := r) (p := -((n : ℝ) + α - 2))
      (Or.inl hr.ne')).const_mul c
    have h2 : HasDerivAt (fun r : ℝ => c / r ^ ((n : ℝ) + α - 2))
        (c * (-((n : ℝ) + α - 2) * r ^ (-((n : ℝ) + α - 2) - 1))) r := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [Real.rpow_neg (le_of_lt hs), div_eq_mul_inv]
    refine h2.congr_deriv ?_
    have h3 : r ^ (-((n : ℝ) + α - 2) - 1) = (r ^ (n - 1) * r ^ α)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr, ← Real.rpow_neg hr.le]
      congr 1; rw [Nat.cast_sub hn1]; push_cast; ring
    rw [h3]
    ring
