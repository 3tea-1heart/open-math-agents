import OMAStatements.S_mo_501686
import Mathlib
open Bundle Filter Manifold MeasureTheory Set Metric
open scoped ContDiff Manifold Topology NNReal ENNReal
open OMA.S_mo_501686

namespace OMA.P_mo_501686

section bundlebd
variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Type*} [TopologicalSpace B]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

lemma triv_bd (x : B) : ∃ C : ℝ≥0, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : E y,
    ‖(trivializationAt F E x).continuousLinearMapAt ℝ y v‖ₑ ≤ C * ‖v‖ₑ := by
  obtain ⟨C, hC, h⟩ := eventually_norm_trivializationAt_lt F E x
  lift C to ℝ≥0 using hC.le
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  filter_upwards [h] with y hy v
  refine (ContinuousLinearMap.le_opENorm _ v).trans ?_
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hy.le

lemma symm_bd (x : B) : ∃ C : ℝ≥0, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v : F,
    ‖(trivializationAt F E x).symmL ℝ y v‖ₑ ≤ C * ‖v‖ₑ := by
  obtain ⟨C, hC, h⟩ := eventually_norm_symmL_trivializationAt_lt F E x
  lift C to ℝ≥0 using hC.le
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  filter_upwards [h] with y hy v
  refine (ContinuousLinearMap.le_opENorm _ v).trans ?_
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hy.le
end bundlebd

section metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

lemma mfd_symm_eq {x : M} {w : E} (hw : w ∈ (extChartAt I x).target) (v : E) :
    ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) w v‖ₑ =
      ‖(trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ ((extChartAt I x).symm w) v‖ₑ := by
  have hs : (extChartAt I x).symm w ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]; exact (extChartAt I x).map_target hw
  have h1 := TangentBundle.symmL_trivializationAt (𝕜 := ℝ) (I := I) (M := M) hs
  have h2 : ∀ w' : E, w' = w →
      @Eq E (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) w' v)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) w v) := by
    rintro _ rfl; rfl
  have h3 : @Eq E ((trivializationAt E (TangentSpace I : M → Type _) x).symmL ℝ ((extChartAt I x).symm w) v)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
        (extChartAt I x ((extChartAt I x).symm w)) v) :=
    congrArg (fun L : E →L[ℝ] E => L v) h1
  have h4 := h3.trans (h2 _ ((extChartAt I x).right_inv hw))
  exact (congrArg (fun u : TangentSpace I ((extChartAt I x).symm w) => ‖u‖ₑ) h4).symm

lemma two_point_rev (x : M) :
    ∃ C > (0 : ℝ≥0), ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      edist y z ≤ C * edist (extChartAt I x y) (extChartAt I x z) := by
  obtain ⟨C, C_pos, hC0⟩ := symm_bd E (fun x : M => TangentSpace I x) x
  have hC : ∀ᶠ w in 𝓝[range I] (extChartAt I x x), ∀ v : E,
      ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) w v‖ₑ ≤ C * ‖v‖ₑ := by
    have h0 : ContinuousAt (extChartAt I x).symm (extChartAt I x x) := continuousAt_extChartAt_symm _
    have h1 : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)), ∀ v : E,
        ‖(trivializationAt E (fun x : M => TangentSpace I x) x).symmL ℝ y v‖ₑ ≤ C * ‖v‖ₑ := by
      rw [extChartAt_to_inv]; exact hC0
    filter_upwards [nhdsWithin_le_nhds (h0.eventually h1), extChartAt_target_mem_nhdsWithin x] with w h2 h3 v
    rw [mfd_symm_eq h3]; exact h2 v
  refine ⟨C, C_pos, ?_⟩
  obtain ⟨r, r_pos, hr⟩ : ∃ r > 0,
      ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∩
        {y | ∀ v : E, ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y v‖ₑ ≤ C * ‖v‖ₑ} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x) hC)
  have A : (extChartAt I x) ⁻¹' (ball (extChartAt I x x) r ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r_pos)
  refine ⟨_, inter_mem A (chart_source_mem_nhds H x), ?_⟩
  rintro w ⟨hw, h'w⟩ y ⟨hy, h'y⟩
  rw [IsRiemannianManifold.out (I := I) w y]
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I x w) (extChartAt I x y)
  set γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' ((extChartAt I x).target ∩
        {y | ∀ v : E, ‖mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) y v‖ₑ ≤ C * ‖v‖ₑ}) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
     ← segment_eq_image_lineMap, η]
    apply Subset.trans _ hr
    exact ((convex_ball _ _).inter I.convex_range).segment_subset hw hy
  simp only [preimage_inter, subset_inter_iff] at hη
  have η_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc 0 1) := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have : riemannianEDist I w y ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth hη.1
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, h'w]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, h'y]
  apply this.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t =
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hη.1 ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact hη.1.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have : mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t 1 =
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (η t))
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t 1) := congr($this 1)
  rw [this]
  refine (hη.2 ht _).trans (le_of_eq ?_)
  simp only [mfderivWithin_eq_fderivWithin]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

lemma mfderiv_bound [CompactSpace M] [I.Boundaryless] {g : M → E'} (hg : ContMDiff I 𝓘(ℝ, E') 1 g) :
    ∃ C : ℝ≥0, ∀ (y : M) (v : TangentSpace I y), ‖id (α := E') (mfderiv I 𝓘(ℝ, E') g y v)‖ₑ ≤ C * ‖v‖ₑ := by
  have loc : ∀ x : M, ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      ‖id (α := E') (mfderiv I 𝓘(ℝ, E') g y v)‖ₑ ≤ C * ‖v‖ₑ := by
    intro x
    obtain ⟨C, C_pos, hC⟩ := triv_bd E (fun x : M => TangentSpace I x) x
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I x).symm (extChartAt I x x) :=
        (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds x)
      exact hg.contMDiffAt.comp _ h1
    rw [contMDiffAt_iff_contDiffAt] at hs
    have h2 : ContinuousAt (fderiv ℝ (g ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
      (hs.fderiv_right (m := 0) (by simp)).continuousAt
    set K : ℝ≥0 := ‖fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x x)‖₊ + 1 with hK
    have h3 : ∀ᶠ w in 𝓝 (extChartAt I x x), ‖fderiv ℝ (g ∘ (extChartAt I x).symm) w‖₊ < K :=
      h2.nnnorm.eventually (gt_mem_nhds (by simp [hK]))
    have h4 : ∀ᶠ w in 𝓝 (extChartAt I x x), ContDiffAt ℝ 1 (g ∘ (extChartAt I x).symm) w :=
      hs.eventually (by simp)
    have h5 := (continuousAt_extChartAt (I := I) x).eventually (h3.and h4)
    refine ⟨K * C, ?_⟩
    filter_upwards [hC, h5, extChartAt_source_mem_nhds (I := I) x,
      (isOpen_extChartAt_source (I := I) x).eventually_mem (mem_extChartAt_source x)] with y h1 h2 h6 h7
    have e : g =ᶠ[𝓝 y] (g ∘ (extChartAt I x).symm) ∘ (extChartAt I x) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) x).mem_nhds h6] with w hw
      show g w = g ((extChartAt I x).symm (extChartAt I x w))
      rw [(extChartAt I x).left_inv hw]
    have e2 : mfderiv I 𝓘(ℝ, E') g y =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (g ∘ (extChartAt I x).symm) (extChartAt I x y)) ∘L
          (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
      rw [e.mfderiv_eq]
      apply mfderiv_comp
      · exact (h2.2.differentiableAt (by simp)).mdifferentiableAt
      · exact mdifferentiableAt_extChartAt (by simpa using h6)
    have e3 : ∀ v : TangentSpace I y, @Eq E' (mfderiv I 𝓘(ℝ, E') g y v) <| fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x y)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) := by
      intro v
      rw [e2, mfderiv_eq_fderiv]; rfl
    intro v
    have e4 : @Eq E ((trivializationAt E (fun x : M => TangentSpace I x) x).continuousLinearMapAt ℝ y v)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y v) :=
      congrArg (fun L : TangentSpace I y →L[ℝ] E => L v)
        (TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I) (M := M)
          (by simpa using h6))
    have e5 : id (α := E') (mfderiv I 𝓘(ℝ, E') g y v) =
        fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x y)
          ((trivializationAt E (fun x : M => TangentSpace I x) x).continuousLinearMapAt ℝ y v) :=
      (e3 v).trans (congrArg (fun u : E => fderiv ℝ (g ∘ (extChartAt I x).symm) (extChartAt I x y) u) e4.symm)
    rw [e5]
    refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    gcongr
    · exact_mod_cast h2.1.le
    · exact h1 v
  choose C hC using loc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | ∀ v : TangentSpace I y,
    ‖id (α := E') (mfderiv I 𝓘(ℝ, E') g y v)‖ₑ ≤ C x * ‖v‖ₑ}) hC
  refine ⟨t.sup C, fun y v => ?_⟩
  have : y ∈ (⊤ : Set M) := trivial
  rw [← ht] at this
  simp only [mem_iUnion] at this
  obtain ⟨x, hx, hy⟩ := this
  refine (hy v).trans ?_
  gcongr
  exact Finset.le_sup (f := C) hx

lemma lip_of_contMDiff [CompactSpace M] [I.Boundaryless] {g : M → E'} (hg : ContMDiff I 𝓘(ℝ, E') 1 g) :
    ∃ C : ℝ≥0, LipschitzWith C g := by
  obtain ⟨C, hC⟩ := mfderiv_bound hg
  refine ⟨C + 1, fun y z => ?_⟩
  rw [IsRiemannianManifold.out (I := I) y z]
  have hpos : ((C + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  rw [mul_comm, ← ENNReal.div_le_iff hpos (by simp)]
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_lt_of_riemannianEDist_lt hr
  refine lt_of_le_of_lt ?_ hl
  rw [ENNReal.div_le_iff hpos (by simp), mul_comm]
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 (g ∘ γ) (Icc 0 1) := hg.comp_contMDiffOn hγ
  rw [edist_comm, edist_eq_enorm_sub]
  calc ‖g z - g y‖ₑ = ‖(g ∘ γ) 1 - (g ∘ γ) 0‖ₑ := by simp [h0, h1]
    _ ≤ ∫⁻ t' in Icc 0 1, ‖derivWithin (g ∘ γ) (Icc 0 1) t'‖ₑ := by
      apply enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc _ zero_le_one
      rwa [← contMDiffOn_iff_contDiffOn]
    _ = ∫⁻ t' in Icc 0 1, ‖id (α := E') (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (g ∘ γ) (Icc 0 1) t' 1)‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t' in Icc 0 1, (C + 1 : ℝ≥0) * ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t' 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc (fun t' ht' ↦ ?_)
      have : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (g ∘ γ) (Icc 0 1) t' =
          (mfderiv I 𝓘(ℝ, E') g (γ t')) ∘L (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t') := by
        apply mfderiv_comp_mfderivWithin
        · exact (hg.mdifferentiable one_ne_zero) _
        · exact hγ.mdifferentiableOn one_ne_zero _ ht'
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one _ ht'
      have : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E') (g ∘ γ) (Icc 0 1) t' 1 =
          (mfderiv I 𝓘(ℝ, E') g (γ t')) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) t' 1) := congr($this 1)
      rw [this]
      refine (hC _ _).trans ?_
      gcongr
      exact le_self_add
    _ = (C + 1 : ℝ≥0) * pathELength I γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, pathELength_eq_lintegral_mfderivWithin_Icc]

lemma mfderiv_bound' [CompactSpace M] [I.Boundaryless] {g : M → E'} (hg : ContMDiff I 𝓘(ℝ, E') 1 g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : M) (v : TangentSpace I y),
      ‖(id (α := E') (mfderiv I 𝓘(ℝ, E') g y v))‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := mfderiv_bound hg
  refine ⟨C + 1, by positivity, fun y v => ?_⟩
  have h1 := hC y v
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans ?_
  gcongr
  linarith
end metric

/-- the kernel -/
noncomputable def ker {M : Type*} [MetricSpace M] (n : ℕ) (z p : M) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z p) ^ (1 - (n:ℤ)))

lemma zpow_anti {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (1 - (n:ℤ)) ≤ a ^ (1 - (n:ℤ)) := by
  have h : (1 - (n:ℤ)) = -((n - 1 : ℕ) : ℤ) := by omega
  rw [h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  gcongr

lemma ker_meas {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (n : ℕ) : Measurable (fun x : M × M => ker n x.1 x.2) := by
  unfold ker
  have : Measurable (fun x : M × M => dist x.1 x.2) := measurable_dist
  exact (this.pow_const _).ennreal_ofReal

/-- kernel integral from the ball volume bound -/
lemma ker_int {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (μ : Measure M) {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ p : M, ∀ R : ℝ, 0 < R → μ (ball p R) ≤ ENNReal.ofReal (A * R ^ n)) :
    ∀ p : M, ∀ t : ℝ, 0 < t → ∫⁻ z in ball p t, ker n z p ∂μ ≤ ENNReal.ofReal (2 ^ n * A * t) := by
  intro p t ht
  have hp0 : μ {p} = 0 := by
    have h1 : ∀ k : ℕ, μ {p} ≤ ENNReal.ofReal (A * (1 / ((k:ℝ) + 1)) ^ n) := fun k =>
      (measure_mono (by intro x hx; rw [mem_singleton_iff.1 hx]; exact mem_ball_self (by positivity))).trans
        (hμ p _ (by positivity))
    have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (A * (1 / ((k:ℝ) + 1)) ^ n)) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow n).const_mul A
      rw [zero_pow (by omega), mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    exact le_antisymm (ge_of_tendsto' h2 h1) bot_le
  set S : ℕ → Set M := fun k => ball p (t / 2 ^ k) \ ball p (t / 2 ^ (k+1)) with hS
  have hcov : ball p t ⊆ {p} ∪ ⋃ k, S k := by
    intro z hz
    by_cases hzp : z = p
    · left; exact hzp
    right
    have hd : 0 < dist z p := dist_pos.2 hzp
    have hex : ∃ k : ℕ, t / 2 ^ (k+1) ≤ dist z p := by
      obtain ⟨k, hk⟩ := exists_nat_gt (t / dist z p)
      refine ⟨k, ?_⟩
      have h2 : (k:ℝ) < 2 ^ (k+1) := by
        have : k < 2 ^ (k+1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hd] at hk
      nlinarith
    classical
    have hk1 := Nat.find_spec hex
    refine mem_iUnion.2 ⟨Nat.find hex, ?_, ?_⟩
    · rw [mem_ball]
      rcases h : Nat.find hex with _ | m
      · simpa using hz
      · have := Nat.find_min hex (m := m) (by omega)
        exact not_le.1 this
    · rw [mem_ball, not_lt]; exact hk1
  have hk : ∀ k, ∫⁻ z in S k, ker n z p ∂μ ≤ ENNReal.ofReal (2 ^ n * A * t * (1/2) ^ (k+1)) := by
    intro k
    have hpos : 0 < t / 2 ^ (k+1) := by positivity
    calc ∫⁻ z in S k, ker n z p ∂μ ≤ ∫⁻ z in S k, ENNReal.ofReal ((t / 2 ^ (k+1)) ^ (1 - (n:ℤ))) ∂μ := by
          apply setLIntegral_mono measurable_const
          intro z hz
          apply ENNReal.ofReal_le_ofReal
          exact zpow_anti hn hpos (not_lt.1 hz.2)
      _ = ENNReal.ofReal ((t / 2 ^ (k+1)) ^ (1 - (n:ℤ))) * μ (S k) := by simp
      _ ≤ ENNReal.ofReal ((t / 2 ^ (k+1)) ^ (1 - (n:ℤ))) * ENNReal.ofReal (A * (t / 2 ^ k) ^ n) := by
          gcongr
          exact (measure_mono sdiff_subset).trans (hμ p _ (by positivity))
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : t / 2 ^ k = 2 * (t / 2 ^ (k+1)) := by rw [pow_succ]; field_simp
          rw [this]
          set x := t / 2 ^ (k+1) with hx
          have hx2 : t * (1/2) ^ (k+1) = x := by rw [hx, one_div, inv_pow]; rfl
          rw [zpow_sub₀ hpos.ne', zpow_natCast, zpow_one, mul_pow]
          have : 2 ^ n * A * t * (1/2) ^ (k+1) = 2 ^ n * A * x := by rw [mul_assoc, hx2]
          rw [this]
          field_simp
  calc ∫⁻ z in ball p t, ker n z p ∂μ ≤ ∫⁻ z in {p} ∪ ⋃ k, S k, ker n z p ∂μ := lintegral_mono_set hcov
    _ ≤ ∫⁻ z in {p}, ker n z p ∂μ + ∫⁻ z in ⋃ k, S k, ker n z p ∂μ := lintegral_union_le _ _ _
    _ = ∫⁻ z in ⋃ k, S k, ker n z p ∂μ := by
        rw [setLIntegral_measure_zero _ _ hp0, zero_add]
    _ ≤ ∑' k, ∫⁻ z in S k, ker n z p ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal (2 ^ n * A * t * (1/2) ^ (k+1)) := ENNReal.tsum_le_tsum hk
    _ = ENNReal.ofReal (2 ^ n * A * t) := by
        have hs : HasSum (fun k : ℕ => 2 ^ n * A * t * (1/2:ℝ) ^ (k+1)) (2 ^ n * A * t * 1) := by
          apply HasSum.mul_left
          have := (hasSum_geometric_two).mul_left (1/2:ℝ)
          simpa [pow_succ, mul_comm] using this
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable, hs.tsum_eq, mul_one]

/-- absorption -/
lemma absorb {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (μ : Measure M) [IsFiniteMeasure μ] [NullSingletonClass μ] {n : ℕ} (hn : 1 ≤ n)
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hk : ∀ p : M, ∀ t : ℝ, 0 < t → ∫⁻ z in ball p t, ker n z p ∂μ ≤ ENNReal.ofReal (B * t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 ≤ K → ∃ C' : ℝ, 0 < C' ∧ ∀ (q : M) (F : M → ℝ),
      (∀ p, 0 ≤ F p) → Measurable F → ∫⁻ p, ENNReal.ofReal (F p) ∂μ ≠ ⊤ →
      (∀ p, p ≠ q → ENNReal.ofReal (F p) ≤ ENNReal.ofReal C * ker n p q +
        ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (F z) * ker n z p ∂μ) →
      (∀ p, δ ≤ dist p q → F p ≤ K) →
      (∀ η : ℝ, 0 < η → ∃ K', ∀ p, η ≤ dist p q → F p ≤ K') →
      ∀ p, p ≠ q → dist p q < δ → F p ≤ C' * (dist p q) ^ (1 - (n:ℤ)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  have hexp : (1 - ((e+1 : ℕ):ℤ)) = -(e:ℤ) := by push_cast; ring
  have hkdef : ∀ z p : M, ker (e+1) z p = ENNReal.ofReal (((dist z p) ^ e)⁻¹) := by
    intro z p; unfold ker; rw [hexp, zpow_neg, zpow_natCast]
  have hsymm : ∀ z p : M, ker (e+1) z p = ker (e+1) p z := by
    intro z p; rw [hkdef, hkdef, dist_comm]
  set δ : ℝ := 1 / (4 * C * B * 2 ^ e) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : C * B * 2 ^ e * δ = 1 / 4 := by rw [hδ]; field_simp
  have h2e : (1:ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hδ2 : C * (2 * B * δ) ≤ 1 / 2 := by
    have : 0 < C * B * δ := by positivity
    nlinarith
  refine ⟨δ, hδ0, fun K hK => ?_⟩
  set m : ℝ := μ.real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set L : ℝ := 2 * (C * B * δ + K * m) with hL
  have hL0 : 0 ≤ L := by positivity
  set C0 : ℝ := C + C * 2 ^ e * L + K * δ ^ e with hC0
  have hC0p : 0 < C0 := by positivity
  refine ⟨2 * C0, by positivity, ?_⟩
  intro q F hF0 hFm hFi hrec hKb hbd
  set f : M → ℝ≥0∞ := fun z => ENNReal.ofReal (F z) with hf
  have hfm : Measurable f := hFm.ennreal_ofReal
  have hkm : Measurable (fun x : M × M => ker (e+1) x.1 x.2) := ker_meas (e+1)
  have hkm1 : ∀ p : M, Measurable (fun z => ker (e+1) z p) := fun p =>
    hkm.comp (measurable_id.prodMk measurable_const)
  have hkm2 : ∀ p : M, Measurable (fun z => ker (e+1) p z) := fun p =>
    hkm.comp (measurable_const.prodMk measurable_id)
  have hae : ∀ᵐ p ∂μ, p ≠ q := by
    rw [ae_iff]; simp
  -- step 1
  have s1 : ∀ z : M, ∫⁻ p in ball q δ, ker (e+1) z p ∂μ ≤ ENNReal.ofReal (2 * B * δ) := by
    intro z
    have hsub : ball q δ ⊆ ball z δ ∪ (ball q δ \ ball z δ) := by
      intro x hx; by_cases h : x ∈ ball z δ
      · left; exact h
      · right; exact ⟨hx, h⟩
    calc ∫⁻ p in ball q δ, ker (e+1) z p ∂μ
        ≤ ∫⁻ p in ball z δ ∪ (ball q δ \ ball z δ), ker (e+1) z p ∂μ := lintegral_mono_set hsub
      _ ≤ ∫⁻ p in ball z δ, ker (e+1) z p ∂μ + ∫⁻ p in ball q δ \ ball z δ, ker (e+1) z p ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (B * δ) + ENNReal.ofReal (B * δ) := by
          gcongr
          · simp_rw [hsymm z]; exact hk z δ hδ0
          · refine le_trans ?_ (hk q δ hδ0)
            refine le_trans (setLIntegral_mono_ae (g := fun p => ker (e+1) p q) (hkm1 q).aemeasurable ?_)
              (lintegral_mono_set sdiff_subset)
            filter_upwards [hae] with p hp hmem
            have h1 : dist p q < δ := hmem.1
            have h2 : δ ≤ dist z p := by rw [dist_comm]; exact not_lt.1 hmem.2
            have h3 : 0 < dist p q := dist_pos.2 hp
            rw [hkdef, hkdef]
            apply ENNReal.ofReal_le_ofReal
            gcongr
            linarith
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  -- step 2
  set J : ℝ≥0∞ := ∫⁻ p, f p ∂μ with hJ
  have s2 : ∫⁻ p in ball q δ, f p ∂μ ≤ ENNReal.ofReal (C * B * δ) + ENNReal.ofReal (1/2) * J := by
    calc ∫⁻ p in ball q δ, f p ∂μ
        ≤ ∫⁻ p in ball q δ, (ENNReal.ofReal C * ker (e+1) p q +
            ENNReal.ofReal C * ∫⁻ z, f z * ker (e+1) z p ∂μ) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae hae] with p hp using hrec p hp
      _ = ENNReal.ofReal C * ∫⁻ p in ball q δ, ker (e+1) p q ∂μ +
            ENNReal.ofReal C * ∫⁻ p in ball q δ, ∫⁻ z, f z * ker (e+1) z p ∂μ ∂μ := by
          rw [lintegral_add_left ((hkm1 q).const_mul _), lintegral_const_mul _ (hkm1 q),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (B * δ) +
            ENNReal.ofReal C * (ENNReal.ofReal (2 * B * δ) * J) := by
          gcongr
          · exact hk q δ hδ0
          · rw [lintegral_lintegral_swap]
            · calc ∫⁻ z, ∫⁻ p in ball q δ, f z * ker (e+1) z p ∂μ ∂μ
                  = ∫⁻ z, f z * ∫⁻ p in ball q δ, ker (e+1) z p ∂μ ∂μ := by
                    refine lintegral_congr fun z => ?_
                    rw [lintegral_const_mul _ (hkm2 z)]
                _ ≤ ∫⁻ z, ENNReal.ofReal (2 * B * δ) * f z ∂μ := by
                    refine lintegral_mono fun z => ?_
                    calc f z * ∫⁻ p in ball q δ, ker (e+1) z p ∂μ ≤ f z * ENNReal.ofReal (2 * B * δ) := by
                          gcongr; exact s1 z
                      _ = _ := mul_comm _ _
                _ = _ := by rw [lintegral_const_mul _ hfm]
            · apply Measurable.aemeasurable
              exact (hfm.comp measurable_snd).mul (hkm.comp measurable_swap)
      _ ≤ _ := by
          have e1 : ENNReal.ofReal C * ENNReal.ofReal (B * δ) = ENNReal.ofReal (C * B * δ) := by
            rw [← ENNReal.ofReal_mul hC.le, mul_assoc]
          have e2 : ENNReal.ofReal C * (ENNReal.ofReal (2 * B * δ) * J) =
              ENNReal.ofReal (C * (2 * B * δ)) * J := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
          rw [e1, e2]
          gcongr
  have s3 : J ≤ ENNReal.ofReal L := by
    have h1 : ∫⁻ p in (ball q δ)ᶜ, f p ∂μ ≤ ENNReal.ofReal (K * m) := by
      calc ∫⁻ p in (ball q δ)ᶜ, f p ∂μ ≤ ∫⁻ p in (ball q δ)ᶜ, ENNReal.ofReal K ∂μ := by
            apply setLIntegral_mono measurable_const
            intro p hp
            exact ENNReal.ofReal_le_ofReal (hKb p (not_lt.1 hp))
        _ = ENNReal.ofReal K * μ (ball q δ)ᶜ := by simp
        _ ≤ ENNReal.ofReal K * μ univ := by gcongr; exact subset_univ _
        _ = _ := by rw [ENNReal.ofReal_mul hK, hm, ofReal_measureReal]
    have h2 : J ≤ ENNReal.ofReal (C * B * δ) + ENNReal.ofReal (1/2) * J + ENNReal.ofReal (K * m) := by
      calc J = ∫⁻ p in ball q δ, f p ∂μ + ∫⁻ p in (ball q δ)ᶜ, f p ∂μ :=
            (lintegral_add_compl f measurableSet_ball).symm
        _ ≤ _ := add_le_add s2 h1
    have hJr : J = ENNReal.ofReal J.toReal := (ENNReal.ofReal_toReal hFi).symm
    have hJ0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
    rw [hJr] at h2 ⊢
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    apply ENNReal.ofReal_le_ofReal
    rw [hL]; linarith
  -- step 4
  have s4 : ∀ η : ℝ, 0 < η → ∀ T : ℝ, 0 ≤ T →
      (∀ z, η < dist z q → dist z q < δ → (dist z q - η) ^ e * F z ≤ T) →
      ∀ p, η < dist p q → dist p q < δ → (dist p q - η) ^ e * F p ≤ C0 + T / 2 := by
    intro η hη T hT hTb p hp1 hp2
    set t := dist p q - η with ht
    have ht0 : 0 < t := by linarith
    have htδ : t < δ := by linarith
    have hpq : p ≠ q := by rintro rfl; simp at hp1; linarith
    set R : ℝ := ((t/2) ^ e)⁻¹ with hR
    have hR0 : 0 < R := by positivity
    have a1 : ∫⁻ z in (ball p (t/2))ᶜ, f z * ker (e+1) z p ∂μ ≤ ENNReal.ofReal (R * L) := by
      calc ∫⁻ z in (ball p (t/2))ᶜ, f z * ker (e+1) z p ∂μ
          ≤ ∫⁻ z in (ball p (t/2))ᶜ, ENNReal.ofReal R * f z ∂μ := by
            apply setLIntegral_mono (hfm.const_mul _)
            intro z hz
            rw [mul_comm]
            gcongr
            rw [hkdef]
            apply ENNReal.ofReal_le_ofReal
            have : t/2 ≤ dist z p := not_lt.1 hz
            rw [hR]; gcongr
        _ ≤ ∫⁻ z, ENNReal.ofReal R * f z ∂μ := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal R * J := by rw [lintegral_const_mul _ hfm]
        _ ≤ _ := by rw [ENNReal.ofReal_mul hR0.le]; gcongr
    have a2 : ∫⁻ z in ball p (t/2), f z * ker (e+1) z p ∂μ ≤
        ENNReal.ofReal ((K * δ ^ e + T) * R * (B * (t/2))) := by
      calc ∫⁻ z in ball p (t/2), f z * ker (e+1) z p ∂μ
          ≤ ∫⁻ z in ball p (t/2), ENNReal.ofReal ((K * δ ^ e + T) * R) * ker (e+1) z p ∂μ := by
            apply setLIntegral_mono ((hkm1 p).const_mul _)
            intro z hz
            gcongr
            apply ENNReal.ofReal_le_ofReal
            have h1 : dist z p < t/2 := hz
            have h2 : dist p q ≤ dist z p + dist z q := dist_triangle_left _ _ _
            have h3 : t / 2 ≤ dist z q - η := by linarith
            have h5 : 0 < (t/2)^e := by positivity
            rw [hR, ← div_eq_mul_inv, le_div_iff₀ h5]
            rcases le_or_gt δ (dist z q) with h4 | h4
            · have := hKb z h4
              calc F z * (t/2)^e ≤ K * δ ^ e := by gcongr; linarith
                _ ≤ _ := by linarith
            · have := hTb z (by linarith) h4
              have h6 : (t/2)^e ≤ (dist z q - η)^e := by gcongr
              have h7 : 0 ≤ K * δ ^ e := by positivity
              nlinarith [hF0 z]
        _ = ENNReal.ofReal ((K * δ ^ e + T) * R) * ∫⁻ z in ball p (t/2), ker (e+1) z p ∂μ := by
            rw [lintegral_const_mul _ (hkm1 p)]
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (p := (K * δ ^ e + T) * R) (by positivity)]
            gcongr
            exact hk p _ (by positivity)
    have a3 := hrec p hpq
    have hsum : ∫⁻ z, f z * ker (e+1) z p ∂μ ≤
        ENNReal.ofReal ((K * δ ^ e + T) * R * (B * (t/2)) + R * L) := by
      rw [← lintegral_add_compl _ (measurableSet_ball (x := p) (ε := t/2)),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add a2 a1
    have a4 : ENNReal.ofReal (F p) ≤ ENNReal.ofReal (C * ((dist p q)^e)⁻¹ +
        C * ((K * δ ^ e + T) * R * (B * (t/2)) + R * L)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_mul hC.le, ← hkdef]
      exact a3.trans (by gcongr)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at a4
    have a5 : t ^ e * R = 2 ^ e := by
      rw [hR, div_pow]; field_simp
    have a6 : t ^ e * ((dist p q)^e)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (dist_pos.2 hpq) e)]
      gcongr; linarith
    have a7 : 0 ≤ K * δ ^ e + T := by positivity
    calc t ^ e * F p ≤ t ^ e * (C * ((dist p q)^e)⁻¹ +
        C * ((K * δ ^ e + T) * R * (B * (t/2)) + R * L)) := by gcongr
      _ = C * (t ^ e * ((dist p q)^e)⁻¹) + C * (t^e * R) * L +
          (K * δ ^ e + T) * (C * B * (t^e * R) * (t/2)) := by ring
      _ ≤ C * 1 + C * 2 ^ e * L + (K * δ ^ e + T) * (1/2) := by
          rw [a5]
          gcongr
          have : C * B * 2 ^ e * t ≤ C * B * 2 ^ e * δ := by gcongr
          linarith
      _ ≤ _ := by
          rw [hC0]
          have : 0 ≤ K * δ ^ e := by positivity
          linarith
  intro p hpq hpδ
  have hd : 0 < dist p q := dist_pos.2 hpq
  have s5 : ∀ η : ℝ, 0 < η → η < dist p q → (dist p q - η) ^ e * F p ≤ 2 * C0 := by
    intro η hη hηp
    set V : Set ℝ := {x | ∃ z, η < dist z q ∧ dist z q < δ ∧ x = (dist z q - η) ^ e * F z} with hV
    have hne : V.Nonempty := ⟨_, p, hηp, hpδ, rfl⟩
    obtain ⟨K', hK'⟩ := hbd η hη
    have hbdd : BddAbove V := by
      refine ⟨δ ^ e * K', ?_⟩
      rintro x ⟨z, h1, h2, rfl⟩
      have h3 := hK' z h1.le
      have : 0 ≤ dist z q - η := by linarith
      have := hF0 z
      gcongr
      linarith
    have hle : ∀ z, η < dist z q → dist z q < δ → (dist z q - η) ^ e * F z ≤ sSup V :=
      fun z h1 h2 => le_csSup hbdd ⟨z, h1, h2, rfl⟩
    have h0 : 0 ≤ sSup V := by
      refine le_trans ?_ (hle p hηp hpδ)
      have := hF0 p
      have : 0 ≤ dist p q - η := by linarith
      positivity
    have h1 : sSup V ≤ C0 + sSup V / 2 := by
      apply csSup_le hne
      rintro x ⟨z, h1, h2, rfl⟩
      exact s4 η hη _ h0 hle z h1 h2
    exact (hle p hηp hpδ).trans (by linarith)
  have s6 : (dist p q) ^ e * F p ≤ 2 * C0 := by
    have hlim : Tendsto (fun η : ℝ => (dist p q - η) ^ e * F p) (𝓝[>] 0) (𝓝 ((dist p q - 0) ^ e * F p)) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Continuous.tendsto; fun_prop
    rw [sub_zero] at hlim
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hd] with η hη using s5 η hη.1 hη.2
  rw [hexp, zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hd e)]
  linarith

lemma haus_ball {n : ℕ} (hn : 1 ≤ n) : ∃ c : ℝ, 0 < c ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r →
    (μH[(n:ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (ball x r) = ENNReal.ofReal (c * r ^ n) := by
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have inst : (μH[(n:ℝ)] : Measure (EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure := by
    have := isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin n))
    rwa [hfr] at this
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (μH[(n:ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 : 0 < (μH[(n:ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1) := measure_ball_pos _ _ one_pos
  refine ⟨((μH[(n:ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) (ball 0 1)).toReal,
    ENNReal.toReal_pos h2.ne' h1, fun x r hr => ?_⟩
  rw [Measure.addHaar_ball _ _ hr, hfr, mul_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h1]

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

lemma vol_loc {n : ℕ} (hn : 1 ≤ n) (y : M → EuclideanSpace ℝ (Fin n)) {K K' : ℝ≥0} (hK' : 0 < K')
    (hy : LipschitzWith K y) (p₀ : M) (U : Set M) (hU : U ∈ 𝓝 p₀)
    (hr : ∀ a ∈ U, ∀ b ∈ U, edist a b ≤ K' * edist (y a) (y b))
    (him : y '' U ∈ 𝓝 (y p₀)) :
    ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ R₀ > (0:ℝ), ∀ p ∈ ball p₀ R₀, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ENNReal.ofReal (c * R ^ n) ≤ (μH[(n:ℝ)] : Measure M) (ball p R) ∧
      (μH[(n:ℝ)] : Measure M) (ball p R) ≤ ENNReal.ofReal (A * R ^ n) := by
  obtain ⟨c, hc, hball⟩ := haus_ball hn
  obtain ⟨r1, hr1, hr1U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r2, hr2, hr2U⟩ := Metric.mem_nhds_iff.1 him
  set L : ℝ := (K:ℝ) + 1 with hL
  have hLpos : 0 < L := by positivity
  have hyd : ∀ a b, dist (y a) (y b) ≤ L * dist a b := fun a b =>
    (hy.dist_le_mul a b).trans (by gcongr; simp [hL])
  have hK'' : (0:ℝ) < K' := by exact_mod_cast hK'
  have hrd : ∀ a ∈ U, ∀ b ∈ U, dist a b ≤ K' * dist (y a) (y b) := by
    intro a ha b hb
    have := hr a ha b hb
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    exact this
  refine ⟨K' ^ n * (c * L ^ n), by positivity, ((K:ℝ) + 1) ^ (-(n:ℤ)) * (c * (1 / K') ^ n), by positivity,
    min (r1/2) (min (r2 / (2*L)) (r2 * K' / 2)), by positivity, ?_⟩
  intro p hp R hR hRR
  have hp1 : dist p p₀ < r1/2 := lt_of_lt_of_le hp (min_le_left _ _)
  have hp2 : dist p p₀ < r2 / (2*L) := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
  have hR1 : R ≤ r1/2 := hRR.trans (min_le_left _ _)
  have hR2 : R ≤ r2 * K' / 2 := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : ball p R ⊆ U := by
    intro z hz
    apply hr1U
    have := dist_triangle z p p₀
    rw [mem_ball] at hz ⊢; linarith
  have hpU : p ∈ U := hsub (mem_ball_self hR)
  have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
  constructor
  · have hs2 : ball (y p) (R / K') ⊆ y '' ball p R := by
      intro w hw
      have hw' : dist w (y p) < R / K' := hw
      have h3 : dist (y p) (y p₀) < r2 / 2 := by
        calc _ ≤ L * dist p p₀ := hyd _ _
          _ < L * (r2 / (2*L)) := by gcongr
          _ = _ := by field_simp
      have h4 : R / K' ≤ r2 / 2 := by rw [div_le_iff₀ hK'']; linarith
      have : w ∈ y '' U := by
        apply hr2U
        have := dist_triangle w (y p) (y p₀)
        rw [mem_ball]; linarith
      obtain ⟨z, hz, rfl⟩ := this
      refine ⟨z, ?_, rfl⟩
      rw [mem_ball]
      calc dist z p ≤ K' * dist (y z) (y p) := hrd z hz p hpU
        _ < K' * (R / K') := by gcongr
        _ = R := by field_simp
    have h5 : ENNReal.ofReal (c * (R / K') ^ n) ≤ ENNReal.ofReal (L ^ n) * (μH[(n:ℝ)] : Measure M) (ball p R) := by
      rw [← hball (y p) _ (by positivity)]
      refine (measure_mono hs2).trans ?_
      have := (hy.weaken (K' := K + 1) (by simp)).hausdorffMeasure_image_le hn0 (ball p R)
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity), hL]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal]; simp
    have h6 : ENNReal.ofReal (L ^ (-(n:ℤ)) * (c * (R / K') ^ n)) ≤ ENNReal.ofReal (L ^ (-(n:ℤ))) *
        (ENNReal.ofReal (L ^ n) * (μH[(n:ℝ)] : Measure M) (ball p R)) := by
      rw [ENNReal.ofReal_mul (by positivity)]; gcongr
    rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul] at h6
    refine le_trans (le_of_eq ?_) h6
    congr 1
    rw [zpow_neg, zpow_natCast, div_pow, div_pow]; ring
  · rcases isEmpty_or_nonempty M with hM | hM
    · exact hM.elim p
    set g := Function.invFunOn y U with hg
    have hinj : InjOn y U := by
      intro a ha b hb hab
      have := hrd a ha b hb
      rw [hab, dist_self, mul_zero] at this
      exact dist_le_zero.1 this
    have hgy : ∀ z ∈ U, g (y z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
    have hgl : LipschitzOnWith K' g (y '' ball p R) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hgy a (hsub ha), hgy b (hsub hb)]
      exact hr a (hsub ha) b (hsub hb)
    have himg : g '' (y '' ball p R) = ball p R := by
      rw [image_image]
      conv_rhs => rw [← image_id (ball p R)]
      exact image_congr fun z hz => hgy z (hsub hz)
    have hs3 : y '' ball p R ⊆ ball (y p) (L * R) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball] at hz ⊢
      exact (hyd z p).trans_lt (by gcongr)
    calc (μH[(n:ℝ)] : Measure M) (ball p R) = μH[(n:ℝ)] (g '' (y '' ball p R)) := by rw [himg]
      _ ≤ (K':ℝ≥0∞) ^ (n:ℝ) * μH[(n:ℝ)] (y '' ball p R) := hgl.hausdorffMeasure_image_le hn0
      _ ≤ (K':ℝ≥0∞) ^ (n:ℝ) * μH[(n:ℝ)] (ball (y p) (L * R)) := by gcongr
      _ = ENNReal.ofReal (K' ^ n) * ENNReal.ofReal (c * (L * R) ^ n) := by
          rw [hball _ _ (by positivity), ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_coe_nnreal]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- globalisation of the volume bounds -/
lemma vol_glob [CompactSpace M] {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ p₀ : M, ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ R₀ > (0:ℝ), ∀ p ∈ ball p₀ R₀, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ENNReal.ofReal (c * R ^ n) ≤ (μH[(n:ℝ)] : Measure M) (ball p R) ∧
      (μH[(n:ℝ)] : Measure M) (ball p R) ≤ ENNReal.ofReal (A * R ^ n)) :
    IsFiniteMeasure (μH[(n:ℝ)] : Measure M) ∧
    ∃ A > (0:ℝ), ∀ p : M, ∀ R : ℝ, 0 < R → (μH[(n:ℝ)] : Measure M) (ball p R) ≤ ENNReal.ofReal (A * R ^ n) := by
  choose A hA c hc R₀ hR₀ H using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => ball x (R₀ x)) (fun x => ball_mem_nhds _ (hR₀ x))
  have hcov : ∀ p : M, ∃ x ∈ t, p ∈ ball x (R₀ x) := by
    intro p
    have : p ∈ (⊤ : Set M) := trivial
    rw [← ht] at this
    simpa using this
  have hfin : IsFiniteMeasure (μH[(n:ℝ)] : Measure M) := by
    constructor
    have : (univ : Set M) = ⋃ x ∈ t, ball x (R₀ x) := ht.symm
    rw [this]
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    refine ENNReal.sum_lt_top.2 fun x _ => ?_
    exact ((H x x (mem_ball_self (hR₀ x)) _ (hR₀ x) le_rfl).2).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  set m := (μH[(n:ℝ)] : Measure M).real univ
  have hm : 0 ≤ m := measureReal_nonneg
  refine ⟨1 + ∑ x ∈ t, (A x + m / (R₀ x) ^ n), ?_, ?_⟩
  · have : 0 ≤ ∑ x ∈ t, (A x + m / (R₀ x) ^ n) := Finset.sum_nonneg fun x _ => by
      have := hA x; have := hR₀ x; positivity
    linarith
  intro p R hR
  obtain ⟨x, hx, hpx⟩ := hcov p
  have h1 : A x + m / (R₀ x) ^ n ≤ 1 + ∑ x ∈ t, (A x + m / (R₀ x) ^ n) := by
    have := Finset.single_le_sum (f := fun x => A x + m / (R₀ x) ^ n) (fun x _ => by
      have := hA x; have := hR₀ x; positivity) hx
    linarith
  have h2 : 0 ≤ m / (R₀ x) ^ n := by have := hR₀ x; positivity
  have h3 := hA x
  have h4 := hR₀ x
  rcases le_or_gt R (R₀ x) with h | h
  · refine ((H x p hpx R hR h).2).trans ?_
    apply ENNReal.ofReal_le_ofReal
    gcongr; linarith
  · calc (μH[(n:ℝ)] : Measure M) (ball p R) ≤ μH[(n:ℝ)] univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal m := (ofReal_measureReal).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc m = m / (R₀ x) ^ n * (R₀ x) ^ n := (div_mul_cancel₀ _ (pow_pos h4 n).ne').symm
          _ ≤ (1 + ∑ x ∈ t, (A x + m / (R₀ x) ^ n)) * R ^ n := by
            exact mul_le_mul (by linarith) (pow_le_pow_left₀ h4.le h.le n) (by positivity) (by linarith)

/-- approximate identity -/
noncomputable def kap (n : ℕ) (ε Q : ℝ) : ℝ := ε ^ 2 * (Q + ε ^ 2) ^ (-(n:ℝ)/2 - 1)

lemma kap_nonneg {n : ℕ} {ε Q : ℝ} (hQ : 0 ≤ Q) : 0 ≤ kap n ε Q := by
  unfold kap; positivity

/-- the limit argument -/
lemma approx_id {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] {n : ℕ} (hn : 1 ≤ n)
    {c a₁ a₂ R₀ : ℝ} (hc : 0 < c) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hR₀ : 0 < R₀) (p : M)
    (hvol : ∀ R : ℝ, 0 < R → R ≤ R₀ → ENNReal.ofReal (c * R ^ n) ≤ μ (ball p R))
    (Q : M → ℝ) (hQm : Measurable Q) (hQ0 : ∀ z, 0 ≤ Q z)
    (hQ2 : ∀ z, Q z ≤ a₂ * dist z p ^ 2)
    (g : M → ℂ) (hg : Integrable g μ) (hg1 : ∀ z, g z ≠ 0 → a₁ * dist z p ^ 2 ≤ Q z)
    (hgc : ContinuousAt g p) {b : ℝ} (hb : 0 < b) (hgp : g p = (b:ℂ))
    {T : ℝ} (hT : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖∫ z, ((kap n ε (Q z) : ℝ) : ℂ) * g z ∂μ‖ ≤ T) :
    c * (a₂ + 1) ^ (-(n:ℝ)/2 - 1) / 2 * b ≤ T := by
  have hs : (-(n:ℝ)/2 - 1) < 0 := by
    have : (0:ℝ) ≤ n := by positivity
    linarith
  set s := (-(n:ℝ)/2 - 1) with hsdef
  -- near p
  obtain ⟨δ, hδ, hδg⟩ : ∃ δ > 0, ∀ z ∈ ball p δ, b / 2 ≤ (g z).re := by
    have h1 : ContinuousAt (fun z => (g z).re) p := Complex.continuous_re.continuousAt.comp hgc
    have h2 : b / 2 < (g p).re := by rw [hgp, Complex.ofReal_re]; linarith
    exact Metric.eventually_nhds_iff_ball.1 ((h1.eventually (lt_mem_nhds h2)).mono fun _ h => h.le)
  have hkm : ∀ ε : ℝ, Measurable (fun z => kap n ε (Q z)) := by
    intro ε; unfold kap
    exact ((hQm.add_const _).pow_const _).const_mul _
  have hkb : ∀ ε : ℝ, 0 < ε → ∀ z, kap n ε (Q z) ≤ ε ^ 2 * (ε ^ 2) ^ s := by
    intro ε hε z
    unfold kap
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hQ0 z]) hs.le
  have hint : ∀ ε : ℝ, 0 < ε → Integrable (fun z => ((kap n ε (Q z) : ℝ) : ℂ) * g z) μ := by
    intro ε hε
    refine hg.bdd_mul (c := ε ^ 2 * (ε ^ 2) ^ s) ?_ ?_
    · exact (Complex.measurable_ofReal.comp (hkm ε)).aestronglyMeasurable
    · filter_upwards with z
      rw [Complex.norm_real, Real.norm_of_nonneg (kap_nonneg (hQ0 z))]
      exact hkb ε hε z
  set I := ∫ z, ‖g z‖ ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε ≤ R₀ → ε ≤ δ →
      c * (a₂ + 1) ^ s / 2 * b ≤ T + ε ^ 2 * ((a₁ * δ ^ 2) ^ s * I) := by
    intro ε hε h1 h2 h3
    have hre : ∫ z, kap n ε (Q z) * (g z).re ∂μ ≤ T := by
      have e1 : (∫ z, ((kap n ε (Q z) : ℝ) : ℂ) * g z ∂μ).re = ∫ z, kap n ε (Q z) * (g z).re ∂μ := by
        have := integral_re (hint ε hε)
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at this
        exact this.symm
      rw [← e1]
      exact (Complex.re_le_norm _).trans (hT ε hε h1)
    have hintr : Integrable (fun z => kap n ε (Q z) * (g z).re) μ := by
      have := (hint ε hε).re
      simpa only [RCLike.re_to_complex, Complex.re_ofReal_mul] using this
    have hlow : ∀ z, (ball p ε).indicator (fun _ => ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s * (b/2)) z
        - ε ^ 2 * (a₁ * δ ^ 2) ^ s * ‖g z‖ ≤ kap n ε (Q z) * (g z).re := by
      intro z
      have hpp : 0 ≤ ε ^ 2 * (a₁ * δ ^ 2) ^ s * ‖g z‖ := by positivity
      by_cases hzε : z ∈ ball p ε
      · rw [indicator_of_mem hzε]
        have hz : dist z p < ε := hzε
        have h4 := hδg z (ball_subset_ball h3 hzε)
        have h5 : ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s ≤ kap n ε (Q z) := by
          unfold kap
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_nonpos (by have := hQ0 z; positivity) _ hs.le
          have : dist z p ^ 2 ≤ ε ^ 2 := by gcongr
          have := hQ2 z
          nlinarith
        have h6 : 0 ≤ kap n ε (Q z) := kap_nonneg (hQ0 z)
        calc _ ≤ ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s * (b/2) := by linarith
          _ ≤ _ := by gcongr
      · rw [indicator_of_notMem hzε, zero_sub]
        by_cases hzδ : z ∈ ball p δ
        · have h4 := hδg z hzδ
          have h6 : 0 ≤ kap n ε (Q z) := kap_nonneg (hQ0 z)
          have : 0 ≤ kap n ε (Q z) * (g z).re := mul_nonneg h6 (by linarith)
          linarith
        · by_cases hg0 : g z = 0
          · simp [hg0]
          have hz : δ ≤ dist z p := not_lt.1 hzδ
          have h7 : kap n ε (Q z) ≤ ε ^ 2 * (a₁ * δ ^ 2) ^ s := by
            unfold kap
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hs.le
            have h8 := hg1 z hg0
            have : a₁ * δ ^ 2 ≤ a₁ * dist z p ^ 2 := by gcongr
            have : 0 < ε ^ 2 := by positivity
            linarith
          have h6 : 0 ≤ kap n ε (Q z) := kap_nonneg (hQ0 z)
          have h9 : |(g z).re| ≤ ‖g z‖ := Complex.abs_re_le_norm _
          have h10 : kap n ε (Q z) * |(g z).re| ≤ ε ^ 2 * (a₁ * δ ^ 2) ^ s * ‖g z‖ := by gcongr
          have h11 : -(kap n ε (Q z) * |(g z).re|) ≤ kap n ε (Q z) * (g z).re := by
            rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) h6
          linarith
    have hind : Integrable ((ball p ε).indicator (fun _ => ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s * (b/2))) μ :=
      (integrable_const _).indicator measurableSet_ball
    have h12 := integral_mono (hind.sub (hg.norm.const_mul (ε ^ 2 * (a₁ * δ ^ 2) ^ s))) hintr hlow
    simp only [Pi.sub_apply] at h12
    rw [integral_sub hind (hg.norm.const_mul _), integral_const_mul, integral_indicator measurableSet_ball,
      setIntegral_const, smul_eq_mul] at h12
    have hv : c * ε ^ n ≤ μ.real (ball p ε) := by
      have := ENNReal.toReal_mono (measure_ne_top μ _) (hvol ε hε h2)
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hpow : ε ^ n * (ε ^ 2 * (ε ^ 2) ^ s) = 1 := by
      rw [← Real.rpow_natCast ε n, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le, ← Real.rpow_add hε,
        ← Real.rpow_add hε, hsdef]
      convert Real.rpow_zero ε using 2
      push_cast; ring
    have h13 : c * (a₂ + 1) ^ s / 2 * b ≤ μ.real (ball p ε) * (ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s * (b/2)) := by
      calc c * (a₂ + 1) ^ s / 2 * b = c * (a₂ + 1) ^ s / 2 * b * (ε ^ n * (ε ^ 2 * (ε ^ 2) ^ s)) := by
            rw [hpow, mul_one]
        _ = (c * ε ^ n) * (ε ^ 2 * ((a₂ + 1) * ε ^ 2) ^ s * (b/2)) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ _ := by gcongr
    rw [← mul_assoc (ε ^ 2)]
    linarith
  have hlim : Tendsto (fun ε : ℝ => T + ε ^ 2 * ((a₁ * δ ^ 2) ^ s * I)) (𝓝[>] 0)
      (𝓝 (T + 0 ^ 2 * ((a₁ * δ ^ 2) ^ s * I))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    apply Continuous.tendsto; fun_prop
  rw [zero_pow two_ne_zero, zero_mul, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < min 1 (min R₀ δ) by positivity)] with ε hε
  have := hε.2.le
  exact key ε hε.1 (this.trans (min_le_left _ _)) (this.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (this.trans ((min_le_right _ _).trans (min_le_right _ _)))

section linalg
variable {n : ℕ} {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

lemma cliff_sum (c : T →ₗ[ℝ] (W →ₗ[ℂ] W)) (e : OrthonormalBasis (Fin n) ℝ T) (w : T) (u : W) :
    ∑ i, ((inner ℝ w (e i) : ℝ) : ℂ) • c (e i) u = c w u := by
  conv_rhs => rw [← e.sum_repr' w]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, real_inner_comm]
  exact (Complex.coe_smul _ _)

lemma cliff_main (c : T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (hc : ∀ v u, c v (c v u) = (-((inner ℝ v v : ℝ) : ℂ)) • u)
    (e : OrthonormalBasis (Fin n) ℝ T) (ℓ : Fin n → T →ₗ[ℝ] ℝ) (X : Fin n → T)
    (hX : ∀ v, v = ∑ j, ℓ j v • X j) (u : W) :
    ∑ j, ∑ i, ((ℓ j (e i) : ℝ) : ℂ) • c (e i) (c (X j) u) = (-(n:ℂ)) • u := by
  rw [Finset.sum_comm]
  have h1 : ∀ i, ∑ j, ((ℓ j (e i) : ℝ) : ℂ) • c (e i) (c (X j) u) = -u := by
    intro i
    have h2 : c (e i) u = ∑ j, ((ℓ j (e i) : ℝ) : ℂ) • c (X j) u := by
      conv_lhs => rw [hX (e i)]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      exact (Complex.coe_smul _ _)
    have h3 := hc (e i) u
    rw [h2, map_sum] at h3
    simp only [map_smul] at h3
    rw [h3]
    have : inner ℝ (e i) (e i) = (1:ℝ) := by simp
    rw [this]; simp
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  simp [← Nat.cast_smul_eq_nsmul ℂ]

lemma cliff_low (c : T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (e : OrthonormalBasis (Fin n) ℝ T) (ℓ : Fin n → T →ₗ[ℝ] ℝ) (X : Fin n → T)
    (hX : ∀ v, v = ∑ j, ℓ j v • X j) (w : T) (u : W) :
    ∑ l, ((inner ℝ w (X l) : ℝ) : ℂ) • (∑ i, ((ℓ l (e i) : ℝ) : ℂ) • c (e i) u) = c w u := by
  rw [← cliff_sum c e w u]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  conv_rhs => rw [hX (e i), inner_sum]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_right]; push_cast; ring

/-- the pointwise symbol computation -/
lemma cliff_total (c : T →ₗ[ℝ] (W →ₗ[ℂ] W))
    (hc : ∀ v u, c v (c v u) = (-((inner ℝ v v : ℝ) : ℂ)) • u)
    (e : OrthonormalBasis (Fin n) ℝ T) (ℓ : Fin n → T →ₗ[ℝ] ℝ) (X : Fin n → T)
    (hX : ∀ v, v = ∑ j, ℓ j v • X j) (u : W) (η : T →ₗ[ℝ] ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (k k' t : ℝ) (df : Fin n → T →ₗ[ℝ] ℝ)
    (hdf : ∀ j v, df j v = k * x j * η v + t * k * ℓ j v +
      t * x j * (k' * (2 * ∑ m, ∑ l, A m l * x m * ℓ l v))) :
    ∑ j, ∑ i, ((df j (e i) : ℝ) : ℂ) • c (e i) (c (X j) u) =
      ((t * (-n * k - 2 * k' * ∑ j, ∑ m, A j m * x j * x m) : ℝ) : ℂ) • u
      + (∑ j, ((k * x j : ℝ) : ℂ) • (∑ i, ((η (e i) : ℝ) : ℂ) • c (e i) (c (X j) u))
      + ∑ j, ∑ m, ∑ l, ((2 * t * k' * (x j * x m * (A m l - inner ℝ (X m) (X l))) : ℝ) : ℂ) •
          (∑ i, ((ℓ l (e i) : ℝ) : ℂ) • c (e i) (c (X j) u))
      + ((2 * t * k' * ∑ j, ∑ m, (A j m - inner ℝ (X j) (X m)) * x j * x m : ℝ) : ℂ) • u) := by
  set S : Fin n → W → W := fun l w => ∑ i, ((ℓ l (e i) : ℝ) : ℂ) • c (e i) w with hS
  set τ : W → W := fun w => ∑ i, ((η (e i) : ℝ) : ℂ) • c (e i) w with hτ
  set Y : T := ∑ j, x j • X j with hY
  have h1 : ∀ j, ∑ i, ((df j (e i) : ℝ) : ℂ) • c (e i) (c (X j) u) =
      ((k * x j : ℝ) : ℂ) • τ (c (X j) u) + ((t * k : ℝ) : ℂ) • S j (c (X j) u) +
      ∑ m, ∑ l, ((2 * t * k' * (x j * x m * A m l) : ℝ) : ℂ) • S l (c (X j) u) := by
    intro j
    simp only [hS, hτ, Finset.smul_sum, smul_smul]
    have : ∑ m, ∑ l, ∑ i, (((2 * t * k' * (x j * x m * A m l) : ℝ) : ℂ) * ((ℓ l (e i) : ℝ) : ℂ)) •
        c (e i) (c (X j) u) = ∑ i, (∑ m, ∑ l, ((2 * t * k' * (x j * x m * A m l) : ℝ) : ℂ) *
          ((ℓ l (e i) : ℝ) : ℂ)) • c (e i) (c (X j) u) := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm]
    rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, ← add_smul, hdf]
    congr 1
    push_cast
    simp only [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∑ j, S j (c (X j) u) = (-(n:ℂ)) • u := cliff_main c hc e ℓ X hX u
  have h3 : ∀ m w, ∑ l, ((inner ℝ (X m) (X l) : ℝ) : ℂ) • S l w = c (X m) w :=
    fun m w => cliff_low c e ℓ X hX (X m) w
  have h4 : ∑ j, ∑ m, ((x j * x m : ℝ) : ℂ) • c (X m) (c (X j) u) = (-((inner ℝ Y Y : ℝ) : ℂ)) • u := by
    rw [← hc Y u]
    have h5 : ∀ w, c Y w = ∑ m, ((x m : ℝ) : ℂ) • c (X m) w := by
      intro w
      rw [hY, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, LinearMap.smul_apply]; exact (Complex.coe_smul _ _)
    rw [h5 u, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, h5, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]; push_cast; rfl
  have h6 : (inner ℝ Y Y : ℝ) = ∑ j, ∑ m, inner ℝ (X j) (X m) * x j * x m := by
    rw [hY, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right]; simp; ring
  have h7 : ∑ j, ∑ m, ∑ l, ((2 * t * k' * (x j * x m * A m l) : ℝ) : ℂ) • S l (c (X j) u) =
      ∑ j, ∑ m, ∑ l, ((2 * t * k' * (x j * x m * (A m l - inner ℝ (X m) (X l))) : ℝ) : ℂ) • S l (c (X j) u)
      + ((2 * t * k' : ℝ) : ℂ) • ((-((inner ℝ Y Y : ℝ) : ℂ)) • u) := by
    rw [← h4, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← h3 m, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_add_distrib, h7,
    ← Finset.smul_sum, h2, h6]
  have h8 : ∑ j, ∑ m, (A j m - inner ℝ (X j) (X m)) * x j * x m =
      ∑ j, ∑ m, A j m * x j * x m - ∑ j, ∑ m, inner ℝ (X j) (X m) * x j * x m := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [h8]
  set P := ∑ j, ((k * x j : ℝ) : ℂ) • τ (c (X j) u)
  set R := ∑ j, ∑ m, ∑ l, ((2 * t * k' * (x j * x m * (A m l - inner ℝ (X m) (X l))) : ℝ) : ℂ) • S l (c (X j) u)
  set q1 := ∑ j, ∑ m, A j m * x j * x m
  set q2 := ∑ j, ∑ m, inner ℝ (X j) (X m) * x j * x m
  push_cast
  module
end linalg

section herm
variable {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Euc n) M]
      {r : ℕ} {V : M → Type} [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V]
      {h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ}

/-- the inner product core of a fibre -/
noncomputable abbrev hcore (hh : IsSmoothHermitian n r M V h) (p : M) :
    InnerProductSpace.Core ℂ (V p) where
  inner u v := h p v u
  conj_inner_symm u v := hh.1 p u v
  re_inner_nonneg u := hh.2.1 p u
  add_left u v w := by simp
  smul_left u v a := by simp
  definite u hu := hh.2.2.1 p u (by rw [hu]; simp)

lemma hnorm_facts (hh : IsSmoothHermitian n r M V h) (p : M) :
    (∀ u v : V p, hnorm h p (u + v) ≤ hnorm h p u + hnorm h p v) ∧
    (∀ u v : V p, ‖h p u v‖ ≤ hnorm h p u * hnorm h p v) ∧
    (∀ (a : ℂ) (u : V p), hnorm h p (a • u) = ‖a‖ * hnorm h p u) ∧
    (∀ u : V p, h p u u = ((hnorm h p u ^ 2 : ℝ) : ℂ)) := by
  letI := hcore hh p
  letI : NormedAddCommGroup (V p) := (hcore hh p).toNormedAddCommGroup
  letI : InnerProductSpace ℂ (V p) := InnerProductSpace.ofCore (hcore hh p).toCore
  have hn : ∀ u : V p, hnorm h p u = ‖u‖ := fun u => rfl
  refine ⟨fun u v => ?_, fun u v => ?_, fun a u => ?_, fun u => ?_⟩
  · rw [hn, hn, hn]; exact norm_add_le _ _
  · rw [hn, hn, mul_comm]; exact norm_inner_le_norm (𝕜 := ℂ) v u
  · rw [hn, hn]; exact norm_smul _ _
  · rw [hn]
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · push_cast; rfl

lemma hnorm_nonneg (p : M) (u : V p) : 0 ≤ hnorm h p u := Real.sqrt_nonneg _

lemma hnorm_zero' (hh : IsSmoothHermitian n r M V h) (p : M) : hnorm h p (0 : V p) = 0 := by
  have := (hnorm_facts hh p).2.2.1 0 0
  simpa using this

lemma hnorm_sum_le (hh : IsSmoothHermitian n r M V h) (p : M) {ι : Type*} (t : Finset ι) (u : ι → V p) :
    hnorm h p (∑ i ∈ t, u i) ≤ ∑ i ∈ t, hnorm h p (u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [hnorm_zero' hh]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((hnorm_facts hh p).1 _ _).trans (by gcongr)

lemma hnorm_eq_zero (hh : IsSmoothHermitian n r M V h) (p : M) (u : V p) (h0 : hnorm h p u = 0) : u = 0 := by
  apply hh.2.2.1 p u
  have := (hnorm_facts hh p).2.2.2 u
  rw [this, h0]; simp

lemma sec_bdd [CompactSpace M] (hh : IsSmoothHermitian n r M V h) {s : ∀ p : M, V p}
    (hs : IsSmoothSec n r M V s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z, hnorm h z (s z) ≤ B := by
  have h1 : Continuous (fun p => Real.sqrt (h p (s p) (s p)).re) :=
    Real.continuous_sqrt.comp (Complex.continuous_re.comp (hh.2.2.2 s s hs hs).continuous)
  obtain ⟨B, hB⟩ := (isCompact_univ.image h1).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
  exact (hB ⟨z, mem_univ z, rfl⟩).trans (le_max_left _ _)

/-- operators that are linear on the span of a finite frame are uniformly bounded -/
lemma fam_bdd [CompactSpace M] (hh : IsSmoothHermitian n r M V h) {ι : Type*} (I : Finset ι)
    {s : ι → Fin r → ∀ p : M, V p} (hs : ∀ i k, IsSmoothSec n r M V (s i k)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i ∈ I, ∀ z, ∀ w : Fib r, hnorm h z (∑ k, w k • s i k z) ≤ B * ‖w‖ := by
  choose B hB0 hB using fun i k => sec_bdd hh (hs i k)
  have hB1 : ∀ i ∈ I, ∑ k, B i k ≤ ∑ i ∈ I, ∑ k, B i k := fun i hi =>
    Finset.single_le_sum (f := fun i => ∑ k, B i k) (fun i _ => Finset.sum_nonneg fun k _ => hB0 i k) hi
  have hpos : 0 ≤ ∑ i ∈ I, ∑ k, B i k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB0 i k
  refine ⟨1 + ∑ i ∈ I, ∑ k, B i k, by linarith, fun i hi z w => ?_⟩
  calc hnorm h z (∑ k, w k • s i k z) ≤ ∑ k, hnorm h z (w k • s i k z) := hnorm_sum_le hh z _ _
    _ ≤ ∑ k, B i k * ‖w‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [(hnorm_facts hh z).2.2.1, mul_comm]
        have := hB i k z
        have := hnorm_nonneg (h := h) z (s i k z)
        have := PiLp.norm_apply_le w k
        have := hB0 i k
        gcongr
    _ = (∑ k, B i k) * ‖w‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr; linarith [hB1 i hi]

/-- lower bound for a continuous field of positive forms -/
lemma coord_bdd (hh : IsSmoothHermitian n r M V h) {s : Fin r → ∀ p : M, V p}
    (hs : ∀ k, IsSmoothSec n r M V (s k)) (p₀ : M)
    (hli : ∀ w : Fib r, ∑ k, w k • s k p₀ = 0 → w = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 p₀, ∀ w : Fib r, ‖w‖ ≤ B * hnorm h z (∑ k, w k • s k z) := by
  set Φ : M × Fib r → ℝ := fun x => (h x.1 (∑ k, x.2 k • s k x.1) (∑ k, x.2 k • s k x.1)).re with hΦ
  have hΦe : Φ = fun x => (∑ j, ∑ k, x.2 j * (starRingEnd ℂ (x.2 k) * h x.1 (s j x.1) (s k x.1))).re := by
    funext x
    simp only [hΦ, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg Complex.re (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    ring
  have hΦc : Continuous Φ := by
    rw [hΦe]
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
    have h1 : Continuous (fun x : M × Fib r => h x.1 (s j x.1) (s k x.1)) :=
      (hh.2.2.2 _ _ (hs j) (hs k)).continuous.comp continuous_fst
    have h2 : ∀ j, Continuous (fun x : M × Fib r => x.2 j) := fun j =>
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    exact (h2 j).mul ((Complex.continuous_conj.comp (h2 k)).mul h1)
  have hS : IsCompact (sphere (0 : Fib r) 1) := isCompact_sphere _ _
  have hpos : ∀ w ∈ sphere (0 : Fib r) 1, 0 < Φ (p₀, w) := by
    intro w hw
    rcases (hh.2.1 p₀ (∑ k, w k • s k p₀)).lt_or_eq with h1 | h1
    · exact h1
    · have := hli w (hh.2.2.1 _ _ h1.symm)
      rw [this] at hw; simp at hw
  obtain ⟨m, hm, hm1⟩ : ∃ m > 0, ∀ w ∈ sphere (0 : Fib r) 1, m < Φ (p₀, w) := by
    rcases (sphere (0 : Fib r) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨w0, hw0, hmin⟩ := hS.exists_isMinOn hne (hΦc.comp (Continuous.prodMk_right p₀)).continuousOn
      refine ⟨Φ (p₀, w0) / 2, half_pos (hpos _ hw0), fun w hw => ?_⟩
      have h1 : Φ (p₀, w0) ≤ Φ (p₀, w) := hmin hw
      linarith [hpos _ hw0]
  have hev : ∀ᶠ z in 𝓝 p₀, ∀ w ∈ sphere (0 : Fib r) 1, m < Φ (z, w) := by
    have ho : IsOpen {x : M × Fib r | m < Φ x} := isOpen_lt continuous_const hΦc
    have hsub : ({p₀} : Set M) ×ˢ sphere (0 : Fib r) 1 ⊆ {x : M × Fib r | m < Φ x} := by
      rintro ⟨a, w⟩ ⟨ha, hw⟩
      have ha' : a = p₀ := ha
      subst ha'; exact hm1 w hw
    obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := generalized_tube_lemma isCompact_singleton hS ho hsub
    filter_upwards [hu.mem_nhds (hu1 rfl)] with z hz w hw
    exact huv (mk_mem_prod hz (hv1 hw))
  refine ⟨1 / Real.sqrt m, by positivity, ?_⟩
  filter_upwards [hev] with z hz w
  rcases eq_or_ne w 0 with rfl | hw
  · simp; exact mul_nonneg (by positivity) (hnorm_nonneg _ _)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := hz (((‖w‖⁻¹ : ℝ) : ℂ) • w) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    field_simp)
  have h2 : ∑ k, (((‖w‖⁻¹ : ℝ) : ℂ) • w) k • s k z = ((‖w‖⁻¹ : ℝ) : ℂ) • ∑ k, w k • s k z := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_smul]
  have h3 : Real.sqrt m ≤ hnorm h z (((‖w‖⁻¹ : ℝ) : ℂ) • ∑ k, w k • s k z) := by
    rw [← h2]; exact Real.sqrt_le_sqrt h1.le
  rw [(hnorm_facts hh z).2.2.1, Complex.norm_real, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hwn] at h3
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith
end herm

section geom
variable {n : ℕ} {M : Type} [MetricSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]

/-- real differential -/
noncomputable def dR (f : M → ℝ) (z : M) : TangentSpace (𝓡 n) z →ₗ[ℝ] ℝ :=
  (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f z).toLinearMap

omit [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] in
lemma mfderiv_eq' {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : M → E'} {z : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E') f z) (v : TangentSpace (𝓡 n) z) :
    (id (α := E') (mfderiv (𝓡 n) 𝓘(ℝ, E') f z v)) =
      fderiv ℝ (f ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z) v := by
  have h1 := hf.hasMFDerivAt.2
  have e1 : writtenInExtChartAt (𝓡 n) 𝓘(ℝ, E') z f = f ∘ (extChartAt (𝓡 n) z).symm := by
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
  rw [e1, ModelWithCorners.range_eq_univ] at h1
  have key : ∀ L : Euc n →L[ℝ] E', HasFDerivWithinAt (f ∘ (extChartAt (𝓡 n) z).symm) L univ
      (extChartAt (𝓡 n) z z) → ∀ v : Euc n, L v =
        fderiv ℝ (f ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z) v := fun L hL v => by
    rw [(hasFDerivWithinAt_univ.1 hL).fderiv]
  exact key _ h1 v

omit [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] in
lemma diff_chart {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : M → E'} {z : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E') f z) :
    DifferentiableAt ℝ (f ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z) := by
  have := hf.differentiableWithinAt_writtenInExtChartAt
  simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using this

omit [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] in
lemma dR_eq {f : M → ℝ} {z : M} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f z) (v : TangentSpace (𝓡 n) z) :
    dR f z v = fderiv ℝ (f ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z) v :=
  mfderiv_eq' hf v

omit [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M] in
/-- the differential of the coefficient functions -/
lemma dR_coef {χ : M → ℝ} {y : Fin n → M → ℝ} {z : M}
    (hχ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) χ z) (hy : ∀ j, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (y j) z)
    (b : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (g : ℝ → ℝ) (k' : ℝ)
    (hg : HasDerivAt g k' (∑ m, ∑ l, A m l * (y m z - b m) * (y l z - b l)))
    (j : Fin n)
    (hF : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun w => χ w * (y j w - b j) *
      g (∑ m, ∑ l, A m l * (y m w - b m) * (y l w - b l))) z)
    (v : TangentSpace (𝓡 n) z) :
    dR (fun w => χ w * (y j w - b j) * g (∑ m, ∑ l, A m l * (y m w - b m) * (y l w - b l))) z v =
      g (∑ m, ∑ l, A m l * (y m z - b m) * (y l z - b l)) * (y j z - b j) * dR χ z v +
      χ z * g (∑ m, ∑ l, A m l * (y m z - b m) * (y l z - b l)) * dR (y j) z v +
      χ z * (y j z - b j) * (k' * (2 * ∑ m, ∑ l, A m l * (y m z - b m) * dR (y l) z v)) := by
  rw [dR_eq hF, dR_eq hχ, dR_eq (hy j)]
  simp only [dR_eq (hy _)]
  set E := (extChartAt (𝓡 n) z).symm with hE
  set o := extChartAt (𝓡 n) z z with ho
  have hEo : E o = z := by simp [hE, ho]
  have h1 := (diff_chart hχ).hasFDerivAt
  have h2 := fun l => (diff_chart (hy l)).hasFDerivAt
  rw [← hE, ← ho] at h1
  have h3 : ∀ l, HasFDerivAt (fun x => y l (E x) - b l) (fderiv ℝ (y l ∘ E) o) o := fun l => (h2 l).sub_const (b l)
  have h4 : HasFDerivAt (fun x => ∑ m, ∑ l, A m l * (y m (E x) - b m) * (y l (E x) - b l))
      (∑ m, ∑ l, ((A m l * (y m (E o) - b m)) • fderiv ℝ (y l ∘ E) o +
        (y l (E o) - b l) • (A m l • fderiv ℝ (y m ∘ E) o))) o := by
    refine HasFDerivAt.fun_sum fun m _ => HasFDerivAt.fun_sum fun l _ => ?_
    exact ((h3 m).const_mul (A m l)).mul (h3 l)
  have hg' : HasDerivAt g k' ((fun x => ∑ m, ∑ l, A m l * (y m (E x) - b m) * (y l (E x) - b l)) o) := by
    simp only [hEo]; exact hg
  have h5 := (h1.mul (h3 j)).mul (hg'.comp_hasFDerivAt o h4)
  have h6 := h5.fderiv
  have h7 : ((fun w => χ w * (y j w - b j) * g (∑ m, ∑ l, A m l * (y m w - b m) * (y l w - b l))) ∘ E) =
      (((χ ∘ E) * (fun x => y j (E x) - b j)) *
        (g ∘ (fun x => ∑ m, ∑ l, A m l * (y m (E x) - b m) * (y l (E x) - b l)))) := rfl
  rw [h7]
  revert v
  show ∀ v : Euc n, _
  intro v
  refine (congrArg (fun L : Euc n →L[ℝ] ℝ => L v) h6).trans ?_
  simp only [Pi.mul_apply, Function.comp_apply, hEo, _root_.add_apply, _root_.smul_apply,
    _root_.sum_apply, smul_eq_mul]
  set d := fun l => (fderiv ℝ (y l ∘ E) o) v with hd
  have h8 : ∑ m, ∑ l, (A m l * (y m z - b m) * (fderiv ℝ (y l ∘ E) o) v +
      (y l z - b l) * (A m l * (fderiv ℝ (y m ∘ E) o) v)) =
      2 * ∑ m, ∑ l, A m l * (y m z - b m) * (fderiv ℝ (y l ∘ E) o) v := by
    simp only [Finset.sum_add_distrib]
    rw [two_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hA l m]; ring
  rw [h8]
  ring
end geom

section dirac
variable {n : ℕ} {M : Type} [MetricSpace M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      {r : ℕ} {V : M → Type} [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
      {h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ}
      {cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p}
      {c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p)}
      {D : (∀ p : M, V p) → (∀ p : M, V p)}

lemma sec_add {s₁ s₂ : ∀ p : M, V p} (h1 : IsSmoothSec n r M V s₁) (h2 : IsSmoothSec n r M V s₂) :
    IsSmoothSec n r M V (fun q => s₁ q + s₂ q) := by
  exact ContMDiff.add_section h1 h2

omit [VectorBundle ℝ (Fib r) V] in
lemma sec_csmul {f : M → ℂ} {s : ∀ p : M, V p} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) f)
    (h1 : IsSmoothSec n r M V s) :
    IsSmoothSec n r M V (fun q => f q • s q) := by
  intro x
  have h2 := h1 x
  rw [contMDiffAt_section] at h2 ⊢
  have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Fib r) (∞ : WithTop ℕ∞)
      (fun q => f q • ((trivializationAt (Fib r) V x) ⟨q, s q⟩).2) x := by
    have hb : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : ℂ × Fib r => x.1 • x.2) :=
      (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := Fib r)).contDiff
    exact hb.contMDiff.contMDiffAt.comp x ((hf x).prodMk_space h2)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (Fib r) V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (Fib r) V x)] with q hq
  exact ((trivializationAt (Fib r) V x).linear ℂ hq).map_smul (f q) (s q)

omit [VectorBundle ℝ (Fib r) V] in
lemma sec_rsmul {f : M → ℝ} {s : ∀ p : M, V p} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f)
    (h1 : IsSmoothSec n r M V s) :
    IsSmoothSec n r M V (fun q => ((f q : ℝ) : ℂ) • s q) :=
  sec_csmul (Complex.ofRealCLM.contDiff.contMDiff.comp hf) h1

lemma sec_zero : IsSmoothSec n r M V (fun _ => 0) := contMDiff_zeroSection ℝ V

lemma sec_sum {ι : Type*} (t : Finset ι) {s : ι → ∀ p : M, V p} (h1 : ∀ i, IsSmoothSec n r M V (s i)) :
    IsSmoothSec n r M V (fun q => ∑ i ∈ t, s i q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using sec_zero
  | insert a t ha ih => simp only [Finset.sum_insert ha]; exact sec_add (h1 a) ih

lemma exists_onb (z : M) : Nonempty (OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) z)) := by
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 n) z) = n := by
    have : Module.finrank ℝ (Euc n) = n := by simp
    exact this
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) z) := inferInstanceAs (FiniteDimensional ℝ (Euc n))
  exact ⟨(stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) z)).reindex (finCongr h1)⟩

lemma D_formula (hD : IsDiracOperator n r M V h cov c D) (z : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) z)) {s : ∀ p : M, V p}
    (hs : IsSmoothSec n r M V s) : D s z = ∑ i, c z (e i) (cov z (e i) s) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := hD
  refine h10 z (fun i => e i) (fun i j => ?_) s hs
  rw [e.inner_eq_ite]

lemma D_add (hD : IsDiracOperator n r M V h cov c D) {s₁ s₂ : ∀ p : M, V p}
    (h1 : IsSmoothSec n r M V s₁) (h2 : IsSmoothSec n r M V s₂) (z : M) :
    D (fun q => s₁ q + s₂ q) z = D s₁ z + D s₂ z := by
  obtain ⟨e⟩ := exists_onb (n := n) z
  rw [D_formula hD z e (sec_add h1 h2), D_formula hD z e h1, D_formula hD z e h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hD.2.2.1 z _ _ _ h1 h2, map_add]

lemma D_csmul (hD : IsDiracOperator n r M V h cov c D) {f : M → ℂ} {s : ∀ p : M, V p}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) f)
    (h1 : IsSmoothSec n r M V s) (z : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) z)) :
    D (fun q => f q • s q) z = f z • D s z +
      ∑ i, (id (α := ℂ) (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f z (e i))) • c z (e i) (s z) := by
  rw [D_formula hD z e (sec_csmul hf h1), D_formula hD z e h1, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hD.2.2.2.1 z _ _ _ hf h1, map_add, map_smul, map_smul, add_comm]

lemma D_rsmul (hD : IsDiracOperator n r M V h cov c D) {f : M → ℝ} {s : ∀ p : M, V p}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f)
    (h1 : IsSmoothSec n r M V s) (z : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) z)) :
    D (fun q => ((f q : ℝ) : ℂ) • s q) z = ((f z : ℝ) : ℂ) • D s z +
      ∑ i, ((dR f z (e i) : ℝ) : ℂ) • c z (e i) (s z) := by
  have hf' : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) (∞ : WithTop ℕ∞) (fun q => ((f q : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hf
  rw [D_csmul hD hf' h1 z e]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hfd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f z := (hf.mdifferentiable (by simp)) z
  rw [mfderiv_eq' ((hf'.mdifferentiable (by simp)) z), dR_eq hfd]
  have := (Complex.ofRealCLM.hasFDerivAt (x := (f ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z))).comp
    (extChartAt (𝓡 n) z z) (diff_chart hfd).hasFDerivAt
  exact congrArg (fun L : Euc n →L[ℝ] ℂ => L (e i)) this.fderiv

lemma D_const (hD : IsDiracOperator n r M V h cov c D) (w : ℂ) {s : ∀ p : M, V p}
    (h1 : IsSmoothSec n r M V s) (z : M) :
    D (fun q => w • s q) z = w • D s z := by
  obtain ⟨e⟩ := exists_onb (n := n) z
  rw [D_csmul hD (f := fun _ => w) contMDiff_const h1 z e]
  simp only [mfderiv_const]
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun i _ => zero_smul ℂ _

lemma D_sum (hD : IsDiracOperator n r M V h cov c D) {ι : Type*} (t : Finset ι)
    {s : ι → ∀ p : M, V p} (h1 : ∀ i, IsSmoothSec n r M V (s i)) (z : M) :
    D (fun q => ∑ i ∈ t, s i q) z = ∑ i ∈ t, D (s i) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := D_const hD 0 (sec_zero (n := n) (r := r) (M := M) (V := V)) z
    simpa using this
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [D_add hD (h1 a) (sec_sum t h1), ih]
end dirac

instance contR {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)] :
    IsContinuousRiemannianBundle (Euc n) (fun p : M => TangentSpace (𝓡 n) p) := by
  obtain ⟨g, hg, h⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB := 𝓡 n) (n := (∞ : WithTop ℕ∞))
    (F := Euc n) (E := fun p : M => TangentSpace (𝓡 n) p)
  exact ⟨g, hg.continuous, h⟩

lemma two_point_rev' {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M] (x : M) :
    ∃ C > (0 : ℝ≥0), ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      edist y z ≤ C * edist (extChartAt (𝓡 n) x y) (extChartAt (𝓡 n) x z) := by
  haveI : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by simp)
  exact two_point_rev x

section pkg
variable {n : ℕ} {M : Type} [MetricSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]

/-- frames from a trivialization at a point -/
lemma dR_coord {y : M → Euc n} {z : M} (hy : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Euc n) y z) (j : Fin n)
    (v : TangentSpace (𝓡 n) z) :
    dR (fun w => y w j) z v = (id (α := Euc n) (mfderiv (𝓡 n) 𝓘(ℝ, Euc n) y z v)) j := by
  have hp : HasFDerivAt (fun x : Euc n => x j) (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ)
      ((y ∘ (extChartAt (𝓡 n) z).symm) (extChartAt (𝓡 n) z z)) :=
    (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).hasFDerivAt
  have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun w => y w j) z :=
    (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).differentiableAt.mdifferentiableAt.comp z hy
  rw [mfderiv_eq' hy]
  refine (mfderiv_eq' h1 v).trans ?_
  have h2 := hp.comp (extChartAt (𝓡 n) z z) (diff_chart hy).hasFDerivAt
  exact congrArg (fun L : Euc n →L[ℝ] ℝ => L v) h2.fderiv

lemma pkgT [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M] (p₀ : M) :
    ∃ (y : M → Euc n) (X : Fin n → ∀ p : M, TangentSpace (𝓡 n) p) (U : Set M) (K' : ℝ≥0),
      ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) (∞ : WithTop ℕ∞) y ∧
      (∀ j, ContMDiff (𝓡 n) (𝓡 n).tangent (∞ : WithTop ℕ∞)
        (fun p => (⟨p, X j p⟩ : TangentBundle (𝓡 n) M))) ∧
      IsOpen U ∧ p₀ ∈ U ∧ 0 < K' ∧
      (∀ z ∈ U, ∀ v : TangentSpace (𝓡 n) z, v = ∑ j, dR (fun w => y w j) z v • X j z) ∧
      (∀ z ∈ U, ∀ x : Euc n, ∀ j, dR (fun w => y w j) z (∑ i, x i • X i z) = x j) ∧
      (∀ a ∈ U, ∀ b ∈ U, edist a b ≤ K' * edist (y a) (y b)) ∧
      (∀ N ∈ 𝓝 p₀, N ⊆ U → y '' N ∈ 𝓝 (y p₀)) := by
  obtain ⟨K', hK', U1, hU1, hrev⟩ := two_point_rev' (n := n) p₀
  obtain ⟨f, -, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p₀).mem_iff.1 univ_mem
  set e := trivializationAt (Euc n) (TangentSpace (𝓡 n) : M → Type _) p₀ with he
  have heb : e.baseSet = (chartAt (Euc n) p₀).source := by rw [he]; simp
  set y : M → Euc n := fun x => f x • extChartAt (𝓡 n) p₀ x with hy
  have hys : ContMDiff (𝓡 n) 𝓘(ℝ, Euc n) (∞ : WithTop ℕ∞) y := f.contMDiff_smul contMDiffOn_extChartAt
  set X : Fin n → ∀ p : M, TangentSpace (𝓡 n) p := fun j p =>
    f p • e.symmL ℝ p (EuclideanSpace.single j (1:ℝ)) with hX
  have hXs : ∀ j, ContMDiff (𝓡 n) (𝓡 n).tangent (∞ : WithTop ℕ∞)
        (fun p => (⟨p, X j p⟩ : TangentBundle (𝓡 n) M)) := by
    intro j
    refine ContMDiffOn.smul_section_of_tsupport (u := e.baseSet) (f.contMDiff.contMDiffOn) e.open_baseSet
      (by rw [heb]; exact f.tsupport_subset_chartAt_source)
      (s := fun p => e.symmL ℝ p (EuclideanSpace.single j (1:ℝ))) ?_
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := (EuclideanSpace.single j (1:ℝ) : Euc n))).congr fun z hz => ?_
    rw [e.symmL_apply (R := ℝ) hz, e.apply_mk_symm hz]
  obtain ⟨U2, hU2, hU2o, hpU2⟩ := _root_.eventually_nhds_iff.1 (f.eventuallyEq_one)
  set U := U2 ∩ interior U1 ∩ (chartAt (Euc n) p₀).source with hU
  have hUo : IsOpen U := (hU2o.inter isOpen_interior).inter (chartAt (Euc n) p₀).open_source
  have hyU : ∀ z ∈ U, y z = extChartAt (𝓡 n) p₀ z := by
    intro z hz
    have : f z = 1 := hU2 z hz.1.1
    simp only [hy, this, one_smul]
  have hXU : ∀ z ∈ U, ∀ j, X j z = e.symmL ℝ z (EuclideanSpace.single j (1:ℝ)) := by
    intro z hz j
    have : f z = 1 := hU2 z hz.1.1
    simp only [hX, this, one_smul]
  have hdy : ∀ z ∈ U, ∀ v : TangentSpace (𝓡 n) z, ∀ j,
      dR (fun w => y w j) z v = (e.continuousLinearMapAt ℝ z v) j := by
    intro z hz v j
    rw [dR_coord ((hys.mdifferentiable (by simp)) z)]
    have h1 : y =ᶠ[𝓝 z] extChartAt (𝓡 n) p₀ := by
      filter_upwards [hUo.mem_nhds hz] with w hw using hyU w hw
    have h2 : mfderiv (𝓡 n) 𝓘(ℝ, Euc n) y z v = mfderiv (𝓡 n) 𝓘(ℝ, Euc n) (extChartAt (𝓡 n) p₀) z v := by
      rw [h1.mfderiv_eq]
      rfl
    have h3 : e.continuousLinearMapAt ℝ z = mfderiv (𝓡 n) 𝓘(ℝ, Euc n) (extChartAt (𝓡 n) p₀) z :=
      TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := 𝓡 n) (M := M) hz.2
    rw [h3]
    exact congrArg (fun u : Euc n => u j) h2
  have hsum : ∀ x : Euc n, x = ∑ i, x i • (EuclideanSpace.single i (1:ℝ) : Euc n) := by
    intro x
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsumX : ∀ z ∈ U, ∀ x : Euc n, ∑ i, x i • X i z = e.symmL ℝ z x := by
    intro z hz x
    conv_rhs => rw [hsum x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hXU z hz]
  refine ⟨y, X, U, K', hys, hXs, hUo, ⟨⟨hpU2, mem_interior_iff_mem_nhds.2 hU1⟩, mem_chart_source _ _⟩, hK', ?_, ?_, ?_, ?_⟩
  · intro z hz v
    have h1 : ∑ j, dR (fun w => y w j) z v • X j z = ∑ j, (e.continuousLinearMapAt ℝ z v) j • X j z :=
      Finset.sum_congr rfl fun j _ => by rw [hdy z hz]
    rw [h1, hsumX z hz, e.symmL_continuousLinearMapAt (by rw [heb]; exact hz.2)]
  · intro z hz x j
    rw [hsumX z hz, hdy z hz, e.continuousLinearMapAt_symmL (by rw [heb]; exact hz.2)]
  · intro a ha b hb
    rw [hyU a ha, hyU b hb]
    exact hrev a (interior_subset ha.1.2) b (interior_subset hb.1.2)
  · intro N hN hNU
    have h1 : y '' N = extChartAt (𝓡 n) p₀ '' N := image_congr fun z hz => hyU z (hNU hz)
    rw [h1, hyU p₀ (hNU (mem_of_mem_nhds hN)), ← map_extChartAt_nhds_of_boundaryless (I := 𝓡 n) p₀]
    exact image_mem_map hN

lemma pkgV {r : ℕ} {V : M → Type} [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)] (p₀ : M) :
    ∃ (s : Fin r → ∀ p : M, V p) (U : Set M), (∀ k, IsSmoothSec n r M V (s k)) ∧
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ (trivializationAt (Fib r) V p₀).baseSet ∧
      (∀ z ∈ U, ∀ w : Fib r, (trivializationAt (Fib r) V p₀).symmL ℂ z w = ∑ k, w k • s k z) ∧
      (∀ z ∈ U, ∀ u : V z, u = ∑ k, ((trivializationAt (Fib r) V p₀) ⟨z, u⟩).2 k • s k z) ∧
      (∀ z ∈ U, ∀ w : Fib r, ∑ k, w k • s k z = 0 → w = 0) := by
  set e := trivializationAt (Fib r) V p₀ with he
  have hb : e.baseSet ∈ 𝓝 p₀ := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p₀).mem_iff.1 hb
  set s : Fin r → ∀ p : M, V p := fun k p => f p • e.symmL ℂ p (EuclideanSpace.single k (1:ℂ)) with hs
  obtain ⟨U2, hU2, hU2o, hpU2⟩ := _root_.eventually_nhds_iff.1 (f.eventuallyEq_one)
  have hsU : ∀ z ∈ U2, ∀ k, s k z = e.symmL ℂ z (EuclideanSpace.single k (1:ℂ)) := by
    intro z hz j
    have : f z = 1 := hU2 z hz
    simp only [hs, this, one_smul]
  have hsum : ∀ x : Fib r, x = ∑ i, x i • (EuclideanSpace.single i (1:ℂ) : Fib r) := by
    intro x
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsumX : ∀ z ∈ U2, ∀ x : Fib r, e.symmL ℂ z x = ∑ i, x i • s i z := by
    intro z hz x
    conv_lhs => rw [hsum x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hsU z hz]
  refine ⟨s, U2 ∩ e.baseSet, ?_, hU2o.inter e.open_baseSet, ⟨hpU2, mem_of_mem_nhds hb⟩, inter_subset_right,
    fun z hz w => hsumX z hz.1 w, ?_, ?_⟩
  · intro k
    refine ContMDiffOn.smul_section_of_tsupport (u := e.baseSet) (f.contMDiff.contMDiffOn) e.open_baseSet hf
      (s := fun p => e.symmL ℂ p (EuclideanSpace.single k (1:ℂ))) ?_
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := (EuclideanSpace.single k (1:ℂ) : Fib r))).congr fun z hz => ?_
    rw [e.symmL_apply (R := ℂ) hz, e.apply_mk_symm hz]
  · intro z hz u
    rw [← hsumX z hz.1]
    have := e.symmL_continuousLinearMapAt (R := ℂ) hz.2 u
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℂ) hz.2] at this
    exact this.symm
  · intro z hz w hw
    rw [← hsumX z hz.1] at hw
    have := e.continuousLinearMapAt_symmL (R := ℂ) hz.2 w
    rw [hw, map_zero] at this
    exact this.symm
end pkg

section test
lemma kk_bound {n : ℕ} {a₁ d Q ε : ℝ} (ha : 0 < a₁) (hd : 0 < d) (hQ : a₁ * d ^ 2 ≤ Q) :
    (Q + ε ^ 2) ^ (-(n:ℝ)/2) * d ≤ a₁ ^ (-(n:ℝ)/2) * d ^ (1 - (n:ℤ)) ∧
    (Q + ε ^ 2) ^ (-(n:ℝ)/2 - 1) * d ^ 3 ≤ a₁ ^ (-(n:ℝ)/2 - 1) * d ^ (1 - (n:ℤ)) := by
  have hn : (0:ℝ) ≤ n := by positivity
  have h0 : 0 < a₁ * d ^ 2 := by positivity
  have h1 : a₁ * d ^ 2 ≤ Q + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hz : d ^ (1 - (n:ℤ)) = d ^ (1 - (n:ℝ)) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have h2 : ∀ s : ℝ, (a₁ * d ^ 2) ^ s = a₁ ^ s * d ^ (2 * s) := by
    intro s
    rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le]; norm_num
  constructor
  · calc (Q + ε ^ 2) ^ (-(n:ℝ)/2) * d ≤ (a₁ * d ^ 2) ^ (-(n:ℝ)/2) * d := by
          gcongr ?_ * _
          exact Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith)
      _ = a₁ ^ (-(n:ℝ)/2) * (d ^ (2 * (-(n:ℝ)/2)) * d ^ (1:ℝ)) := by rw [h2, Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hd, hz]; congr 2; ring
  · calc (Q + ε ^ 2) ^ (-(n:ℝ)/2 - 1) * d ^ 3 ≤ (a₁ * d ^ 2) ^ (-(n:ℝ)/2 - 1) * d ^ 3 := by
          gcongr ?_ * _
          exact Real.rpow_le_rpow_of_nonpos h0 h1 (by linarith)
      _ = a₁ ^ (-(n:ℝ)/2 - 1) * (d ^ (2 * (-(n:ℝ)/2 - 1)) * d ^ (3:ℝ)) := by
          rw [h2, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = _ := by rw [← Real.rpow_add hd, hz]; congr 2; ring

variable {n : ℕ} {M : Type} [MetricSpace M] [CompactSpace M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M]
      {r : ℕ} {V : M → Type} [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
      {h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ}
      {cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p}
      {c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p)}
      {D : (∀ p : M, V p) → (∀ p : M, V p)}

/-- a real function whose symbol is a smooth family -/
lemma symb_smooth (hD : IsDiracOperator n r M V h cov c D) {f : M → ℝ} {t : ∀ p : M, V p}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) f) (ht : IsSmoothSec n r M V t) :
    ∃ t' : ∀ p : M, V p, IsSmoothSec n r M V t' ∧
      ∀ z (e : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) z)),
        t' z = ∑ i, ((dR f z (e i) : ℝ) : ℂ) • c z (e i) (t z) := by
  have hDs := hD.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun q => D (fun q => ((f q : ℝ) : ℂ) • t q) q + (-1:ℂ) • (((f q : ℝ) : ℂ) • D t q), ?_, ?_⟩
  · exact sec_add (hDs _ (sec_rsmul hf ht)) (sec_csmul contMDiff_const (sec_rsmul hf (hDs _ ht)))
  · intro z e
    simp only [D_rsmul hD hf ht z e]
    module

set_option maxHeartbeats 2000000 in
lemma testfn (hh : IsSmoothHermitian n r M V h) (hD : IsDiracOperator n r M V h cov c D) (a : ℂ) (p₀ : M) :
    ∃ C a₁ a₂ : ℝ, 0 < C ∧ 0 < a₁ ∧ 0 < a₂ ∧ ∀ᶠ p in 𝓝 p₀, ∀ u : V p,
      ∃ (Q : M → ℝ) (σ : ∀ z : M, V z), Continuous Q ∧ (∀ z, 0 ≤ Q z) ∧ (∀ z, Q z ≤ a₂ * dist z p ^ 2) ∧
        IsSmoothSec n r M V σ ∧ σ p = u ∧ (∀ z, hnorm h z (σ z) ≤ C * hnorm h p u) ∧
        (∀ z, σ z ≠ 0 → a₁ * dist z p ^ 2 ≤ Q z) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ φ : ∀ z : M, V z, IsSmoothSec n r M V φ ∧
          (∀ z, z ≠ p → hnorm h z (φ z) ≤ C * hnorm h p u * dist z p ^ (1 - (n:ℤ))) ∧
          (∀ z, z ≠ p → hnorm h z (D φ z - starRingEnd ℂ a • φ z + (((n * kap n ε (Q z) : ℝ)) : ℂ) • σ z) ≤
            C * hnorm h p u * dist z p ^ (1 - (n:ℤ))) := by
  obtain ⟨y, X, U₁, K', hy, hX, hU₁, hp₁, hK', hdual1, hdual2, hrev, -⟩ := pkgT (n := n) p₀
  obtain ⟨s, U₂, hs, hU₂, hp₂, -, -, hcoord, hli⟩ := pkgV (n := n) (r := r) (V := V) p₀
  have hUn : U₁ ∩ U₂ ∈ 𝓝 p₀ := (hU₁.inter hU₂).mem_nhds ⟨hp₁, hp₂⟩
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p₀).mem_iff.1 hUn
  have hχs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) χ := χ.contMDiff
  have hyj : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (fun w => y w j) := fun j =>
    (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff.contMDiff.comp hy
  have hDs := hD.2.2.2.2.2.2.2.2.2.2.1
  have hcs := hD.2.2.2.2.2.2.1
  have hcl := hD.2.2.2.2.2.2.2.2.1
  -- metric coefficients
  have hg : ∀ j l, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (fun z => (inner ℝ (X j z) (X l z) : ℝ)) :=
    fun j l => ContMDiff.inner_bundle (hX j) (hX l)
  haveI : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by simp)
  obtain ⟨Ly, hLy⟩ := lip_of_contMDiff (I := 𝓡 n) (hy.of_le (by simp))
  choose Lg hLg using fun j l => lip_of_contMDiff (I := 𝓡 n) ((hg j l).of_le (by simp))
  obtain ⟨L, hL, hL1, hL2⟩ : ∃ L : ℝ, 0 < L ∧ (∀ z p j, |y z j - y p j| ≤ L * dist z p) ∧
      (∀ z p j l, |(inner ℝ (X j p) (X l p) : ℝ) - inner ℝ (X j z) (X l z)| ≤ L * dist z p) := by
    refine ⟨1 + Ly + ∑ j, ∑ l, (Lg j l : ℝ), by positivity, fun z p j => ?_, fun z p j l => ?_⟩
    · have h1 : |y z j - y p j| ≤ dist (y z) (y p) := by
        rw [dist_eq_norm]; exact PiLp.norm_apply_le (y z - y p) j
      refine (h1.trans (hLy.dist_le_mul z p)).trans ?_
      gcongr
      have : (0:ℝ) ≤ ∑ j, ∑ l, (Lg j l : ℝ) := by positivity
      linarith
    · have h1 := (hLg j l).dist_le_mul p z
      rw [Real.dist_eq, dist_comm] at h1
      refine h1.trans ?_
      gcongr
      have h2 : (Lg j l : ℝ) ≤ ∑ l, (Lg j l : ℝ) :=
        Finset.single_le_sum (f := fun l => (Lg j l : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ l)
      have h3 : ∑ l, (Lg j l : ℝ) ≤ ∑ j, ∑ l, (Lg j l : ℝ) :=
        Finset.single_le_sum (f := fun j => ∑ l, (Lg j l : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
      have : (0:ℝ) ≤ Ly := by positivity
      linarith
  obtain ⟨G₀, hG₀, hG₀b⟩ : ∃ G₀ : ℝ, 0 < G₀ ∧ ∀ p j l, |(inner ℝ (X j p) (X l p) : ℝ)| ≤ G₀ := by
    have : ∀ j l, ∃ B, ∀ p, |(inner ℝ (X j p) (X l p) : ℝ)| ≤ B := by
      intro j l
      obtain ⟨B, hB⟩ := (isCompact_univ.image ((hg j l).continuous.abs)).bddAbove
      exact ⟨B, fun p => hB ⟨p, mem_univ p, rfl⟩⟩
    choose B hB using this
    refine ⟨1 + ∑ j, ∑ l, |B j l|, by positivity, fun p j l => ?_⟩
    have h2 : |B j l| ≤ ∑ l, |B j l| :=
      Finset.single_le_sum (f := fun l => |B j l|) (fun _ _ => by positivity) (Finset.mem_univ l)
    have h3 : ∑ l, |B j l| ≤ ∑ j, ∑ l, |B j l| :=
      Finset.single_le_sum (f := fun j => ∑ l, |B j l|) (fun _ _ => by positivity) (Finset.mem_univ j)
    have := (hB j l p).trans (le_abs_self _)
    linarith
  obtain ⟨Cy, hCy, hCyb⟩ := mfderiv_bound' (I := 𝓡 n) (hy.of_le (by simp))
  -- section families
  have hcX : ∀ j k, IsSmoothSec n r M V (fun p => c p (X j p) (s k p)) := fun j k => hcs _ _ (hX j) (hs k)
  choose τ hτs hτ using fun j k => symb_smooth hD hχs (hcX j k)
  choose S hSs hS using fun (lj : Fin n × Fin n) k => symb_smooth hD (hyj lj.1) (hcX lj.2 k)
  obtain ⟨B0, hB0, hb0⟩ := fam_bdd hh (Finset.univ : Finset Unit) (s := fun _ k => s k) (fun _ k => hs k)
  obtain ⟨B1, hB1, hb1⟩ := fam_bdd hh (Finset.univ : Finset (Fin n)) (s := fun j k p => c p (X j p) (s k p)) hcX
  obtain ⟨B2, hB2, hb2⟩ := fam_bdd hh (Finset.univ : Finset (Fin n))
    (s := fun j k => D (fun p => c p (X j p) (s k p))) (fun j k => hDs _ (hcX j k))
  obtain ⟨B3, hB3, hb3⟩ := fam_bdd hh (Finset.univ : Finset (Fin n)) (s := τ) hτs
  obtain ⟨B4, hB4, hb4⟩ := fam_bdd hh (Finset.univ : Finset (Fin n × Fin n)) (s := S) hSs
  obtain ⟨Bc, hBc, hbc⟩ := coord_bdd hh hs p₀ (hli p₀ hp₂)
  set a₁ : ℝ := 1 / (K' * Cy) ^ 2 with ha₁
  have hK'r : (0:ℝ) < K' := by exact_mod_cast hK'
  have ha₁0 : 0 < a₁ := by positivity
  set a₂ : ℝ := (n:ℝ) * n * (G₀ * L * L) + 1 with ha₂
  have ha₂0 : 0 < a₂ := by positivity
  set k₁ : ℝ := a₁ ^ (-(n:ℝ)/2) with hk₁
  set k₂ : ℝ := a₁ ^ (-(n:ℝ)/2 - 1) with hk₂
  have hk₁0 : 0 < k₁ := by positivity
  have hk₂0 : 0 < k₂ := by positivity
  set Cf : ℝ := n * (L * k₁ * B1 * Bc) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set Ce : ℝ := n * (L * k₁ * B3 * Bc) + n * n * n * (n * L ^ 3 * k₂ * B4 * Bc) + n * n * (n * L ^ 3 * k₂) * (B0 * Bc)
    + n * (L * k₁ * B2 * Bc) + ‖a‖ * Cf with hCe
  have hCe0 : 0 ≤ Ce := by positivity
  refine ⟨1 + B0 * Bc + Cf + Ce, a₁, a₂, by positivity, ha₁0, ha₂0, ?_⟩
  filter_upwards [hbc, χ.eventuallyEq_one, hUn] with p hbcp hχp hpU u
  have hχp : χ p = 1 := hχp
  set w : Fib r := ((trivializationAt (Fib r) V p₀) ⟨p, u⟩).2 with hw
  have hu : u = ∑ k, w k • s k p := hcoord p hpU.2 u
  have hwn : ‖w‖ ≤ Bc * hnorm h p u := by
    have := hbcp w
    rwa [← hu] at this
  have hu0 : 0 ≤ hnorm h p u := hnorm_nonneg _ _
  set N := hnorm h p u with hN
  set st : ∀ z : M, V z := fun z => ∑ k, w k • s k z with hst
  have hsts : IsSmoothSec n r M V st := sec_sum _ fun k => sec_csmul contMDiff_const (hs k)
  set A : Fin n → Fin n → ℝ := fun j l => inner ℝ (X j p) (X l p) with hA
  set Q : M → ℝ := fun z => ∑ m, ∑ l, A m l * (y z m - y p m) * (y z l - y p l) with hQ
  have hQs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) Q := by
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc n => ∑ m, ∑ l, A m l * (x m - y p m) * (x l - y p l)) := by
      fun_prop
    exact h1.contMDiff.comp hy
  have hQY : ∀ z, Q z = ‖∑ j, (y z - y p) j • X j p‖ ^ 2 := by
    intro z
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_smul_left, inner_smul_right]; simp [hA]; ring
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => by rw [hQY]; positivity
  have hQ2 : ∀ z, Q z ≤ a₂ * dist z p ^ 2 := by
    intro z
    calc Q z ≤ ∑ m : Fin n, ∑ l : Fin n, G₀ * (L * dist z p) * (L * dist z p) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun l _ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          have := hG₀b p m l; have := hL1 z p m; have := hL1 z p l
          gcongr
      _ = (n:ℝ) * n * (G₀ * L * L) * dist z p ^ 2 := by simp; ring
      _ ≤ _ := by gcongr; linarith
  have hQ1 : ∀ z ∈ U₁, a₁ * dist z p ^ 2 ≤ Q z := by
    intro z hz
    have h1 : dist z p ≤ K' * ‖y z - y p‖ := by
      have := hrev z hz p hpU.1
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity), dist_eq_norm (y z)] at this
      exact this
    have h2 : ‖y z - y p‖ ≤ Cy * ‖∑ j, (y z - y p) j • X j p‖ := by
      have h3 := hCyb p (∑ j, (y z - y p) j • X j p)
      have h4 : (id (α := Euc n) (mfderiv (𝓡 n) 𝓘(ℝ, Euc n) y p (∑ j, (y z - y p) j • X j p))) = y z - y p := by
        ext j
        rw [← dR_coord ((hy.mdifferentiable (by simp)) p)]
        exact hdual2 p hpU.1 _ j
      rwa [h4] at h3
    rw [hQY, ha₁, one_div, inv_mul_le_iff₀ (by positivity), ← mul_pow]
    have h5 : dist z p ≤ K' * Cy * ‖∑ j, (y z - y p) j • X j p‖ := by
      calc _ ≤ _ := h1
        _ ≤ K' * (Cy * ‖∑ j, (y z - y p) j • X j p‖) := by gcongr
        _ = _ := by ring
    gcongr
  have hχ01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => ⟨χ.nonneg, χ.le_one⟩
  have hχ0 : ∀ z, z ∉ U₁ ∩ U₂ → χ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hχU h)
  refine ⟨Q, fun z => ((χ z : ℝ) : ℂ) • st z, hQs.continuous, hQ0, hQ2, sec_rsmul hχs hsts, ?_, ?_, ?_, ?_⟩
  · simp only [hχp, hst]; rw [← hu]; simp
  · intro z
    rw [(hnorm_facts hh z).2.2.1, Complex.norm_real, Real.norm_of_nonneg (hχ01 z).1]
    have h1 := hb0 () (Finset.mem_univ _) z w
    have h2 := hnorm_nonneg (h := h) z (st z)
    calc χ z * hnorm h z (st z) ≤ 1 * (B0 * ‖w‖) := by have := (hχ01 z).2; gcongr
      _ ≤ 1 * (B0 * (Bc * N)) := by gcongr
      _ = B0 * Bc * N := by ring
      _ ≤ _ := by gcongr; linarith
  · intro z hz
    apply hQ1
    by_contra hzU
    apply hz
    simp only [hχ0 z (fun h => hzU h.1)]; simp
  intro ε hε hε1
  have hQε : ∀ z, 0 < Q z + ε ^ 2 := fun z => by have := hQ0 z; positivity
  set kk : ℝ → ℝ := fun q => (q + ε ^ 2) ^ (-(n:ℝ)/2) with hkk
  set f : Fin n → M → ℝ := fun j z => χ z * (y z j - y p j) * kk (Q z) with hf
  have hfs : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (f j) := by
    intro j
    have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞) (fun z => kk (Q z)) := by
      intro z
      have h2 : ContDiffAt ℝ (∞ : WithTop ℕ∞) kk (Q z) :=
        (contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (hQε z).ne'
      exact h2.contMDiffAt.comp z (hQs z)
    exact (hχs.mul ((hyj j).sub contMDiff_const)).mul h1
  set cs : Fin n → ∀ z : M, V z := fun j z => c z (X j z) (st z) with hcs'
  have hcss : ∀ j, IsSmoothSec n r M V (cs j) := fun j => hcs _ _ (hX j) hsts
  have hcslin : ∀ j, cs j = fun z => ∑ k, w k • c z (X j z) (s k z) := by
    intro j; funext z; simp only [hcs', hst, map_sum, map_smul]
  have hDcs : ∀ j z, D (cs j) z = ∑ k, w k • D (fun p => c p (X j p) (s k p)) z := by
    intro j z
    rw [hcslin, D_sum hD _ (fun k => sec_csmul contMDiff_const (hcX j k))]
    exact Finset.sum_congr rfl fun k _ => D_const hD (w k) (hcX j k) z
  set φ : ∀ z : M, V z := fun z => ∑ j, ((f j z : ℝ) : ℂ) • cs j z with hφ
  have hφs : IsSmoothSec n r M V φ := sec_sum _ fun j => sec_rsmul (hfs j) (hcss j)
  -- size of the coefficients
  have hfb : ∀ z, z ≠ p → ∀ j, |f j z| ≤ L * k₁ * dist z p ^ (1 - (n:ℤ)) := by
    intro z hz j
    have hd : 0 < dist z p := dist_pos.2 hz
    by_cases hzU : z ∈ U₁ ∩ U₂
    · have h1 := (kk_bound (n := n) (ε := ε) ha₁0 hd (hQ1 z hzU.1)).1
      have h2 : 0 ≤ kk (Q z) := Real.rpow_nonneg (hQε z).le _
      simp only [hf]
      rw [abs_mul, abs_mul, abs_of_nonneg (hχ01 z).1, abs_of_nonneg h2]
      calc χ z * |y z j - y p j| * kk (Q z) ≤ 1 * (L * dist z p) * kk (Q z) := by
            have := (hχ01 z).2; have := hL1 z p j; gcongr
        _ = L * (kk (Q z) * dist z p) := by ring
        _ ≤ L * (k₁ * dist z p ^ (1 - (n:ℤ))) := by gcongr
        _ = _ := by ring
    · simp only [hf, hχ0 z hzU]; simp; positivity
  have hφb : ∀ z, z ≠ p → hnorm h z (φ z) ≤ Cf * N * dist z p ^ (1 - (n:ℤ)) := by
    intro z hz
    have hP : 0 ≤ dist z p ^ (1 - (n:ℤ)) := by positivity
    calc hnorm h z (φ z) ≤ ∑ j, hnorm h z (((f j z : ℝ) : ℂ) • cs j z) := hnorm_sum_le hh z _ _
      _ ≤ ∑ j : Fin n, L * k₁ * dist z p ^ (1 - (n:ℤ)) * (B1 * (Bc * N)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [(hnorm_facts hh z).2.2.1, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hfb z hz j
          have h2 : hnorm h z (cs j z) ≤ B1 * ‖w‖ := by
            rw [hcslin]; exact hb1 j (Finset.mem_univ _) z w
          have h3 := hnorm_nonneg (h := h) z (cs j z)
          calc _ ≤ L * k₁ * dist z p ^ (1 - (n:ℤ)) * (B1 * ‖w‖) := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by simp [hCf]; ring
  refine ⟨φ, hφs, fun z hz => ?_, fun z hz => ?_⟩
  · refine (hφb z hz).trans ?_
    gcongr
    have : 0 ≤ B0 * Bc := by positivity
    linarith
  have hd : 0 < dist z p := dist_pos.2 hz
  have hP : 0 ≤ dist z p ^ (1 - (n:ℤ)) := by positivity
  set P := dist z p ^ (1 - (n:ℤ)) with hPdef
  obtain ⟨e⟩ := exists_onb (n := n) z
  have hDφ : D φ z = ∑ j, ((f j z : ℝ) : ℂ) • D (cs j) z +
      ∑ j, ∑ i, ((dR (f j) z (e i) : ℝ) : ℂ) • c z (e i) (cs j z) := by
    rw [hφ, D_sum hD _ (fun j => sec_rsmul (hfs j) (hcss j)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => D_rsmul hD (hfs j) (hcss j) z e
  by_cases hzt : z ∈ tsupport χ
  swap
  · have h1 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzt
    have h2 : ∀ j, f j z = 0 := fun j => by simp only [hf, h1]; ring
    have h3 : ∀ (j : Fin n) (v : TangentSpace (𝓡 n) z), dR (f j) z v = 0 := by
      intro j v
      have h4 : f j =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hzt] with x hx
        simp only [hf, image_eq_zero_of_notMem_tsupport hx]; ring
      have h5 : dR (n := n) (f j) z = 0 := by
        unfold dR; rw [h4.mfderiv_eq, mfderiv_const]; rfl
      rw [h5]; rfl
    have h4 : D φ z - starRingEnd ℂ a • φ z + (((n * kap n ε (Q z) : ℝ)) : ℂ) • (((χ z : ℝ) : ℂ) • st z) = 0 := by
      rw [hDφ]; simp only [hφ, h1, h2, h3]; simp
    rw [h4, hnorm_zero' hh]; positivity
  have hzU := hχU hzt
  have hkkb := kk_bound (n := n) (ε := ε) ha₁0 hd (hQ1 z hzU.1)
  set k : ℝ := kk (Q z) with hk
  set k3 : ℝ := (Q z + ε ^ 2) ^ (-(n:ℝ)/2 - 1) with hk3
  have hk0 : 0 ≤ k := Real.rpow_nonneg (hQε z).le _
  have hk30 : 0 ≤ k3 := Real.rpow_nonneg (hQε z).le _
  set k' : ℝ := -(n:ℝ)/2 * k3 with hk'
  have hder : HasDerivAt kk k' (Q z) := by
    have h1 : HasDerivAt (fun q : ℝ => q + ε ^ 2) 1 (Q z) := (hasDerivAt_id _).add_const _
    have h2 := h1.rpow_const (p := -(n:ℝ)/2) (Or.inl (hQε z).ne')
    convert h2 using 1
    simp only [hk', hk3]; ring
  have hdf : ∀ (j : Fin n) (v : TangentSpace (𝓡 n) z), dR (f j) z v = k * (y z j - y p j) * dR χ z v + χ z * k * dR (fun w => y w j) z v +
      χ z * (y z j - y p j) * (k' * (2 * ∑ m, ∑ l, A m l * (y z m - y p m) * dR (fun w => y w l) z v)) := by
    intro j v
    exact dR_coef (y := fun j w => y w j) ((hχs.mdifferentiable (by simp)) z)
      (fun j => ((hyj j).mdifferentiable (by simp)) z) (fun j => y p j) A
      (fun i j => real_inner_comm _ _) kk k' hder j (((hfs j).mdifferentiable (by simp)) z) v
  have hct := cliff_total (c z) (hcl z) e (fun j => dR (fun w => y w j) z) (fun j => X j z) (hdual1 z hzU.1) (st z)
    (dR χ z) A (fun j => y z j - y p j) k k' (χ z) (fun j => dR (f j) z) hdf
  have hQsum : ∑ j, ∑ m, A j m * (y z j - y p j) * (y z m - y p m) = Q z := rfl
  have hkap : χ z * (-(n:ℝ) * k - 2 * k' * Q z) + n * kap n ε (Q z) * χ z = 0 := by
    have h1 : k = k3 * (Q z + ε ^ 2) := by
      rw [hk, hkk, hk3]
      simp only
      rw [← Real.rpow_add_one (hQε z).ne']; congr 1; ring
    rw [h1, hk']; unfold kap; rw [← hk3]; ring
  have hSlin : ∀ l j, ∑ i, ((dR (fun w => y w l) z (e i) : ℝ) : ℂ) • c z (e i) (c z (X j z) (st z)) =
      ∑ k, w k • S (l, j) k z := by
    intro l j
    simp only [hS _ _ z e, hst, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  have hτlin : ∀ j, ∑ i, ((dR χ z (e i) : ℝ) : ℂ) • c z (e i) (c z (X j z) (st z)) =
      ∑ k, w k • τ j k z := by
    intro j
    simp only [hτ _ _ z e, hst, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  rw [hQsum] at hct
  simp only [hSlin, hτlin] at hct
  set E1 : V z := ∑ j, ((k * (y z j - y p j) : ℝ) : ℂ) • ∑ k, w k • τ j k z with hE1
  set E2 : V z := ∑ j, ∑ m, ∑ l, ((2 * χ z * k' * ((y z j - y p j) * (y z m - y p m) *
    (A m l - inner ℝ (X m z) (X l z))) : ℝ) : ℂ) • ∑ k, w k • S (l, j) k z with hE2
  set E3 : V z := ((2 * χ z * k' * ∑ j, ∑ m, (A j m - inner ℝ (X j z) (X m z)) * (y z j - y p j) * (y z m - y p m) : ℝ) : ℂ) • st z with hE3
  set E4 : V z := ∑ j, ((f j z : ℝ) : ℂ) • D (cs j) z with hE4
  have htotal : D φ z - starRingEnd ℂ a • φ z + (((n * kap n ε (Q z) : ℝ)) : ℂ) • (((χ z : ℝ) : ℂ) • st z) =
      (E1 + E2 + E3 + E4) + (-(starRingEnd ℂ a)) • φ z := by
    rw [hDφ]
    have h1 : ∑ j, ∑ i, ((dR (f j) z (e i) : ℝ) : ℂ) • c z (e i) (cs j z) =
        ((χ z * (-(n:ℝ) * k - 2 * k' * Q z) : ℝ) : ℂ) • st z + (E1 + E2 + E3) := hct
    rw [h1]
    have h2 : ((χ z * (-(n:ℝ) * k - 2 * k' * Q z) : ℝ) : ℂ) • st z +
        (((n * kap n ε (Q z) : ℝ)) : ℂ) • (((χ z : ℝ) : ℂ) • st z) = 0 := by
      rw [smul_smul, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hkap]; simp
    calc _ = (((χ z * (-(n:ℝ) * k - 2 * k' * Q z) : ℝ) : ℂ) • st z +
        (((n * kap n ε (Q z) : ℝ)) : ℂ) • (((χ z : ℝ) : ℂ) • st z)) +
          ((E1 + E2 + E3 + E4) + (-(starRingEnd ℂ a)) • φ z) := by module
      _ = _ := by rw [h2, zero_add]
  have hx := fun j => hL1 z p j
  have hAg := fun j l => hL2 z p j l
  have hχ1 := hχ01 z
  have hk'abs : |k'| = (n:ℝ)/2 * k3 := by
    rw [hk', abs_mul, abs_of_nonneg hk30]; congr 1
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  have hb1' : ∀ j, |k * (y z j - y p j)| ≤ L * k₁ * P := by
    intro j
    rw [abs_mul, abs_of_nonneg hk0]
    calc k * |y z j - y p j| ≤ k * (L * dist z p) := by gcongr; exact hx j
      _ = L * (k * dist z p) := by ring
      _ ≤ L * (k₁ * P) := mul_le_mul_of_nonneg_left hkkb.1 hL.le
      _ = _ := by ring
  have hb2' : ∀ j m l l', |(y z j - y p j) * (y z m - y p m) * (A l l' - inner ℝ (X l z) (X l' z))| ≤
      L ^ 3 * dist z p ^ 3 := by
    intro j m l l'
    rw [abs_mul, abs_mul]
    calc _ ≤ (L * dist z p) * (L * dist z p) * (L * dist z p) := by
          have := hx j; have := hx m; have := hAg l l'
          gcongr
      _ = _ := by ring
  have hb3' : ∀ x : ℝ, |x| ≤ L ^ 3 * dist z p ^ 3 → |2 * χ z * k' * x| ≤ n * L ^ 3 * k₂ * P := by
    intro x hx
    rw [abs_mul, abs_mul, abs_mul, hk'abs, abs_of_nonneg hχ1.1, abs_two]
    calc 2 * χ z * ((n:ℝ)/2 * k3) * |x| ≤ 2 * 1 * ((n:ℝ)/2 * k3) * (L ^ 3 * dist z p ^ 3) := by
          have := hχ1.2; gcongr
      _ = n * L ^ 3 * (k3 * dist z p ^ 3) := by ring
      _ ≤ n * L ^ 3 * (k₂ * P) := mul_le_mul_of_nonneg_left hkkb.2 (by positivity)
      _ = _ := by ring
  have hsm : ∀ (x : ℝ) (v : V z) (X' B' : ℝ), |x| ≤ X' → hnorm h z v ≤ B' * ‖w‖ → 0 ≤ X' → 0 ≤ B' →
      hnorm h z (((x : ℝ) : ℂ) • v) ≤ X' * (B' * (Bc * N)) := by
    intro x v X' B' h1 h2 h3 h4
    rw [(hnorm_facts hh z).2.2.1, Complex.norm_real, Real.norm_eq_abs]
    have := hnorm_nonneg (h := h) z v
    calc |x| * hnorm h z v ≤ X' * (B' * ‖w‖) := by gcongr
      _ ≤ _ := by gcongr
  have n1 : hnorm h z E1 ≤ n * (L * k₁ * B3 * Bc) * N * P := by
    calc hnorm h z E1 ≤ ∑ j : Fin n, L * k₁ * P * (B3 * (Bc * N)) := by
          refine (hnorm_sum_le hh z _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact hsm _ _ _ _ (hb1' j) (hb3 j (Finset.mem_univ _) z w) (by positivity) hB3.le
      _ = _ := by simp; ring
  have n2 : hnorm h z E2 ≤ n * n * n * (n * L ^ 3 * k₂ * B4 * Bc) * N * P := by
    calc hnorm h z E2 ≤ ∑ j : Fin n, ∑ m : Fin n, ∑ l : Fin n, n * L ^ 3 * k₂ * P * (B4 * (Bc * N)) := by
          refine (hnorm_sum_le hh z _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (hnorm_sum_le hh z _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          refine (hnorm_sum_le hh z _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          exact hsm _ _ _ _ (hb3' _ (hb2' j m m l)) (hb4 (l, j) (Finset.mem_univ _) z w) (by positivity) hB4.le
      _ = _ := by simp; ring
  have n3 : hnorm h z E3 ≤ n * n * (n * L ^ 3 * k₂) * (B0 * Bc) * N * P := by
    have h1 : |2 * χ z * k' * ∑ j, ∑ m, (A j m - inner ℝ (X j z) (X m z)) * (y z j - y p j) * (y z m - y p m)| ≤
        n * n * (n * L ^ 3 * k₂ * P) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ j : Fin n, ∑ m : Fin n, (n * L ^ 3 * k₂ * P) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            apply hb3'
            have := hb2' j m j m
            rwa [mul_comm, ← mul_assoc] at this
        _ = _ := by simp; ring
    refine (hsm _ _ _ _ h1 (hb0 () (Finset.mem_univ _) z w) (by positivity) hB0.le).trans (le_of_eq ?_)
    ring
  have n4 : hnorm h z E4 ≤ n * (L * k₁ * B2 * Bc) * N * P := by
    calc hnorm h z E4 ≤ ∑ j : Fin n, L * k₁ * P * (B2 * (Bc * N)) := by
          refine (hnorm_sum_le hh z _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine hsm _ _ _ _ (hfb z hz j) ?_ (by positivity) hB2.le
          rw [hDcs]; exact hb2 j (Finset.mem_univ _) z w
      _ = _ := by simp; ring
  have n5 : hnorm h z ((-(starRingEnd ℂ a)) • φ z) ≤ ‖a‖ * Cf * N * P := by
    rw [(hnorm_facts hh z).2.2.1, norm_neg, RCLike.norm_conj]
    calc ‖a‖ * hnorm h z (φ z) ≤ ‖a‖ * (Cf * N * P) := by gcongr; exact hφb z hz
      _ = _ := by ring
  have htri := (hnorm_facts hh z).1
  have hfin : hnorm h z ((E1 + E2 + E3 + E4) + (-(starRingEnd ℂ a)) • φ z) ≤ Ce * N * P := by
    have t1 := htri (E1 + E2 + E3 + E4) ((-(starRingEnd ℂ a)) • φ z)
    have t2 := htri (E1 + E2 + E3) E4
    have t3 := htri (E1 + E2) E3
    have t4 := htri E1 E2
    have : Ce * N * P = n * (L * k₁ * B3 * Bc) * N * P + n * n * n * (n * L ^ 3 * k₂ * B4 * Bc) * N * P +
      n * n * (n * L ^ 3 * k₂) * (B0 * Bc) * N * P + n * (L * k₁ * B2 * Bc) * N * P + ‖a‖ * Cf * N * P := by
      rw [hCe]; ring
    rw [this]
    linarith
  rw [htotal]
  refine hfin.trans ?_
  gcongr
  have : 0 ≤ B0 * Bc := by positivity
  linarith
end test

section final
lemma compact_unif {X : Type*} [TopologicalSpace X] [CompactSpace X] (P : X → ℝ → Prop)
    (mono : ∀ x a b, a ≤ b → P x a → P x b) (loc : ∀ x, ∃ C, ∀ᶠ y in 𝓝 x, P y C) :
    ∃ C, 0 < C ∧ ∀ x, P x C := by
  choose C hC using loc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => {y | P y (C x)}) hC
  refine ⟨1 + ∑ x ∈ t, |C x|, by positivity, fun y => ?_⟩
  have : y ∈ (⊤ : Set X) := trivial
  rw [← ht] at this
  simp only [mem_iUnion] at this
  obtain ⟨x, hx, hy⟩ := this
  refine mono y _ _ ?_ hy
  have h1 : |C x| ≤ ∑ x ∈ t, |C x| := Finset.single_le_sum (f := fun x => |C x|) (fun _ _ => abs_nonneg _) hx
  linarith [le_abs_self (C x)]

lemma kap_integrable {M : Type*} [MeasurableSpace M] {μ : Measure M} {n : ℕ} {Q : M → ℝ} (hQm : Measurable Q)
    (hQ0 : ∀ z, 0 ≤ Q z) {g : M → ℂ} (hg : Integrable g μ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z => ((kap n ε (Q z) : ℝ) : ℂ) * g z) μ := by
  have hs : (-(n:ℝ)/2 - 1) < 0 := by
    have : (0:ℝ) ≤ n := by positivity
    linarith
  have hkm : Measurable (fun z => kap n ε (Q z)) := by
    unfold kap
    exact ((hQm.add_const _).pow_const _).const_mul _
  refine hg.bdd_mul (c := ε ^ 2 * (ε ^ 2) ^ (-(n:ℝ)/2 - 1)) ?_ ?_
  · exact (Complex.measurable_ofReal.comp hkm).aestronglyMeasurable
  · filter_upwards with z
    rw [Complex.norm_real, Real.norm_of_nonneg (kap_nonneg (hQ0 z))]
    unfold kap
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hQ0 z]) hs.le

variable {n : ℕ} {M : Type} [MetricSpace M] [CompactSpace M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) (∞ : WithTop ℕ∞) M]
      {r : ℕ} {V : M → Type} [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℂ (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle (∞ : WithTop ℕ∞) (Fib r) V (𝓡 n)]
      {h : ∀ p : M, V p →ₗ[ℂ] V p →ₗ⋆[ℂ] ℂ}
      {D : (∀ p : M, V p) → (∀ p : M, V p)} {a : ℂ}
      {G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p}

open Classical in
/-- the Green section extended by zero -/
noncomputable def Gx {M : Type} {V : M → Type} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (G : ∀ (p q : M), p ≠ q → V q →ₗ[ℂ] V p) (q : M) (ψ : V q) (p : M) : V p :=
  if hpq : p ≠ q then G p q hpq ψ else 0

lemma Gx_ne {p q : M} (hpq : p ≠ q) (ψ : V q) : Gx G q ψ p = G p q hpq ψ := by
  unfold Gx; rw [dif_pos hpq]

lemma G_loc (hG : IsGreenFunction n r M V h D a G) {p₁ q₁ : M} (hne : p₁ ≠ q₁) (w : Fib r) :
    ContinuousAt (fun x : M × M => ((trivializationAt (Fib r) V p₁)
      ⟨x.1, Gx G x.2 ((trivializationAt (Fib r) V q₁).symmL ℂ x.2 w) x.1⟩).2) (p₁, q₁) := by
  have h1 := (hG.1 p₁ q₁ hne w).continuousOn
  have h2 : {x : M × M | x.1 ≠ x.2 ∧ x.1 ∈ (trivializationAt (Fib r) V p₁).baseSet ∧
        x.2 ∈ (trivializationAt (Fib r) V q₁).baseSet} ∈ 𝓝 (p₁, q₁) := by
    refine IsOpen.mem_nhds ?_ ⟨hne, mem_baseSet_trivializationAt _ _ _, mem_baseSet_trivializationAt _ _ _⟩
    refine (isOpen_ne_fun continuous_fst continuous_snd).inter (IsOpen.inter ?_ ?_)
    · exact (trivializationAt (Fib r) V p₁).open_baseSet.preimage continuous_fst
    · exact (trivializationAt (Fib r) V q₁).open_baseSet.preimage continuous_snd
  refine (h1.continuousAt h2).congr ?_
  filter_upwards [h2] with x hx
  rw [dif_pos hx.1, Gx_ne hx.1]

lemma cont_pair (hh : IsSmoothHermitian n r M V h) {z₀ : M} {γ : ∀ z : M, V z}
    (hγ : ContinuousAt (fun z => ((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2) z₀) :
    (∀ Φ : ∀ z : M, V z, IsSmoothSec n r M V Φ → ContinuousAt (fun z => h z (γ z) (Φ z)) z₀) ∧
    ContinuousAt (fun z => hnorm h z (γ z)) z₀ := by
  obtain ⟨s, U, hs, hU, hzU, -, -, hco, -⟩ := pkgV (n := n) (r := r) (V := V) z₀
  have hc : ∀ k, ContinuousAt (fun z => ((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2 k) z₀ := fun k =>
    (PiLp.continuous_apply 2 _ k).continuousAt.comp hγ
  have h1 : ∀ Φ : ∀ z : M, V z, IsSmoothSec n r M V Φ → ContinuousAt (fun z => h z (γ z) (Φ z)) z₀ := by
    intro Φ hΦ
    have h2 : ContinuousAt (fun z => ∑ k, ((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2 k * h z (s k z) (Φ z)) z₀ := by
      refine tendsto_finsetSum _ fun k _ => ?_
      exact (hc k).mul (hh.2.2.2 _ _ (hs k) hΦ).continuous.continuousAt
    refine h2.congr ?_
    filter_upwards [hU.mem_nhds hzU] with z hz
    conv_rhs => rw [hco z hz (γ z)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨h1, ?_⟩
  have h2 : ContinuousAt (fun z => ∑ k, starRingEnd ℂ (((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2 k) * h z (γ z) (s k z)) z₀ := by
    refine tendsto_finsetSum _ fun k _ => ?_
    exact (Complex.continuous_conj.continuousAt.comp (hc k)).mul (h1 _ (hs k))
  have h3 : ContinuousAt (fun z => Real.sqrt (∑ k, starRingEnd ℂ (((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2 k) * h z (γ z) (s k z)).re) z₀ :=
    Real.continuous_sqrt.continuousAt.comp (Complex.continuous_re.continuousAt.comp h2)
  refine h3.congr ?_
  filter_upwards [hU.mem_nhds hzU] with z hz
  unfold hnorm
  congr 2
  have h4 : h z (γ z) (γ z) = h z (γ z) (∑ k, ((trivializationAt (Fib r) V z₀) ⟨z, γ z⟩).2 k • s k z) := by
    rw [← hco z hz (γ z)]
  rw [h4]
  simp only [map_sum, LinearMap.map_smulₛₗ, smul_eq_mul]

lemma G_cont (hh : IsSmoothHermitian n r M V h) (hG : IsGreenFunction n r M V h D a G) (q : M) (ψ : V q)
    {z₀ : M} (hz : z₀ ≠ q) :
    (∀ Φ : ∀ z : M, V z, IsSmoothSec n r M V Φ → ContinuousAt (fun z => h z (Gx G q ψ z) (Φ z)) z₀) ∧
    ContinuousAt (fun z => hnorm h z (Gx G q ψ z)) z₀ := by
  apply cont_pair hh
  set e' := trivializationAt (Fib r) V q with he'
  have hq : q ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ _
  have h1 := G_loc hG hz (e' ⟨q, ψ⟩).2
  have h2 : e'.symmL ℂ q (e' ⟨q, ψ⟩).2 = ψ := by
    have := e'.symmL_continuousLinearMapAt (R := ℂ) hq ψ
    rw [e'.continuousLinearMapAt_apply_of_mem (R := ℂ) hq] at this
    exact this
  have h3 : ContinuousAt (fun z : M => (z, q)) z₀ := (Continuous.prodMk_left q).continuousAt
  have h4 := ContinuousAt.comp (f := fun z : M => (z, q)) (x := z₀) h1 h3
  refine h4.congr (Filter.Eventually.of_forall fun z => ?_)
  show ((trivializationAt (Fib r) V z₀) ⟨z, Gx G q (e'.symmL ℂ q (e' ⟨q, ψ⟩).2) z⟩).2 = _
  rw [h2]

lemma G_unif (hh : IsSmoothHermitian n r M V h) (hG : IsGreenFunction n r M V h D a G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : M × M, δ ≤ dist x.1 x.2 → ∀ ψ : V x.2,
      hnorm h x.1 (Gx G x.2 ψ x.1) ≤ K * hnorm h x.2 ψ := by
  apply compact_unif (fun (x : M × M) K => δ ≤ dist x.1 x.2 → ∀ ψ : V x.2,
      hnorm h x.1 (Gx G x.2 ψ x.1) ≤ K * hnorm h x.2 ψ)
  · intro x a b hab h1 h2 ψ
    refine (h1 h2 ψ).trans ?_
    have := hnorm_nonneg (h := h) x.2 ψ
    gcongr
  rintro ⟨p₁, q₁⟩
  by_cases hne : p₁ = q₁
  · refine ⟨0, ?_⟩
    have h1 : ContinuousAt (fun x : M × M => dist x.1 x.2) (p₁, q₁) := continuous_dist.continuousAt
    have h2 : dist p₁ q₁ < δ := by rw [hne, dist_self]; exact hδ
    filter_upwards [h1.eventually (gt_mem_nhds h2)] with x hx h3
    exact absurd h3 (not_le.2 hx)
  obtain ⟨s, U, hs, hU, hpU, -, -, hco, -⟩ := pkgV (n := n) (r := r) (V := V) p₁
  obtain ⟨s', U', hs', hU', hqU', -, hsy', hco', hli'⟩ := pkgV (n := n) (r := r) (V := V) q₁
  obtain ⟨B, hB, hBb⟩ := fam_bdd hh (Finset.univ : Finset Unit) (s := fun _ k => s k) (fun _ k => hs k)
  obtain ⟨B', hB', hBb'⟩ := coord_bdd hh hs' q₁ (hli' q₁ hqU')
  set e := trivializationAt (Fib r) V p₁ with he
  set e' := trivializationAt (Fib r) V q₁ with he'
  set α : Fin r → M × M → Fib r := fun l x =>
    (e ⟨x.1, Gx G x.2 (e'.symmL ℂ x.2 (EuclideanSpace.single l (1:ℂ))) x.1⟩).2 with hα
  have hαc : ∀ l, ContinuousAt (α l) (p₁, q₁) := fun l => G_loc hG hne _
  have hαb : ∀ l, ∀ᶠ x in 𝓝 (p₁, q₁), ‖α l x‖ < ‖α l (p₁, q₁)‖ + 1 := fun l =>
    (hαc l).norm.eventually (gt_mem_nhds (by linarith))
  have h1 : ∀ᶠ x : M × M in 𝓝 (p₁, q₁), x.1 ∈ U := continuous_fst.continuousAt.eventually (hU.mem_nhds hpU)
  have h2 : ∀ᶠ x : M × M in 𝓝 (p₁, q₁), x.2 ∈ U' := continuous_snd.continuousAt.eventually (hU'.mem_nhds hqU')
  have h3 : ∀ᶠ x : M × M in 𝓝 (p₁, q₁), ∀ w : Fib r, ‖w‖ ≤ B' * hnorm h x.2 (∑ k, w k • s' k x.2) :=
    (continuous_snd.tendsto ((p₁, q₁) : M × M)).eventually
      (p := fun z => ∀ w : Fib r, ‖w‖ ≤ B' * hnorm h z (∑ k, w k • s' k z)) hBb'
  refine ⟨∑ l, B' * (B * (‖α l (p₁, q₁)‖ + 1)), ?_⟩
  filter_upwards [h1, h2, h3, eventually_all.2 hαb] with x hx1 hx2 hx3 hx4 hx5 ψ
  have hxne : x.1 ≠ x.2 := by intro h0; rw [h0, dist_self] at hx5; linarith
  set w : Fib r := (e' ⟨x.2, ψ⟩).2 with hw
  have hψ : ψ = ∑ l, w l • s' l x.2 := hco' x.2 hx2 ψ
  have hwn : ‖w‖ ≤ B' * hnorm h x.2 ψ := by
    have := hx3 w; rwa [← hψ] at this
  have hs1 : ∀ l, s' l x.2 = e'.symmL ℂ x.2 (EuclideanSpace.single l (1:ℂ)) := by
    intro l
    rw [hsy' x.2 hx2, Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hGψ : Gx G x.2 ψ x.1 = ∑ l, w l • Gx G x.2 (s' l x.2) x.1 := by
    rw [Gx_ne hxne]
    conv_lhs => rw [hψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, Gx_ne hxne]
  rw [hGψ, Finset.sum_mul]
  refine (hnorm_sum_le hh _ _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [(hnorm_facts hh _).2.2.1]
  have h5 : hnorm h x.1 (Gx G x.2 (s' l x.2) x.1) ≤ B * (‖α l (p₁, q₁)‖ + 1) := by
    rw [hco x.1 hx1 (Gx G x.2 (s' l x.2) x.1)]
    refine (hBb () (Finset.mem_univ _) x.1 _).trans ?_
    gcongr
    rw [hs1 l]
    exact (hx4 l).le
  have h6 : ‖w l‖ ≤ B' * hnorm h x.2 ψ := (PiLp.norm_apply_le w l).trans hwn
  have := hnorm_nonneg (h := h) x.1 (Gx G x.2 (s' l x.2) x.1)
  have := hnorm_nonneg (h := h) x.2 ψ
  calc _ ≤ (B' * hnorm h x.2 ψ) * (B * (‖α l (p₁, q₁)‖ + 1)) := by gcongr
    _ = _ := by ring

lemma G_meas (hh : IsSmoothHermitian n r M V h) (hG : IsGreenFunction n r M V h D a G) (q : M) (ψ : V q) :
    (∀ Φ : ∀ z : M, V z, IsSmoothSec n r M V Φ → Measurable (fun z => h z (Gx G q ψ z) (Φ z))) ∧
    Measurable (fun z => hnorm h z (Gx G q ψ z)) := by
  constructor
  · intro Φ hΦ
    exact measurable_of_continuousOn_compl_singleton q fun z hz =>
      ((G_cont hh hG q ψ hz).1 Φ hΦ).continuousWithinAt
  · exact measurable_of_continuousOn_compl_singleton q fun z hz =>
      ((G_cont hh hG q ψ hz).2).continuousWithinAt

lemma G_int (hh : IsSmoothHermitian n r M V h) (hG : IsGreenFunction n r M V h D a G) (q : M) (ψ : V q) :
    Integrable (fun z => hnorm h z (Gx G q ψ z)) (μH[(n:ℝ)] : Measure M) := by
  refine (hG.2.1 q ψ).congr (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ≠ q
  · simp only [dif_pos hz, Gx_ne hz]
  · simp only [dif_neg hz]; unfold Gx; rw [dif_neg hz, hnorm_zero' hh]

lemma pair_int (hh : IsSmoothHermitian n r M V h) (hG : IsGreenFunction n r M V h D a G) (q : M) (ψ : V q)
    {Φ : ∀ z : M, V z} (hΦ : IsSmoothSec n r M V Φ) :
    Integrable (fun z => h z (Gx G q ψ z) (Φ z)) (μH[(n:ℝ)] : Measure M) := by
  obtain ⟨B, hB0, hB⟩ := sec_bdd hh hΦ
  refine Integrable.mono' ((G_int hh hG q ψ).mul_const B) ((G_meas hh hG q ψ).1 Φ hΦ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  refine ((hnorm_facts hh z).2.1 _ _).trans ?_
  have := hnorm_nonneg (h := h) z (Gx G q ψ z)
  have := hB z
  gcongr

variable [RiemannianBundle (fun p : M => TangentSpace (𝓡 n) p)]
      [IsContMDiffRiemannianBundle (𝓡 n) (∞ : WithTop ℕ∞) (Euc n) (fun p : M => TangentSpace (𝓡 n) p)]
      [IsRiemannianManifold (𝓡 n) M]
      {cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p}
      {c : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] (V p →ₗ[ℂ] V p)}

lemma vol_man (hn : 1 ≤ n) (p₀ : M) :
    ∃ A > (0:ℝ), ∃ c > (0:ℝ), ∃ R₀ > (0:ℝ), ∀ p ∈ ball p₀ R₀, ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ENNReal.ofReal (c * R ^ n) ≤ (μH[(n:ℝ)] : Measure M) (ball p R) ∧
      (μH[(n:ℝ)] : Measure M) (ball p R) ≤ ENNReal.ofReal (A * R ^ n) := by
  obtain ⟨y, X, U₁, K', hy, -, hU₁, hp₁, hK', -, -, hrev, him⟩ := pkgT (n := n) p₀
  haveI : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by simp)
  obtain ⟨Ly, hLy⟩ := lip_of_contMDiff (I := 𝓡 n) (hy.of_le (by simp))
  exact vol_loc hn y hK' hLy p₀ U₁ (hU₁.mem_nhds hp₁) hrev (him U₁ (hU₁.mem_nhds hp₁) subset_rfl)

set_option maxHeartbeats 1000000 in
lemma star_loc (hn : 1 ≤ n) [IsFiniteMeasure (μH[(n:ℝ)] : Measure M)] [NullSingletonClass (μH[(n:ℝ)] : Measure M)]
    (hh : IsSmoothHermitian n r M V h) (hD : IsDiracOperator n r M V h cov c D)
    (hG : IsGreenFunction n r M V h D a G) (p₀ : M) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ q, p ≠ q → ∀ ψ : V q,
      ENNReal.ofReal (hnorm h p (Gx G q ψ p)) ≤ ENNReal.ofReal C * (ENNReal.ofReal (hnorm h q ψ) * ker n p q) +
        ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (hnorm h z (Gx G q ψ z)) * ker n z p ∂(μH[(n:ℝ)] : Measure M) := by
  obtain ⟨C, a₁, a₂, hC, ha₁, ha₂, htest⟩ := testfn hh hD a p₀
  obtain ⟨A0, hA0, c0, hc0, R₀, hR₀, hvol⟩ := vol_man (M := M) hn p₀
  set c1 : ℝ := c0 * (a₂ + 1) ^ (-(n:ℝ)/2 - 1) / 2 with hc1
  have hc1p : 0 < c1 := by positivity
  refine ⟨C / c1, ?_⟩
  filter_upwards [htest, ball_mem_nhds p₀ hR₀] with p htp hpb q hpq ψ
  set μ : Measure M := μH[(n:ℝ)] with hμ
  set F : M → ℝ := fun z => hnorm h z (Gx G q ψ z) with hF
  have hF0 : ∀ z, 0 ≤ F z := fun z => hnorm_nonneg _ _
  set J : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (F z) * ker n z p ∂μ with hJ
  set N : ℝ := F p with hN
  have hCc : 0 < C / c1 := by positivity
  rcases (hF0 p).eq_or_lt with h0 | hNpos
  · have : hnorm h p (Gx G q ψ p) = 0 := h0.symm
    rw [this]; simp
  by_cases hJt : J = ⊤
  · rw [hJt, ENNReal.mul_top (by simpa using hCc)]; simp
  obtain ⟨Q, σ, hQc, hQ0, hQ2, hσs, hσp, hσb, hσQ, hε⟩ := htp (Gx G q ψ p)
  have hd : 0 < dist p q := dist_pos.2 hpq
  set P : ℝ := dist p q ^ (1 - (n:ℤ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hψ0 : 0 ≤ hnorm h q ψ := hnorm_nonneg _ _
  have hJ0 : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  set T : ℝ := C * N * J.toReal + hnorm h q ψ * (C * N * P) with hT
  set g : M → ℂ := fun z => h z (Gx G q ψ z) (σ z) with hg
  have hgi : Integrable g μ := pair_int hh hG q ψ hσs
  have hDs := hD.2.2.2.2.2.2.2.2.2.2.1
  have hmain : c0 * (a₂ + 1) ^ (-(n:ℝ)/2 - 1) / 2 * N ^ 2 ≤ T := by
    refine approx_id μ hn hc0 ha₁ ha₂ hR₀ p (fun R hR hRR => (hvol p hpb R hR hRR).1) Q hQc.measurable hQ0 hQ2 g hgi
      ?_ ((G_cont hh hG q ψ hpq).1 σ hσs) (by positivity) ?_ ?_
    · intro z hz
      apply hσQ
      intro h1; apply hz; simp only [hg, h1, map_zero]
    · simp only [hg, hσp]; exact (hnorm_facts hh p).2.2.2 _
    intro ε hε0 hε1
    obtain ⟨φ, hφs, hφb, hφe⟩ := hε ε hε0 hε1
    set Ψ : ∀ z : M, V z := fun z => D φ z - starRingEnd ℂ a • φ z with hΨ
    have hΨs : IsSmoothSec n r M V Ψ := by
      have h1 := sec_add (hDs _ hφs) (sec_csmul (f := fun _ => -(starRingEnd ℂ a)) contMDiff_const hφs)
      have h2 : Ψ = fun q => D φ q + -(starRingEnd ℂ a) • φ q := by
        funext z; simp only [hΨ, neg_smul, sub_eq_add_neg]
      rw [h2]; exact h1
    have hgreen : ∫ z, h z (Gx G q ψ z) (Ψ z) ∂μ = h q ψ (φ q) := hG.2.2.2 q ψ φ hφs
    have hki := kap_integrable (n := n) hQc.measurable hQ0 hgi hε0
    set e : M → ℂ := fun z => h z (Gx G q ψ z) (Ψ z) + (n:ℂ) * (((kap n ε (Q z) : ℝ) : ℂ) * g z) with he
    have heq : ∀ z, e z = h z (Gx G q ψ z) (Ψ z + (((n * kap n ε (Q z) : ℝ)) : ℂ) • σ z) := by
      intro z
      simp only [he, hg, map_add, LinearMap.map_smulₛₗ, smul_eq_mul, Complex.conj_ofReal]
      push_cast; ring
    have heb : ∀ᵐ z ∂μ, ‖e z‖ ≤ F z * (C * N * dist z p ^ (1 - (n:ℤ))) := by
      have hae : ∀ᵐ z ∂μ, z ≠ p := by rw [ae_iff]; simp
      filter_upwards [hae] with z hz
      rw [heq]
      refine ((hnorm_facts hh z).2.1 _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (hφe z hz) (hF0 z)
    have hie : ‖∫ z, e z ∂μ‖ ≤ C * N * J.toReal := by
      refine (norm_integral_le_lintegral_norm _).trans ?_
      have h1 : ∫⁻ z, ENNReal.ofReal ‖e z‖ ∂μ ≤ ENNReal.ofReal (C * N) * J := by
        rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [heb] with z hz
        refine (ENNReal.ofReal_le_ofReal hz).trans (le_of_eq ?_)
        unfold ker
        rw [← ENNReal.ofReal_mul (hF0 z), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJt) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    have hsplit : ∫ z, e z ∂μ = h q ψ (φ q) + n * ∫ z, ((kap n ε (Q z) : ℝ) : ℂ) * g z ∂μ := by
      rw [← hgreen, ← integral_const_mul]
      exact integral_add (pair_int hh hG q ψ hΨs) (hki.const_mul _)
    have hb : ‖h q ψ (φ q)‖ ≤ hnorm h q ψ * (C * N * P) := by
      refine ((hnorm_facts hh q).2.1 _ _).trans ?_
      have := hφb q (Ne.symm hpq)
      rw [dist_comm q p] at this
      gcongr
    have hn1 : ‖(n:ℂ) * ∫ z, ((kap n ε (Q z) : ℝ) : ℂ) * g z ∂μ‖ ≤ T := by
      have h1 : (n:ℂ) * ∫ z, ((kap n ε (Q z) : ℝ) : ℂ) * g z ∂μ = ∫ z, e z ∂μ - h q ψ (φ q) := by
        rw [hsplit]; ring
      rw [h1, hT]
      exact (norm_sub_le _ _).trans (add_le_add hie hb)
    rw [norm_mul, Complex.norm_natCast] at hn1
    refine le_trans ?_ hn1
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  have hfin : N ≤ C / c1 * (hnorm h q ψ * P) + C / c1 * J.toReal := by
    have h1 : c1 * N ≤ C * J.toReal + hnorm h q ψ * (C * P) := by
      have h2 : N * (c1 * N) ≤ N * (C * J.toReal + hnorm h q ψ * (C * P)) := by
        calc N * (c1 * N) = c1 * N ^ 2 := by ring
          _ ≤ T := hmain
          _ = _ := by rw [hT]; ring
      exact le_of_mul_le_mul_left h2 hNpos
    have h3 : C / c1 * (hnorm h q ψ * P) + C / c1 * J.toReal = (C * J.toReal + hnorm h q ψ * (C * P)) / c1 := by
      field_simp; ring
    rw [h3, le_div_iff₀ hc1p]; linarith
  calc ENNReal.ofReal N ≤ ENNReal.ofReal (C / c1 * (hnorm h q ψ * P) + C / c1 * J.toReal) := ENNReal.ofReal_le_ofReal hfin
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_mul hCc.le,
        ENNReal.ofReal_mul hψ0, ENNReal.ofReal_toReal hJt]
      rfl
end final

end OMA.P_mo_501686

open OMA.P_mo_501686 in
theorem OMA.solution : type_of% @OMA.S_mo_501686.main := by
  intro n M _ _ _ _ _ _ _ _ _ _ _ r V _ _ _ _ _ _ _ _ h cov c D a G hn hr hh hD hG
  obtain ⟨hfin, A, hA, hvol⟩ := vol_glob (M := M) hn (vol_man (M := M) hn)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  haveI : NullSingletonClass (μH[(n:ℝ)] : Measure M) := Measure.nullSingletonClass_hausdorff M hn0
  have hker := ker_int (μH[(n:ℝ)] : Measure M) hn hA.le hvol
  obtain ⟨C, hC, hstar⟩ := compact_unif (X := M) (fun p C => ∀ q, p ≠ q → ∀ ψ : V q,
      ENNReal.ofReal (hnorm h p (Gx G q ψ p)) ≤ ENNReal.ofReal C * (ENNReal.ofReal (hnorm h q ψ) * ker n p q) +
        ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (hnorm h z (Gx G q ψ z)) * ker n z p ∂(μH[(n:ℝ)] : Measure M))
    (fun p a b hab h1 q hpq ψ => (h1 q hpq ψ).trans (by gcongr))
    (fun p₀ => star_loc hn hh hD hG p₀)
  obtain ⟨δ, hδ, habs⟩ := absorb (μH[(n:ℝ)] : Measure M) hn hC (B := 2 ^ n * A) (by positivity) hker
  obtain ⟨K, hK, hKb⟩ := G_unif hh hG hδ
  obtain ⟨C', hC', hfinal⟩ := habs K hK.le
  refine ⟨C', δ, hC', hδ, ?_⟩
  intro p q hpq ψ hd
  rcases (hnorm_nonneg (h := h) q ψ).eq_or_lt with h0 | hpos
  · have h1 : ψ = 0 := hnorm_eq_zero hh q ψ h0.symm
    rw [h1, map_zero, hnorm_zero' hh, hnorm_zero' hh]; simp
  set t : ℝ := hnorm h q ψ with ht
  set ψ' : V q := ((t⁻¹ : ℝ) : ℂ) • ψ with hψ'
  have hn1 : hnorm h q ψ' = 1 := by
    rw [hψ', (hnorm_facts hh q).2.2.1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hpos.ne'
  have hψ : ψ = ((t : ℝ) : ℂ) • ψ' := by
    rw [hψ', smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne']; simp
  have h2 := hfinal q (fun z => hnorm h z (Gx G q ψ' z)) (fun z => hnorm_nonneg _ _) (G_meas hh hG q ψ').2
    ?_ ?_ ?_ ?_ p hpq hd
  · have h3 : hnorm h p (G p q hpq ψ) = t * hnorm h p (Gx G q ψ' p) := by
      conv_lhs => rw [hψ]
      rw [map_smul, (hnorm_facts hh p).2.2.1, Complex.norm_real, Real.norm_of_nonneg hpos.le, Gx_ne hpq]
    rw [h3]
    calc t * hnorm h p (Gx G q ψ' p) ≤ t * (C' * dist p q ^ (1 - (n:ℤ))) := by gcongr
      _ = _ := by ring
  · exact (G_int hh hG q ψ').lintegral_lt_top.ne
  · intro p hp
    have := hstar p q hp ψ'
    rwa [hn1, ENNReal.ofReal_one, one_mul] at this
  · intro p hp
    have := hKb (p, q) hp ψ'
    simpa [hn1] using this
  · intro η hη
    obtain ⟨K', -, hK'⟩ := G_unif hh hG hη
    refine ⟨K', fun p hp => ?_⟩
    have := hK' (p, q) hp ψ'
    simpa [hn1] using this
