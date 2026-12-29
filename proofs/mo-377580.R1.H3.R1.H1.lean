import OMAReductions.R_mo_377580_R1_H3_R1
/-
Copyright (c) 2026 FormalizingGMT contributors. All rights reserved.
Released under Apache 2.0 license.
https://github.com/uw-math-ai/FormalizingGMT (c14a8d07)
以下摘取并修改了有关弱收敛、切测度及 Marstrand 定理的证明，合并模块并适配本题的 Mathlib。
-/
section
open scoped CompactlySupported ENNReal NNReal
open Filter Function Set Topology
noncomputable section
namespace MeasureTheory
def Measure.WeaklyConverges
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ f : C_c(X, ℝ),
    Tendsto (fun k ↦ ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν))
def Measure.WeaklyConvergesByCompactOpenBounds
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  (∀ K : Set X, IsCompact K →
      atTop.limsup (fun k ↦ μ k K) ≤ ν K) ∧
    ∀ U : Set X, IsOpen U →
      ν U ≤ atTop.liminf (fun k ↦ μ k U)
def Measure.WeaklyConvergesOnBoundedContinuitySets
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Bornology X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ B : Set X, Bornology.IsBounded B → MeasurableSet B →
    ν (frontier B) = 0 →
      Tendsto (fun k ↦ μ k B) atTop (𝓝 (ν B))
private theorem finiteMeasure_tendsto_of_open_liminf_of_mass_tendsto
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [Nonempty X] (μs : ℕ → FiniteMeasure X) (μ : FiniteMeasure X)
    (hopen : ∀ G : Set X, IsOpen G →
      (μ : Measure X) G ≤ atTop.liminf (fun k ↦ (μs k : Measure X) G))
    (hmass : Tendsto (fun k ↦ (μs k).mass) atTop (𝓝 μ.mass)) :
    Tendsto μs atTop (𝓝 μ) := by
  by_cases hμzero : μ = 0
  · subst μ
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simpa using hmass
  have hmass_ne : μ.mass ≠ 0 := μ.mass_nonzero_iff.mpr hμzero
  have heventually_nonzero : ∀ᶠ k in atTop, μs k ≠ 0 := by
    simp_rw [← FiniteMeasure.mass_nonzero_iff]
    exact hmass (isOpen_compl_singleton.mem_nhds hmass_ne)
  have hmass_ennreal :
      Tendsto (fun k ↦ ((μs k).mass : ℝ≥0∞)) atTop (𝓝 (μ.mass : ℝ≥0∞)) :=
    ENNReal.continuous_coe.continuousAt.tendsto.comp hmass
  have hmass_inv :
      Tendsto (fun k ↦ ((μs k).mass : ℝ≥0∞)⁻¹) atTop
        (𝓝 ((μ.mass : ℝ≥0∞)⁻¹)) :=
    tendsto_inv_iff.mpr hmass_ennreal
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hμzero).mp
  refine ⟨tendsto_of_forall_isOpen_le_liminf' (μ := μ.normalize)
    (μs := fun k ↦ (μs k).normalize) ?_, hmass⟩
  intro G hG
  have hnormalized_eventually :
      ∀ᶠ k in atTop,
        ((μs k).normalize : Measure X) G =
          ((μs k).mass : ℝ≥0∞)⁻¹ * (μs k : Measure X) G := by
    filter_upwards [heventually_nonzero] with k hk
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero (μ := μs k) hk]
    simp only [Measure.coe_smul, Pi.smul_apply, Measure.nnreal_smul_coe_apply,
      ENNReal.coe_inv ((μs k).mass_nonzero_iff.mpr hk)]
  calc
    (μ.normalize : Measure X) G =
        (μ.mass : ℝ≥0∞)⁻¹ * (μ : Measure X) G := by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero (μ := μ) hμzero]
      simp only [Measure.coe_smul, Pi.smul_apply, Measure.nnreal_smul_coe_apply,
        ENNReal.coe_inv hmass_ne]
    _ ≤ atTop.liminf (fun k ↦ ((μs k).mass : ℝ≥0∞)⁻¹) *
        atTop.liminf (fun k ↦ (μs k : Measure X) G) := by
      rw [hmass_inv.liminf_eq]
      exact mul_le_mul_right (hopen G hG) _
    _ ≤ atTop.liminf (fun k ↦
        ((μs k).mass : ℝ≥0∞)⁻¹ * (μs k : Measure X) G) :=
      ENNReal.le_liminf_mul
    _ = atTop.liminf (fun k ↦ ((μs k).normalize : Measure X) G) :=
      (liminf_congr hnormalized_eventually).symm
private theorem weaklyConverges_imp_compactOpenBounds
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ k, (μ k).Regular) (hν : ν.Regular)
    (h : Measure.WeaklyConverges μ ν) :
    Measure.WeaklyConvergesByCompactOpenBounds μ ν := by
  let _ : ν.Regular := hν
  constructor
  · intro K hK
    rw [hK.measure_eq_biInf_integral_hasCompactSupport ν]
    simp only [le_iInf_iff]
    intro f hf_cont hf_compact hf_one hf_nonneg
    let fc : C_c(EuclideanSpace ℝ (Fin n), ℝ) :=
      ⟨⟨f, hf_cont⟩, hf_compact⟩
    have htendsto :
        Tendsto (fun k ↦ ENNReal.ofReal (∫ x, f x ∂μ k)) atTop
          (𝓝 (ENNReal.ofReal (∫ x, f x ∂ν))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have hfc : (fun x => fc x) = f := rfl
      simpa only [hfc] using h fc
    calc
      atTop.limsup (fun k ↦ μ k K) ≤
          atTop.limsup (fun k ↦ ENNReal.ofReal (∫ x, f x ∂μ k)) := by
        apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [] with k
        let _ : (μ k).Regular := hμ k
        exact (hf_cont.integrable_of_hasCompactSupport hf_compact).measure_le_integral
          (.of_forall hf_nonneg) fun x hx ↦ (hf_one hx).ge
      _ = ENNReal.ofReal (∫ x, f x ∂ν) := htendsto.limsup_eq
  · intro U hU
    rw [hU.measure_eq_iSup_isCompact ν]
    simp only [iSup_le_iff]
    intro K hKU hK
    obtain ⟨f, hf_one, hf_compact, hf_support, hf_range⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
    let fc : C_c(EuclideanSpace ℝ (Fin n), ℝ) := ⟨f, hf_compact⟩
    have hf_zero : Set.EqOn f 0 Uᶜ := by
      intro x hx
      by_contra hfx
      exact hx (hf_support (subset_tsupport f hfx))
    have htendsto :
        Tendsto (fun k ↦ ENNReal.ofReal (∫ x, f x ∂μ k)) atTop
          (𝓝 (ENNReal.ofReal (∫ x, f x ∂ν))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      have hfc : (fun x => fc x) = f := rfl
      simpa only [hfc] using h fc
    calc
      ν K ≤ ENNReal.ofReal (∫ x, f x ∂ν) := by
        exact f.continuous.integrable_of_hasCompactSupport hf_compact |>.measure_le_integral
          (.of_forall fun x ↦ (hf_range x).1) fun x hx ↦ (hf_one hx).ge
      _ = atTop.liminf (fun k ↦ ENNReal.ofReal (∫ x, f x ∂μ k)) :=
        htendsto.liminf_eq.symm
      _ ≤ atTop.liminf (fun k ↦ μ k U) := by
        apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
        filter_upwards [] with k
        exact integral_le_measure (fun x _ ↦ (hf_range x).2)
          (fun x hx ↦ (hf_zero hx).le)
private theorem compactOpenBounds_imp_boundedContinuitySets
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (h : Measure.WeaklyConvergesByCompactOpenBounds μ ν) :
    Measure.WeaklyConvergesOnBoundedContinuitySets μ ν := by
  intro B hB_bounded hB_meas hB_frontier
  apply tendsto_measure_of_le_liminf_measure_of_limsup_measure_le
      (μ := ν) (μs := μ) interior_subset subset_closure
  · simpa only [frontier] using hB_frontier
  · exact h.2 (interior B) isOpen_interior
  · exact h.1 (closure B) hB_bounded.isCompact_closure
private lemma exists_bounded_open_null_frontier_between
    {n : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : ν.Regular)
    {K U : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ B : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ B ∧ B ⊆ U ∧ IsOpen B ∧ Bornology.IsBounded B ∧ ν (frontier B) = 0 := by
  let _ : ν.Regular := hν
  let _ : SFinite ν := inferInstance
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r, hr, hnull⟩ := exists_null_frontier_thickening ν K hδ
  refine ⟨Metric.thickening r K, Metric.self_subset_thickening hr.1 K,
    (Metric.thickening_subset_cthickening_of_le hr.2.le K).trans hδU,
    Metric.isOpen_thickening, hK.isBounded.thickening, hnull⟩
private theorem compactOpenBounds_imp_weaklyConverges
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ k, (μ k).Regular) (hν : ν.Regular)
    (h : Measure.WeaklyConvergesByCompactOpenBounds μ ν) :
    Measure.WeaklyConverges μ ν := by
  let _ : ν.Regular := hν
  intro f
  obtain ⟨O, hfO, -, hO_open, hO_bounded, hO_frontier⟩ :=
    exists_bounded_open_null_frontier_between ν hν f.hasCompactSupport isOpen_univ
      (subset_univ _)
  have hO_meas : MeasurableSet O := hO_open.measurableSet
  have hμO_lt_top (k : ℕ) : μ k O < ∞ := by
    let _ : (μ k).Regular := hμ k
    exact hO_bounded.measure_lt_top
  have hνO_lt_top : ν O < ∞ := hO_bounded.measure_lt_top
  let μO : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨(μ k).restrict O, isFiniteMeasure_restrict.mpr (hμO_lt_top k).ne⟩
  let νO : FiniteMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨ν.restrict O, isFiniteMeasure_restrict.mpr hνO_lt_top.ne⟩
  have hopen : ∀ G : Set (EuclideanSpace ℝ (Fin n)), IsOpen G →
      (νO : Measure (EuclideanSpace ℝ (Fin n))) G ≤
        atTop.liminf
          (fun k ↦ (μO k : Measure (EuclideanSpace ℝ (Fin n))) G) := by
    intro G hG
    have hGO_open : IsOpen (G ∩ O) := hG.inter hO_open
    change ν.restrict O G ≤ atTop.liminf (fun k ↦ (μ k).restrict O G)
    simp_rw [Measure.restrict_apply hG.measurableSet]
    exact h.2 (G ∩ O) hGO_open
  have hO_tendsto : Tendsto (fun k ↦ μ k O) atTop (𝓝 (ν O)) :=
    compactOpenBounds_imp_boundedContinuitySets μ ν h O hO_bounded hO_meas hO_frontier
  have hmass : Tendsto (fun k ↦ (μO k).mass) atTop (𝓝 νO.mass) := by
    have hO_mass : Tendsto (fun k ↦ ((μO k).mass : ℝ≥0∞)) atTop
        (𝓝 (νO.mass : ℝ≥0∞)) := by
      simp_rw [FiniteMeasure.ennreal_mass]
      simpa only [μO, νO, FiniteMeasure.toMeasure_mk,
        Measure.restrict_apply_univ] using hO_tendsto
    exact ENNReal.tendsto_coe.mp hO_mass
  have hfinite : Tendsto μO atTop (𝓝 νO) :=
    finiteMeasure_tendsto_of_open_liminf_of_mass_tendsto μO νO hopen hmass
  have hintegral :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hfinite
      f.toBoundedContinuousFunction
  have hf_zero : ∀ x, x ∉ O → f x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hxf ↦ hx (hfO hxf)
  have hrestrict (m : Measure (EuclideanSpace ℝ (Fin n))) :
      ∫ x, f.toBoundedContinuousFunction x ∂m.restrict O =
        ∫ x, f.toBoundedContinuousFunction x ∂m :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hf_zero
  have hintegral' :
      Tendsto (fun k ↦ ∫ x, f.toBoundedContinuousFunction x ∂μ k) atTop
        (𝓝 (∫ x, f.toBoundedContinuousFunction x ∂ν)) := by
    simpa only [μO, νO, FiniteMeasure.toMeasure_mk, hrestrict] using hintegral
  have hcoe : (fun x => f.toBoundedContinuousFunction x) = f := rfl
  simpa only [hcoe] using hintegral'
theorem Measure.weaklyConverges_iff_compactOpenBounds
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ k, (μ k).Regular) (hν : ν.Regular) :
    Measure.WeaklyConverges μ ν ↔
      Measure.WeaklyConvergesByCompactOpenBounds μ ν :=
  ⟨weaklyConverges_imp_compactOpenBounds μ ν hμ hν,
    compactOpenBounds_imp_weaklyConverges μ ν hμ hν⟩
end MeasureTheory
end
end
section
open scoped CompactlySupported ENNReal NNReal
open Filter Function Set Topology
noncomputable section
namespace MeasureTheory
private theorem exists_exhaustion_bounds_cutoffs {n : ℕ}
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ C : ℝ≥0, ∀ k, μ k K ≤ C) :
    ∃ (K : CompactExhaustion (EuclideanSpace ℝ (Fin n))) (B : ℕ → ℝ≥0)
        (cutoff : ℕ → C_c(EuclideanSpace ℝ (Fin n), ℝ≥0)),
      (∀ m k, μ k (K (m + 1)) ≤ B m) ∧
      (∀ m, Set.EqOn (cutoff m) 1 (K m)) ∧
      (∀ m, tsupport (cutoff m) ⊆ interior (K (m + 1))) ∧
      (∀ m x, cutoff m x ≤ 1) := by
  classical
  let K : CompactExhaustion (EuclideanSpace ℝ (Fin n)) := default
  choose B hB using fun m ↦ hμ (K (m + 1)) (K.isCompact (m + 1))
  have hcut (m : ℕ) :
      ∃ f : C(EuclideanSpace ℝ (Fin n), ℝ), Set.EqOn f 1 (K m) ∧
        IsCompact (tsupport f) ∧ tsupport f ⊆ interior (K (m + 1)) ∧
        ∀ x, f x ∈ Set.Icc 0 1 :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact m) isOpen_interior
      (K.subset_interior_succ m)
  choose f hf_one hf_compact hf_support hf_range using hcut
  let cutoff (m : ℕ) : C_c(EuclideanSpace ℝ (Fin n), ℝ≥0) :=
    (⟨f m, hf_compact m⟩ : C_c(EuclideanSpace ℝ (Fin n), ℝ)).nnrealPart
  refine ⟨K, B, cutoff, hB, ?_, ?_, ?_⟩
  · intro m x hx
    change (f m x).toNNReal = 1
    rw [hf_one m hx]
    norm_num
  · intro m
    apply (closure_mono ?_).trans (hf_support m)
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro hfx
    apply hx
    change (f m x).toNNReal = 0
    rw [hfx]
    norm_num
  · intro m x
    simp only [cutoff, CompactlySupportedContinuousMap.nnrealPart_apply]
    exact Real.toNNReal_le_iff_le_coe.mpr (hf_range m x).2
section Weight
variable {X : Type*} [TopologicalSpace X]
private def geometricWeight (m : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (m + 1)
private def weightCoefficient (B : ℕ → ℝ≥0) (m : ℕ) : ℝ≥0 :=
  geometricWeight m / (B m + 1)
private def weightFunction (B : ℕ → ℝ≥0) (cutoff : ℕ → C_c(X, ℝ≥0))
    (x : X) : ℝ≥0 :=
  ∑' m, weightCoefficient B m * cutoff m x
private lemma summable_geometricWeight : Summable geometricWeight := by
  change Summable fun m : ℕ ↦ (2⁻¹ : ℝ≥0) ^ (m + 1)
  exact NNReal.summable_nat_add (fun m : ℕ ↦ (2⁻¹ : ℝ≥0) ^ m)
    (NNReal.summable_geometric (by norm_num)) 1
private lemma weightCoefficient_pos (B : ℕ → ℝ≥0) (m : ℕ) :
    0 < weightCoefficient B m := by
  simp only [weightCoefficient, geometricWeight]
  positivity
private lemma weightCoefficient_le_geometricWeight (B : ℕ → ℝ≥0) (m : ℕ) :
    weightCoefficient B m ≤ geometricWeight m := by
  exact div_le_self (by positivity) (by simp)
private lemma weightCoefficient_mul_bound_le (B : ℕ → ℝ≥0) (m : ℕ) :
    weightCoefficient B m * B m ≤ geometricWeight m := by
  calc
    weightCoefficient B m * B m ≤ weightCoefficient B m * (B m + 1) := by
      gcongr
      simp
    _ = geometricWeight m := by simp [weightCoefficient]
private lemma tsum_geometricWeight_eq_one : ∑' m, geometricWeight m = 1 := by
  simp only [geometricWeight, pow_succ']
  rw [NNReal.tsum_mul_left, NNReal.tsum_geometric (by norm_num)]
  apply NNReal.eq
  norm_num
private lemma geometricWeight_add (i N : ℕ) :
    geometricWeight (i + N) = (2⁻¹ : ℝ≥0) ^ N * geometricWeight i := by
  simp only [geometricWeight]
  rw [show i + N + 1 = N + (i + 1) by omega, pow_add]
private lemma tsum_geometricWeight_add (N : ℕ) :
    ∑' i, geometricWeight (i + N) = (2⁻¹ : ℝ≥0) ^ N := by
  simp_rw [geometricWeight_add]
  rw [NNReal.tsum_mul_left, tsum_geometricWeight_eq_one, mul_one]
private def natEquivIci (N : ℕ) : ℕ ≃ {m : ℕ // N ≤ m} where
  toFun i := ⟨i + N, by omega⟩
  invFun m := m - N
  left_inv i := by simp
  right_inv m := by
    apply Subtype.ext
    exact Nat.sub_add_cancel m.property
private lemma summable_weightTerms (B : ℕ → ℝ≥0) (cutoff : ℕ → C_c(X, ℝ≥0))
    (hcutoff : ∀ m x, cutoff m x ≤ 1) (x : X) :
    Summable fun m ↦ weightCoefficient B m * cutoff m x := by
  rw [← NNReal.summable_coe]
  apply Summable.of_nonneg_of_le
  · intro m
    positivity
  · intro m
    exact_mod_cast calc
      weightCoefficient B m * cutoff m x ≤ geometricWeight m * 1 :=
        mul_le_mul (weightCoefficient_le_geometricWeight B m) (hcutoff m x)
          (by positivity) (by positivity)
      _ = geometricWeight m := mul_one _
  · exact NNReal.summable_coe.mpr summable_geometricWeight
private lemma continuous_weightFunction (B : ℕ → ℝ≥0)
    (cutoff : ℕ → C_c(X, ℝ≥0)) (hcutoff : ∀ m x, cutoff m x ≤ 1) :
    Continuous (weightFunction B cutoff) := by
  rw [NNReal.isEmbedding_coe.continuous_iff]
  change Continuous fun x ↦ ((weightFunction B cutoff x : ℝ≥0) : ℝ)
  simp only [weightFunction, NNReal.coe_tsum]
  apply continuous_tsum
  · intro m
    fun_prop
  · exact NNReal.summable_coe.mpr summable_geometricWeight
  · intro m x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact_mod_cast calc
      weightCoefficient B m * cutoff m x ≤ geometricWeight m * 1 :=
        mul_le_mul (weightCoefficient_le_geometricWeight B m) (hcutoff m x)
          (by positivity) (by positivity)
      _ = geometricWeight m := mul_one _
private lemma weightFunction_pos (B : ℕ → ℝ≥0) (cutoff : ℕ → C_c(X, ℝ≥0))
    (hcutoff : ∀ m x, cutoff m x ≤ 1) (hcover : ∀ x, ∃ m, 1 ≤ cutoff m x)
    (x : X) :
    0 < weightFunction B cutoff x := by
  obtain ⟨m, hm⟩ := hcover x
  apply (mul_pos (weightCoefficient_pos B m) (lt_of_lt_of_le zero_lt_one hm)).trans_le
  exact (summable_weightTerms B cutoff hcutoff x).le_tsum m fun _ _ ↦ by positivity
private lemma cutoff_eq_zero_of_not_mem (K : CompactExhaustion X)
    (cutoff : ℕ → C_c(X, ℝ≥0))
    (hcutoff_support : ∀ m, tsupport (cutoff m) ⊆ K (m + 1)) {m : ℕ} {x : X}
    (hx : x ∉ K (m + 1)) :
    cutoff m x = 0 := by
  by_contra hne
  apply hx
  exact hcutoff_support m
    (subset_closure (show x ∈ Function.support (cutoff m) by simpa))
variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
private lemma lintegral_cutoff_le (μ : ℕ → Measure X) (K : CompactExhaustion X)
    (B : ℕ → ℝ≥0) (cutoff : ℕ → C_c(X, ℝ≥0))
    (hB : ∀ m k, μ k (K (m + 1)) ≤ B m)
    (hcutoff_support : ∀ m, tsupport (cutoff m) ⊆ K (m + 1))
    (hcutoff : ∀ m x, cutoff m x ≤ 1) (m k : ℕ) :
    ∫⁻ x, (cutoff m x : ℝ≥0∞) ∂μ k ≤ B m := by
  calc
    ∫⁻ x, (cutoff m x : ℝ≥0∞) ∂μ k
      ≤ ∫⁻ x, (K (m + 1)).indicator (fun _ ↦ 1) x ∂μ k := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ K (m + 1)
        · simpa [hx] using ENNReal.coe_le_coe.mpr (hcutoff m x)
        · simp [hx, cutoff_eq_zero_of_not_mem K cutoff hcutoff_support hx]
    _ = μ k (K (m + 1)) :=
      lintegral_indicator_one (K.isCompact (m + 1)).measurableSet
    _ ≤ B m := hB m k
private lemma weighted_univ_le_one (μ : ℕ → Measure X) (K : CompactExhaustion X)
    (B : ℕ → ℝ≥0) (cutoff : ℕ → C_c(X, ℝ≥0))
    (hB : ∀ m k, μ k (K (m + 1)) ≤ B m)
    (hcutoff_support : ∀ m, tsupport (cutoff m) ⊆ K (m + 1))
    (hcutoff : ∀ m x, cutoff m x ≤ 1) (k : ℕ) :
    (μ k).withDensity (fun x ↦ (weightFunction B cutoff x : ℝ≥0∞)) univ ≤ 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hw_coe : (fun x ↦ (weightFunction B cutoff x : ℝ≥0∞)) =
      fun x ↦ ∑' m, ((weightCoefficient B m * cutoff m x : ℝ≥0) : ℝ≥0∞) := by
    funext x
    rw [weightFunction, ENNReal.coe_tsum (summable_weightTerms B cutoff hcutoff x)]
  rw [hw_coe, lintegral_tsum]
  · calc
      ∑' m, ∫⁻ x, (weightCoefficient B m * cutoff m x : ℝ≥0) ∂μ k
        ≤ ∑' m, (geometricWeight m : ℝ≥0∞) := ENNReal.tsum_le_tsum fun m ↦ by
          change (∫⁻ x, (weightCoefficient B m : ℝ≥0∞) *
            (cutoff m x : ℝ≥0∞) ∂μ k) ≤ (geometricWeight m : ℝ≥0∞)
          rw [lintegral_const_mul]
          · calc
              (weightCoefficient B m : ℝ≥0∞) *
                  ∫⁻ x, (cutoff m x : ℝ≥0∞) ∂μ k
                ≤ (weightCoefficient B m : ℝ≥0∞) * B m := by
                  gcongr
                  exact lintegral_cutoff_le μ K B cutoff hB hcutoff_support hcutoff m k
              _ ≤ (geometricWeight m : ℝ≥0∞) := by
                exact_mod_cast weightCoefficient_mul_bound_le B m
          · fun_prop
      _ = 1 := by
        rw [← ENNReal.coe_tsum summable_geometricWeight, tsum_geometricWeight_eq_one]
        simp
  · intro m
    fun_prop
private lemma weighted_compl_le_geometric (μ : ℕ → Measure X)
    (K : CompactExhaustion X) (B : ℕ → ℝ≥0)
    (cutoff : ℕ → C_c(X, ℝ≥0))
    (hB : ∀ m k, μ k (K (m + 1)) ≤ B m)
    (hcutoff_support : ∀ m, tsupport (cutoff m) ⊆ K (m + 1))
    (hcutoff : ∀ m x, cutoff m x ≤ 1) (N k : ℕ) :
    (μ k).withDensity (fun x ↦ (weightFunction B cutoff x : ℝ≥0∞)) (K N)ᶜ
      ≤ ((2⁻¹ : ℝ≥0) ^ N : ℝ≥0∞) := by
  rw [withDensity_apply _ (K.isCompact N).measurableSet.compl]
  have hw_coe : (fun x ↦ (weightFunction B cutoff x : ℝ≥0∞)) =
      fun x ↦ ∑' m, ((weightCoefficient B m * cutoff m x : ℝ≥0) : ℝ≥0∞) := by
    funext x
    rw [weightFunction, ENNReal.coe_tsum (summable_weightTerms B cutoff hcutoff x)]
  rw [hw_coe, lintegral_tsum]
  · calc
      ∑' m, ∫⁻ x in (K N)ᶜ,
          ((weightCoefficient B m * cutoff m x : ℝ≥0) : ℝ≥0∞) ∂μ k
        ≤ ∑' m, if N ≤ m then (geometricWeight m : ℝ≥0∞) else 0 :=
          ENNReal.tsum_le_tsum fun m ↦ by
            split_ifs with hm
            · calc
                (∫⁻ x in (K N)ᶜ,
                    ((weightCoefficient B m * cutoff m x : ℝ≥0) : ℝ≥0∞) ∂μ k)
                  ≤ ∫⁻ x,
                      ((weightCoefficient B m * cutoff m x : ℝ≥0) : ℝ≥0∞) ∂μ k :=
                    setLIntegral_le_lintegral _ _
                _ = (weightCoefficient B m : ℝ≥0∞) *
                    ∫⁻ x, (cutoff m x : ℝ≥0∞) ∂μ k := by
                      change (∫⁻ x, (weightCoefficient B m : ℝ≥0∞) *
                        (cutoff m x : ℝ≥0∞) ∂μ k) = _
                      rw [lintegral_const_mul]
                      fun_prop
                _ ≤ (weightCoefficient B m : ℝ≥0∞) * B m := by
                  gcongr
                  exact lintegral_cutoff_le μ K B cutoff hB hcutoff_support hcutoff m k
                _ ≤ (geometricWeight m : ℝ≥0∞) := by
                  exact_mod_cast weightCoefficient_mul_bound_le B m
            · apply le_of_eq
              apply setLIntegral_eq_zero (K.isCompact N).measurableSet.compl
              intro x hx
              have hx' : x ∉ K (m + 1) := by
                intro hxm
                exact hx (K.subset (by omega) hxm)
              simp [cutoff_eq_zero_of_not_mem K cutoff hcutoff_support hx']
      _ = ∑' m, ({m : ℕ | N ≤ m}.indicator
          (fun i ↦ (geometricWeight i : ℝ≥0∞))) m := by
        apply tsum_congr
        intro m
        simp [Set.indicator]
      _ = ∑' m : {m : ℕ // N ≤ m}, (geometricWeight m : ℝ≥0∞) :=
        (tsum_subtype {m : ℕ | N ≤ m}
          (fun m ↦ (geometricWeight m : ℝ≥0∞))).symm
      _ = ∑' i, (geometricWeight (i + N) : ℝ≥0∞) := by
        simpa [natEquivIci] using
          ((natEquivIci N).tsum_eq
            (fun m : {m : ℕ // N ≤ m} ↦ (geometricWeight m : ℝ≥0∞))).symm
      _ = ((2⁻¹ : ℝ≥0) ^ N : ℝ≥0∞) := by
        rw [← ENNReal.coe_tsum
          (NNReal.summable_nat_add geometricWeight summable_geometricWeight N)]
        simpa only [ENNReal.coe_pow] using
          congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) (tsum_geometricWeight_add N)
  · intro m
    fun_prop
end Weight
private theorem exists_tendsto_subseq_of_mass_le_of_compl_le
    {E : Type*} [PseudoMetricSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E]
    (ν : ℕ → FiniteMeasure E) (K : ℕ → Set E) (u : ℕ → ℝ≥0)
    (hmass : ∀ k, (ν k).mass ≤ 1)
    (hK : ∀ n, IsCompact (K n)) (hK_mono : Monotone K)
    (hu : Tendsto u atTop (𝓝 0))
    (htail : ∀ k n, ν k (K n)ᶜ ≤ u n) :
    ∃ (φ : ℕ → ℕ) (νlim : FiniteMeasure E),
      StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 νlim) := by
  obtain ⟨M, hM, ψ, hψ, hmass_lim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) 1)).tendsto_subseq
      (fun k ↦ ⟨by positivity, hmass k⟩)
  simp only [mem_Icc] at hM
  rcases eq_or_ne M 0 with rfl | hM_ne
  · refine ⟨ψ, 0, hψ, ?_⟩
    simpa [Function.comp_def] using
      (FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass_lim)
  · have hM_pos : 0 < M := pos_iff_ne_zero.mpr hM_ne
    let c : ℝ≥0 := M / 2
    have hc_pos : 0 < c := by simp [c, hM_pos]
    have hc_lt : c < M := by
      simpa [c] using half_lt_self hM_pos
    have hevent : ∀ᶠ j in atTop, c < (ν (ψ j)).mass :=
      (tendsto_order.1 hmass_lim).1 c hc_lt
    rw [eventually_atTop] at hevent
    obtain ⟨N, hN⟩ := hevent
    let ν' : ℕ → FiniteMeasure E := fun j ↦ ν (ψ (j + N))
    have hmass_lower (j : ℕ) : c ≤ (ν' j).mass :=
      (hN (j + N) (by omega)).le
    have hν'_ne (j : ℕ) : ν' j ≠ 0 := by
      rw [← FiniteMeasure.mass_nonzero_iff]
      exact (hc_pos.trans_le (hmass_lower j)).ne'
    let u' : ℕ → ℝ≥0 := fun n ↦ u n / c
    have hu' : Tendsto u' atTop (𝓝 0) := by
      simpa [u', div_eq_mul_inv] using hu.mul_const c⁻¹
    have htail_normalize (j n : ℕ) : (ν' j).normalize (K n)ᶜ ≤ u' n := by
      rw [(ν' j).normalize_eq_of_nonzero (hν'_ne j)]
      calc
        (ν' j).mass⁻¹ * ν' j (K n)ᶜ
          ≤ c⁻¹ * u n := mul_le_mul
            ((inv_le_inv₀ (hc_pos.trans_le (hmass_lower j)) hc_pos).2 (hmass_lower j))
            (htail (ψ (j + N)) n) (by positivity) (by positivity)
        _ = u' n := by simp [u', div_eq_mul_inv, mul_comm]
    have hcompact :
        IsCompact {ρ : ProbabilityMeasure E | ∀ n, ρ (K n)ᶜ ≤ u' n} :=
      isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu' hK
        (Or.inr hK_mono)
    obtain ⟨ρ, hρ, θ, hθ, hρ_lim⟩ :=
      hcompact.tendsto_subseq (fun j ↦ htail_normalize j)
    let φ : ℕ → ℕ := fun i ↦ ψ (θ i + N)
    have hφ : StrictMono φ := by
      apply hψ.comp
      intro i j hij
      exact Nat.add_lt_add_right (hθ hij) N
    let νlim : FiniteMeasure E := M • ρ.toFiniteMeasure
    have hmass_final :
        Tendsto (fun i ↦ (ν (φ i)).mass) atTop (𝓝 M) := by
      exact (hmass_lim.comp (tendsto_add_atTop_nat N)).comp hθ.tendsto_atTop
    have hρ_finite :
        Tendsto (fun i ↦ ((ν' (θ i)).normalize).toFiniteMeasure) atTop
          (𝓝 ρ.toFiniteMeasure) :=
      (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mp hρ_lim
    have hsmul :
        Tendsto
          (fun i ↦ (ν (φ i)).mass • ((ν' (θ i)).normalize).toFiniteMeasure)
          atTop (𝓝 νlim) := by
      simpa [νlim] using hmass_final.smul hρ_finite
    refine ⟨φ, νlim, hφ, ?_⟩
    have hseq (i : ℕ) :
        (ν (φ i)).mass • ((ν' (θ i)).normalize).toFiniteMeasure = ν (φ i) := by
      change (ν (ψ (θ i + N))).mass •
          (ν (ψ (θ i + N))).normalize.toFiniteMeasure = ν (ψ (θ i + N))
      exact (ν (ψ (θ i + N))).self_eq_mass_smul_normalize.symm
    change Tendsto (fun i ↦ ν (φ i)) atTop (𝓝 νlim)
    exact hsmul.congr' (Eventually.of_forall hseq)
private theorem inverse_density_transfer
    {X : Type*} [PseudoMetricSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (w : X → ℝ≥0) (hw : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (ν : ℕ → FiniteMeasure X)
    (hν : ∀ k, (ν k : Measure X) = (μ k).withDensity fun x ↦ (w x : ℝ≥0∞))
    (φ : ℕ → ℕ) (νlim : FiniteMeasure X)
    (hlim : Tendsto (ν ∘ φ) atTop (𝓝 νlim)) :
    let μlim := (νlim : Measure X).withDensity fun x ↦ ((w x)⁻¹ : ℝ≥0)
    IsLocallyFiniteMeasure μlim ∧ μlim.Regular ∧
      ∀ f : C_c(X, ℝ),
        Tendsto (fun j ↦ ∫ x, f x ∂μ (φ j)) atTop
          (𝓝 (∫ x, f x ∂μlim)) := by
  let winv : X → ℝ≥0 := fun x ↦ (w x)⁻¹
  have hwinv : Continuous winv := hw.inv₀ fun x ↦ (hw_pos x).ne'
  let μlim := (νlim : Measure X).withDensity fun x ↦ (winv x : ℝ≥0∞)
  have hμlim_local : IsLocallyFiniteMeasure μlim := by
    dsimp only [μlim]
    exact IsLocallyFiniteMeasure.withDensity_coe hwinv
  have hμlim_regular : μlim.Regular := by
    let _ := hμlim_local
    infer_instance
  have hrecover :
      μlim.withDensity (fun x ↦ (w x : ℝ≥0∞)) = (νlim : Measure X) := by
    have hinv_ne_zero : ∀ᵐ x ∂(νlim : Measure X), (winv x : ℝ≥0∞) ≠ 0 :=
      .of_forall fun x ↦ ENNReal.coe_ne_zero.mpr (inv_ne_zero (hw_pos x).ne')
    have hinv_ne_top : ∀ᵐ x ∂(νlim : Measure X), (winv x : ℝ≥0∞) ≠ ∞ :=
      .of_forall fun _ ↦ ENNReal.coe_ne_top
    have hsame := withDensity_inv_same
      (μ := (νlim : Measure X)) (f := fun x ↦ (winv x : ℝ≥0∞))
      (ENNReal.continuous_coe.comp hwinv).measurable hinv_ne_zero hinv_ne_top
    rw [show (fun x ↦ ((winv x : ℝ≥0∞))⁻¹) =
        (fun x ↦ (w x : ℝ≥0∞)) by
      funext x
      simp [winv, ENNReal.coe_inv (hw_pos x).ne']] at hsame
    exact hsame
  refine ⟨hμlim_local, hμlim_regular, ?_⟩
  intro f
  let winvC : C(X, ℝ≥0) := ⟨winv, hwinv⟩
  let g : C_c(X, ℝ) := winvC • f
  have hsource (k : ℕ) :
      ∫ x, g x ∂(ν k : Measure X) = ∫ x, f x ∂μ k := by
    rw [hν k, integral_withDensity_eq_integral_smul hw.measurable]
    congr 1
    funext x
    simp [g, winvC, winv, (hw_pos x).ne']
  have htarget :
      ∫ x, g x ∂(νlim : Measure X) = ∫ x, f x ∂μlim := by
    rw [← hrecover, integral_withDensity_eq_integral_smul hw.measurable]
    congr 1
    funext x
    simp [g, winvC, winv, (hw_pos x).ne']
  have hg := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    g.toBoundedContinuousFunction
  simpa only [Function.comp_apply,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, hsource, htarget] using hg
private theorem exists_vaguelyConvergent_subseq_of_compact_bounded_aux
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ C : ℝ≥0, ∀ k, μ k K ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsLocallyFiniteMeasure ν ∧ ν.Regular ∧
        ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ),
          Tendsto (fun j ↦ ∫ x, f x ∂μ (φ j)) atTop
            (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨K, B, cutoff, hB, hcutoff_one, hcutoff_support, hcutoff_le⟩ :=
    exists_exhaustion_bounds_cutoffs μ hμ
  let w : EuclideanSpace ℝ (Fin n) → ℝ≥0 := weightFunction B cutoff
  have hw : Continuous w := continuous_weightFunction B cutoff hcutoff_le
  have hw_pos : ∀ x, 0 < w x := by
    intro x
    apply weightFunction_pos B cutoff hcutoff_le (x := x)
    intro y
    obtain ⟨m, hm⟩ := K.exists_mem y
    exact ⟨m, (hcutoff_one m hm).ge⟩
  have hcutoff_support' : ∀ m, tsupport (cutoff m) ⊆ K (m + 1) :=
    fun m ↦ (hcutoff_support m).trans interior_subset
  let weighted (k : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
    (μ k).withDensity fun x ↦ (w x : ℝ≥0∞)
  have hweighted_one (k : ℕ) : weighted k univ ≤ 1 := by
    exact weighted_univ_le_one μ K B cutoff hB hcutoff_support' hcutoff_le k
  let νm (k : ℕ) : FiniteMeasure (EuclideanSpace ℝ (Fin n)) :=
    ⟨weighted k, ⟨(hweighted_one k).trans_lt (by simp)⟩⟩
  have hνm (k : ℕ) :
      (νm k : Measure (EuclideanSpace ℝ (Fin n))) =
        (μ k).withDensity fun x ↦ (w x : ℝ≥0∞) := rfl
  have hmass (k : ℕ) : (νm k).mass ≤ 1 := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hweighted_one k
  let u : ℕ → ℝ≥0 := fun N ↦ (2⁻¹ : ℝ≥0) ^ N
  have hu : Tendsto u atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have htail (k N : ℕ) : νm k (K N)ᶜ ≤ u N := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact weighted_compl_le_geometric μ K B cutoff hB hcutoff_support'
      hcutoff_le N k
  obtain ⟨φ, νlim, hφ, hνlim⟩ :=
    exists_tendsto_subseq_of_mass_le_of_compl_le
      νm K u hmass (fun N ↦ K.isCompact N) (fun _ _ h ↦ K.subset h) hu htail
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    (νlim : Measure (EuclideanSpace ℝ (Fin n))).withDensity
      fun x ↦ ((w x)⁻¹ : ℝ≥0)
  refine ⟨φ, ν, hφ, ?_⟩
  exact inverse_density_transfer μ w hw hw_pos νm hνm φ νlim hνlim
theorem exists_vaguelyConvergent_subseq_of_compact_bounded
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ C : ℝ≥0, ∀ k, μ k K ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ ν.Regular ∧
        Measure.WeaklyConverges (fun j ↦ μ (φ j)) ν := by
  obtain ⟨φ, ν, hφ, -, hν_regular, hν⟩ :=
    exists_vaguelyConvergent_subseq_of_compact_bounded_aux μ hμ
  exact ⟨φ, ν, hφ, hν_regular, hν⟩
end MeasureTheory
end
end
section
open scoped BigOperators Real Nat Pointwise
open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology ENNReal
variable {n : ℕ}
variable {X : Type*} [PseudoEMetricSpace X] {μ : OuterMeasure X}
noncomputable def dimensional_density_ratio
    (μ : OuterMeasure X) (s : ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (Metric.closedEBall x (ENNReal.ofReal r)) / ENNReal.ofReal ((2 * r) ^ s)
noncomputable def dimensional_upper_density
    (μ : OuterMeasure X) (s : ℝ) (x : X) : ℝ≥0∞ :=
  Filter.limsup (dimensional_density_ratio μ s x) (𝓝[>] 0)
noncomputable def dimensional_lower_density
    (μ : OuterMeasure X) (s : ℝ) (x : X) : ℝ≥0∞ :=
  Filter.liminf (dimensional_density_ratio μ s x) (𝓝[>] 0)
class HasDensity (μ : OuterMeasure X) (s : ℝ) (x : X) : Prop where
  exists_tendsto : ∃ y, Tendsto (dimensional_density_ratio μ s x) (𝓝[>] 0) (𝓝 y)
lemma density_exists_of_lower_eq_upper (s : ℝ) (x : X)
    (h : dimensional_lower_density μ s x = dimensional_upper_density μ s x) :
    HasDensity μ s x :=
  ⟨_, tendsto_of_liminf_eq_limsup rfl h.symm⟩
section PseudoMetric
variable {Y : Type*} [PseudoMetricSpace Y]
end PseudoMetric
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
def blowUpMap {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n))
    (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  r⁻¹ • (x - a)
lemma continuous_blowUpMap (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Continuous (blowUpMap a r) :=
  (continuous_id.sub continuous_const).const_smul r⁻¹
lemma measurable_blowUpMap (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Measurable (blowUpMap a r) :=
  (continuous_blowUpMap a r).measurable
def IsTangentMeasure
    (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧
  ∃ (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞),
    (∀ i, 0 < r i) ∧
    (∀ i, 0 < c i) ∧
    (∀ i, c i ≠ ∞) ∧
    Tendsto r atTop (𝓝 0) ∧
    Measure.WeaklyConverges
      (fun i ↦ c i • (μ.map (blowUpMap a (r i))))
      ν
namespace MeasureTheory
section WeakConvergenceFacts
variable {n : ℕ}
lemma Measure.WeaklyConverges.comp
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : Measure.WeaklyConverges μ ν) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    Measure.WeaklyConverges (fun j ↦ μ (φ j)) ν :=
  fun f ↦ (h f).comp hφ
end WeakConvergenceFacts
end MeasureTheory
section BlowUp
variable {n : ℕ}
lemma blowUpMap_preimage_ball (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    blowUpMap a r ⁻¹' (ball 0 ρ) = ball a (r * ρ) := by
  ext x
  simp only [blowUpMap, mem_preimage, mem_ball, dist_eq_norm]
  rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_lt_iff₀ hr]
lemma blowUpMap_preimage_closedBall (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (ρ : ℝ) :
    blowUpMap a r ⁻¹' (closedBall 0 ρ) = closedBall a (r * ρ) := by
  ext x
  simp only [blowUpMap, mem_preimage, mem_closedBall, dist_eq_norm]
  rw [sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_le_iff₀ hr]
def blowUpHomeomorph (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  (Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))
lemma regular_map_blowUp {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) :
    (μ.map (blowUpMap a r)).Regular := by
  let _ : μ.Regular := hμ
  have hmap : μ.map (blowUpMap a r) = μ.map ⇑(blowUpHomeomorph a hr) := rfl
  rw [hmap]
  exact Measure.Regular.map (blowUpHomeomorph a hr)
lemma regular_smul_map_blowUp {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : r ≠ 0) {c : ℝ≥0∞}
    (hc : c ≠ ∞) :
    (c • μ.map (blowUpMap a r)).Regular := by
  let _ : (μ.map (blowUpMap a r)).Regular := regular_map_blowUp hμ a hr
  exact Measure.Regular.smul hc
lemma map_blowUp_apply_ball (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (μ.map (blowUpMap a r)) (ball 0 ρ) = μ (ball a (r * ρ)) := by
  rw [Measure.map_apply (measurable_blowUpMap a r) measurableSet_ball,
    blowUpMap_preimage_ball a hr]
lemma map_blowUp_apply_closedBall (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    (μ.map (blowUpMap a r)) (closedBall 0 ρ) = μ (closedBall a (r * ρ)) := by
  rw [Measure.map_apply (measurable_blowUpMap a r) measurableSet_closedBall,
    blowUpMap_preimage_closedBall a hr]
end BlowUp
section Balls
variable {n : ℕ}
lemma measure_ball_pos_of_mem_support {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ μ.support) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < μ (ball a ρ) :=
  (Measure.mem_support_iff_forall a).mp ha _ (ball_mem_nhds a hρ)
lemma regular_measure_closedBall_lt_top {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (a : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    μ (closedBall a ρ) < ∞ := by
  let _ : μ.Regular := hμ
  exact (isCompact_closedBall a ρ).measure_lt_top
lemma regular_measure_ball_lt_top {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (a : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    μ (ball a ρ) < ∞ :=
  lt_of_le_of_lt (measure_mono ball_subset_closedBall)
    (regular_measure_closedBall_lt_top hμ a ρ)
end Balls
end
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
section Doubling
variable {n : ℕ}
lemma exists_doubling_constant {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ μ.support)
    (hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C ≠ ∞ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → μ (ball a (2 * ρ)) ≤ C * μ (ball a ρ) := by
  set L := limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) with hL
  refine ⟨L + 1, le_add_self, by simp [ENNReal.add_eq_top, hdoub.ne], ?_⟩
  have hlt : L < L + 1 := ENNReal.lt_add_right hdoub.ne one_ne_zero
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      μ (ball a (2 * ρ)) / μ (ball a ρ) < L + 1 := eventually_lt_of_limsup_lt hlt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hh⟩ := hev
  refine ⟨ε, hε, fun ρ hρ hρε ↦ ?_⟩
  have hmem : dist ρ 0 < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hρ]
  have hdiv := hh hmem hρ
  have hpos : μ (ball a ρ) ≠ 0 := (measure_ball_pos_of_mem_support ha hρ).ne'
  have hfin : μ (ball a ρ) ≠ ∞ := (regular_measure_ball_lt_top hμ a ρ).ne
  exact ((ENNReal.div_lt_iff (Or.inl hpos) (Or.inl hfin)).mp hdiv).le
lemma measure_ball_two_pow_le {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)}
    {C : ℝ≥0∞} {r₀ : ℝ}
    (hC : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → μ (ball a (2 * ρ)) ≤ C * μ (ball a ρ)) (k : ℕ) :
    ∀ ρ : ℝ, 0 < ρ → 2 ^ k * ρ < r₀ → μ (ball a (2 ^ k * ρ)) ≤ C ^ k * μ (ball a ρ) := by
  induction k with
  | zero => intro ρ _ _; simp
  | succ k ih =>
    intro ρ hρ hlt
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have hstep : (2 : ℝ) ^ k * ρ < r₀ := by
      refine lt_of_le_of_lt ?_ hlt
      have : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := by
        apply pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hrad : (2 : ℝ) ^ (k + 1) * ρ = 2 * (2 ^ k * ρ) := by ring
    calc μ (ball a (2 ^ (k + 1) * ρ)) = μ (ball a (2 * (2 ^ k * ρ))) := by rw [hrad]
      _ ≤ C * μ (ball a (2 ^ k * ρ)) := hC _ (by positivity) hstep
      _ ≤ C * (C ^ k * μ (ball a ρ)) := by gcongr; exact ih ρ hρ hstep
      _ = C ^ (k + 1) * μ (ball a ρ) := by ring
lemma exists_measure_ball_le_measure_ball {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ μ.support)
    (hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞)
    (t : ℝ) :
    ∃ D : ℝ≥0∞, 1 ≤ D ∧ D ≠ ∞ ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → μ (ball a (t * ρ)) ≤ D * μ (ball a ρ) := by
  obtain ⟨C, hC1, hCtop, r₀, hr₀, hC⟩ := exists_doubling_constant hμ ha hdoub
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y := (2 : ℝ)) t (by norm_num)
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨C ^ k, one_le_pow₀ hC1, by simp [ENNReal.pow_eq_top_iff, hCtop], r₀ / 2 ^ k,
    by positivity, fun ρ hρ hρ0 ↦ ?_⟩
  have hlt : (2 : ℝ) ^ k * ρ < r₀ := by
    rw [lt_div_iff₀ hpow] at hρ0
    nlinarith
  calc μ (ball a (t * ρ)) ≤ μ (ball a (2 ^ k * ρ)) := by
        refine measure_mono (ball_subset_ball ?_)
        nlinarith
    _ ≤ C ^ k * μ (ball a ρ) := measure_ball_two_pow_le hC k ρ hρ hlt
end Doubling
section Normalization
variable {n : ℕ}
lemma exists_le_normalizing {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (hν : ν.Regular) {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ μ.support)
    (hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞)
    {r : ℕ → ℝ} {c : ℕ → ℝ≥0∞} (hr : ∀ i, 0 < r i) (hc : ∀ i, c i ≠ ∞)
    (hr0 : Tendsto r atTop (𝓝 0)) (hν0 : ν ≠ 0)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ c i • μ.map (blowUpMap a (r i))) ν) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ c i * μ (ball a (r i)) := by
  obtain ⟨R, hR1, hRpos⟩ : ∃ R : ℝ, 1 ≤ R ∧ 0 < ν (ball 0 R) := by
    by_contra hcon
    push Not at hcon
    apply hν0
    have hz : ∀ k : ℕ, ν (ball 0 ((k : ℝ) + 1)) = 0 := by
      intro k
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) k
        linarith
      exact le_antisymm (hcon _ hk) zero_le
    have hsub : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ k : ℕ, ball 0 ((k : ℝ) + 1) := by
      intro x _
      obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
      exact mem_iUnion.2 ⟨k, by simp only [mem_ball]; linarith⟩
    have huniv : ν univ = 0 :=
      le_antisymm ((measure_mono hsub).trans_eq (measure_iUnion_null hz)) (zero_le)
    exact Measure.measure_univ_eq_zero.mp huniv
  have hfin : ν (ball 0 R) ≠ ∞ := (regular_measure_ball_lt_top hν 0 R).ne
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν
    (fun i ↦ regular_smul_map_blowUp hμ a (hr i).ne' (hc i)) hν).mp hconv
  have hopen := hb.2 (ball 0 R) isOpen_ball
  have heq : ∀ i, (c i • μ.map (blowUpMap a (r i))) (ball 0 R)
      = c i * μ (ball a (r i * R)) := by
    intro i
    rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_ball μ a (hr i)]
  have hopen' : ν (ball 0 R) ≤ liminf (fun i ↦ c i * μ (ball a (r i * R))) atTop := by
    simpa only [heq] using hopen
  have hhalf : ν (ball 0 R) / 2 < ν (ball 0 R) := ENNReal.half_lt_self hRpos.ne' hfin
  have hev1 : ∀ᶠ i in atTop, ν (ball 0 R) / 2 < c i * μ (ball a (r i * R)) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hhalf hopen')
  obtain ⟨D, hD1, hDtop, ρ₀, hρ₀, hD⟩ := exists_measure_ball_le_measure_ball hμ ha hdoub R
  have hev2 : ∀ᶠ i in atTop, r i < ρ₀ := hr0.eventually_lt_const hρ₀
  have hDne : D ≠ 0 := (lt_of_lt_of_le zero_lt_one hD1).ne'
  refine ⟨ν (ball 0 R) / 2 / D,
    ENNReal.div_pos_iff.2 ⟨(ENNReal.half_pos hRpos.ne').ne', hDtop⟩, ?_⟩
  filter_upwards [hev1, hev2] with i h1 h2
  have hcomp : μ (ball a (r i * R)) ≤ D * μ (ball a (r i)) := by
    have := hD (r i) (hr i) h2
    rwa [mul_comm R (r i)] at this
  have hkey : ν (ball 0 R) / 2 ≤ (c i * μ (ball a (r i))) * D := by
    refine le_of_lt (lt_of_lt_of_le h1 ?_)
    calc c i * μ (ball a (r i * R)) ≤ c i * (D * μ (ball a (r i))) := by gcongr
      _ = (c i * μ (ball a (r i))) * D := by ring
  exact (ENNReal.div_le_iff_le_mul (Or.inl hDne) (Or.inl hDtop)).2 hkey
end Normalization
theorem zero_mem_support_of_isTangentMeasure {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support)
    (hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞)
    (htan : IsTangentMeasure μ ν a) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ ν.support := by
  obtain ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0, hconv⟩ := htan
  have key : ∀ s : ℝ, 0 < s → 0 < ν (closedBall 0 s) := by
    intro s hs
    obtain ⟨δ, hδ, hδev⟩ := exists_le_normalizing hμ hν ha hdoub hr hcfin hr0 hν0 hconv
    obtain ⟨D, hD1, hDtop, ρ₀, hρ₀, hD⟩ :=
      exists_measure_ball_le_measure_ball hμ ha hdoub (max 1 s⁻¹)
    have hDne : D ≠ 0 := (lt_of_lt_of_le zero_lt_one hD1).ne'
    have hts : (1 : ℝ) ≤ max 1 s⁻¹ * s := by
      rcases le_or_gt 1 s with h | h
      · calc (1 : ℝ) ≤ s := h
          _ ≤ max 1 s⁻¹ * s := le_mul_of_one_le_left hs.le (le_max_left _ _)
      · have hinv : s⁻¹ ≤ max 1 s⁻¹ := le_max_right _ _
        have : (1 : ℝ) = s⁻¹ * s := by field_simp
        nlinarith
    have hev2 : ∀ᶠ i in atTop, r i * s < ρ₀ := by
      have h0 : Tendsto (fun i ↦ r i * s) atTop (𝓝 0) := by simpa using hr0.mul_const s
      exact h0.eventually_lt_const hρ₀
    have hbound : ∀ᶠ i in atTop, δ / D ≤ c i * μ (closedBall a (r i * s)) := by
      filter_upwards [hδev, hev2] with i h1 h2
      have hcomp : μ (ball a (r i)) ≤ D * μ (ball a (r i * s)) := by
        refine le_trans (measure_mono (ball_subset_ball ?_)) (hD (r i * s) (mul_pos (hr i) hs) h2)
        nlinarith [hr i]
      have hstep : δ ≤ (c i * μ (closedBall a (r i * s))) * D := by
        refine h1.trans ?_
        calc c i * μ (ball a (r i)) ≤ c i * (D * μ (ball a (r i * s))) := by gcongr
          _ = (c i * μ (ball a (r i * s))) * D := by ring
          _ ≤ (c i * μ (closedBall a (r i * s))) * D := by
              gcongr
              exact ball_subset_closedBall
      exact (ENNReal.div_le_iff_le_mul (Or.inl hDne) (Or.inl hDtop)).2 hstep
    have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν
      (fun i ↦ regular_smul_map_blowUp hμ a (hr i).ne' (hcfin i)) hν).mp hconv
    have h1 := hb.1 (closedBall 0 s) (isCompact_closedBall _ _)
    have heq : ∀ i, (c i • μ.map (blowUpMap a (r i))) (closedBall 0 s)
        = c i * μ (closedBall a (r i * s)) := by
      intro i
      rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ a (hr i)]
    have hlimsup : δ / D ≤ limsup (fun i ↦ c i * μ (closedBall a (r i * s))) atTop :=
      le_limsup_of_frequently_le hbound.frequently
    refine lt_of_lt_of_le (ENNReal.div_pos_iff.2 ⟨hδ.ne', hDtop⟩) ?_
    exact hlimsup.trans (by simpa only [heq] using h1)
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le (key (ρ / 2) (by positivity)) (measure_mono ?_)
  exact (closedBall_subset_ball (by linarith)).trans hball
theorem exists_subseq_blowUp_weaklyConverges_tangentMeasure {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support)
    (hc : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞)
    (r : ℕ → ℝ) (hr_pos : ∀ i, 0 < r i) (hr : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (EuclideanSpace ℝ (Fin n))),
      StrictMono φ ∧ IsTangentMeasure μ ν a ∧
        Measure.WeaklyConverges
          (fun j ↦ (μ (ball a (r (φ j))))⁻¹ • μ.map (blowUpMap a (r (φ j)))) ν := by
  have hball_pos : ∀ i, μ (ball a (r i)) ≠ 0 := fun i ↦
    (measure_ball_pos_of_mem_support ha (hr_pos i)).ne'
  have hball_top : ∀ i, μ (ball a (r i)) ≠ ∞ := fun i ↦
    (regular_measure_ball_lt_top hμ a (r i)).ne
  set σ : ℕ → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun i ↦ (μ (ball a (r i)))⁻¹ • μ.map (blowUpMap a (r i))
  have hσ : ∀ i, (σ i).Regular := fun i ↦
    regular_smul_map_blowUp hμ a (hr_pos i).ne' (ENNReal.inv_ne_top.2 (hball_pos i))
  have hclosed : ∀ (i : ℕ) (s : ℝ), σ i (closedBall 0 s)
      = (μ (ball a (r i)))⁻¹ * μ (closedBall a (r i * s)) := by
    intro i s
    change ((μ (ball a (r i)))⁻¹ • μ.map (blowUpMap a (r i))) (closedBall 0 s) = _
    rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ a (hr_pos i)]
  have hbound : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ C : ℝ≥0, ∀ k, σ k K ≤ C := by
    intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    set R := max 1 R₀
    have hR1 : (1 : ℝ) ≤ R := le_max_left _ _
    have hKR : K ⊆ closedBall 0 R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_right _ _))
    have hfin : ∀ k, σ k (closedBall 0 R) ≠ ∞ := by
      intro k
      rw [hclosed k R]
      exact (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (hball_pos k)))
        (regular_measure_closedBall_lt_top hμ a _)).ne
    obtain ⟨D, hD1, hDtop, ρ₀, hρ₀, hD⟩ := exists_measure_ball_le_measure_ball hμ ha hc (2 * R)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually_lt_const hρ₀)
    have htail : ∀ k, N ≤ k → σ k K ≤ D := by
      intro k hk
      have hsub : closedBall a (r k * R) ⊆ ball a (2 * R * r k) := by
        refine closedBall_subset_ball ?_
        nlinarith [hr_pos k]
      calc σ k K ≤ σ k (closedBall 0 R) := measure_mono hKR
        _ = (μ (ball a (r k)))⁻¹ * μ (closedBall a (r k * R)) := hclosed k R
        _ ≤ (μ (ball a (r k)))⁻¹ * μ (ball a (2 * R * r k)) := by gcongr
        _ ≤ (μ (ball a (r k)))⁻¹ * (D * μ (ball a (r k))) := by
            gcongr
            exact hD (r k) (hr_pos k) (hN k hk)
        _ = D * ((μ (ball a (r k)))⁻¹ * μ (ball a (r k))) := by ring
        _ = D := by rw [ENNReal.inv_mul_cancel (hball_pos k) (hball_top k), mul_one]
    refine ⟨max D.toNNReal ((Finset.range N).sup fun k ↦ (σ k (closedBall 0 R)).toNNReal),
      fun k ↦ ?_⟩
    rcases le_or_gt N k with hk | hk
    · refine (htail k hk).trans ?_
      calc D = (D.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hDtop).symm
        _ ≤ _ := by exact_mod_cast le_max_left _ _
    · refine (measure_mono hKR).trans ?_
      calc σ k (closedBall 0 R) = ((σ k (closedBall 0 R)).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal (hfin k)).symm
        _ ≤ _ := by
            exact_mod_cast le_max_of_le_right
              (Finset.le_sup (f := fun k ↦ (σ k (closedBall 0 R)).toNNReal)
                (Finset.mem_range.2 hk))
  obtain ⟨φ, ν, hφ, hν_regular, hconv⟩ :=
    exists_vaguelyConvergent_subseq_of_compact_bounded σ hbound
  have hν0 : ν ≠ 0 := by
    have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν
      (fun j ↦ hσ (φ j)) hν_regular).mp hconv
    have h1 := hb.1 (closedBall 0 1) (isCompact_closedBall _ _)
    have hge : ∀ j, (1 : ℝ≥0∞) ≤ σ (φ j) (closedBall 0 1) := by
      intro j
      rw [hclosed (φ j) 1, mul_one]
      calc (1 : ℝ≥0∞) = (μ (ball a (r (φ j))))⁻¹ * μ (ball a (r (φ j))) :=
            (ENNReal.inv_mul_cancel (hball_pos _) (hball_top _)).symm
        _ ≤ (μ (ball a (r (φ j))))⁻¹ * μ (closedBall a (r (φ j))) := by
            gcongr
            exact ball_subset_closedBall
    have hone : (1 : ℝ≥0∞) ≤ ν (closedBall 0 1) :=
      le_trans (le_limsup_of_frequently_le (Frequently.of_forall hge)) h1
    intro h0
    rw [h0] at hone
    simp at hone
  refine ⟨φ, ν, hφ, ?_, hconv⟩
  exact ⟨hν_regular, hν0, fun j ↦ r (φ j), fun j ↦ (μ (ball a (r (φ j))))⁻¹,
    fun j ↦ hr_pos _, fun j ↦ ENNReal.inv_pos.2 (hball_top _),
    fun j ↦ ENNReal.inv_ne_top.2 (hball_pos _), hr.comp hφ.tendsto_atTop, hconv⟩
end
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
lemma measure_eq_zero_of_disjoint_support {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {V : Set X}
    (h : ∀ y ∈ V, y ∉ Measure.support μ) : μ V = 0 :=
  measure_mono_null (fun y hy ↦ h y hy) μ.measure_compl_support
lemma exists_mem_support_of_measure_pos {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ : Measure X} {V : Set X}
    (h : 0 < μ V) : ∃ y ∈ V, y ∈ Measure.support μ := by
  by_contra hcon
  push Not at hcon
  exact h.ne' (measure_eq_zero_of_disjoint_support hcon)
variable {n : ℕ}
lemma blowUpMap_preimage_ball' (a x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    blowUpMap a r ⁻¹' (ball x ρ) = ball (a + r • x) (r * ρ) := by
  ext y
  have hx : r⁻¹ • (r • x) = x := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hkey : r⁻¹ • (y - a) - x = r⁻¹ • (y - (a + r • x)) := by
    simp only [smul_sub, smul_add, hx]
    abel
  simp only [blowUpMap, mem_preimage, mem_ball, dist_eq_norm, hkey, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hr]
  rw [inv_mul_lt_iff₀ hr]
lemma blowUpMap_preimage_closedBall' (a x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (ρ : ℝ) :
    blowUpMap a r ⁻¹' (closedBall x ρ) = closedBall (a + r • x) (r * ρ) := by
  ext y
  have hx : r⁻¹ • (r • x) = x := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hkey : r⁻¹ • (y - a) - x = r⁻¹ • (y - (a + r • x)) := by
    simp only [smul_sub, smul_add, hx]
    abel
  simp only [blowUpMap, mem_preimage, mem_closedBall, dist_eq_norm, hkey, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr]
lemma blowUp_smul_apply_ball (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) (ρ : ℝ) :
    (c • Measure.map (blowUpMap a r) μ) (ball x ρ) = c * μ (ball (a + r • x) (r * ρ)) := by
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_blowUpMap a r) measurableSet_ball,
    blowUpMap_preimage_ball' a x hr ρ]
lemma blowUp_smul_apply_closedBall (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) (ρ : ℝ) :
    (c • Measure.map (blowUpMap a r) μ) (closedBall x ρ)
      = c * μ (closedBall (a + r • x) (r * ρ)) := by
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_blowUpMap a r) measurableSet_closedBall,
    blowUpMap_preimage_closedBall' a x hr ρ]
variable {n : ℕ}
namespace MattilaSupportGrowth
end MattilaSupportGrowth
variable {n : ℕ}
lemma exists_ball_pos_of_ne_zero {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν0 : ν ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ 0 < ν (ball 0 R) := by
  by_contra hcon
  push Not at hcon
  apply hν0
  have hz : ∀ k : ℕ, ν (ball 0 ((k : ℝ) + 1)) = 0 := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    exact le_antisymm (hcon _ hk) (show 0 ≤ ν (ball 0 ((k : ℝ) + 1)) from zero_le)
  have hsub : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ k : ℕ, ball 0 ((k : ℝ) + 1) := by
    intro x _
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.2 ⟨k, by simp only [mem_ball]; linarith⟩
  have huniv : ν univ = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (measure_iUnion_null hz)) zero_le
  ext s
  exact le_antisymm ((measure_mono (subset_univ s)).trans_eq huniv) zero_le
lemma ofReal_mul_rpow_mul {d v ri s : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hri : 0 ≤ ri) :
    ENNReal.ofReal (d * (ri * v) ^ s)
      = ENNReal.ofReal (d * v ^ s) * ENNReal.ofReal (ri ^ s) := by
  rw [Real.mul_rpow hri hv, show d * (ri ^ s * v ^ s) = d * v ^ s * ri ^ s by ring]
  exact ENNReal.ofReal_mul (mul_nonneg hd (Real.rpow_nonneg hv s))
section Engine
variable {s d t r₀ : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)} {rs : ℕ → ℝ} {cs : ℕ → ℝ≥0∞} {lam : ℝ≥0∞}
lemma tangent_exists_nearby_support_point
    (hrpos : ∀ i, 0 < rs i)
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Measure.support ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ y ∈ Measure.support μ, dist y (a + rs i • x) < rs i * ε := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have hpos : 0 < ν (ball x ε) := measure_ball_pos_of_mem_support hx hε
  have hli := hb.2 (ball x ε) isOpen_ball
  have hev : ∀ᶠ i in atTop,
      0 < (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x ε) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hpos hli)
  filter_upwards [hev] with i hi
  rw [blowUp_smul_apply_ball μ a x (hrpos i) (cs i) ε] at hi
  have hμpos : 0 < μ (ball (a + rs i • x) (rs i * ε)) := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ μ (ball (a + rs i • x) (rs i * ε))) with h | h
    · exfalso
      simp [h.symm] at hi
    · exact h
  obtain ⟨y, hy, hyspt⟩ := exists_mem_support_of_measure_pos hμpos
  exact ⟨y, hyspt, mem_ball.mp hy⟩
lemma tangent_closedBall_le
    (hd : 0 ≤ d) (hr₀ : 0 < r₀) {P : Set (EuclideanSpace ℝ (Fin n))}
    (hupper : ∀ y ∈ P, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hlam : Tendsto (fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) atTop (𝓝 lam))
    (hlamfin : lam ≠ ∞)
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    {x : EuclideanSpace ℝ (Fin n)}
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ y ∈ P, dist y (a + rs i • x) < rs i * ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ν (closedBall x ρ) ≤ ENNReal.ofReal (d * ρ ^ s) * lam := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have key : ∀ v : ℝ, ρ < v → ν (closedBall x ρ) ≤ ENNReal.ofReal (d * v ^ s) * lam := by
    intro v hv
    have hvpos : 0 < v := hρ.trans hv
    set u : ℝ := (ρ + v) / 2 with hu
    have hρu : ρ < u := by rw [hu]; linarith
    have huv : u < v := by rw [hu]; linarith
    have hupos : 0 < u := hρ.trans hρu
    have hεpos : 0 < v - u := by linarith
    have h1 : ν (closedBall x ρ) ≤ ν (ball x u) :=
      measure_mono (closedBall_subset_ball hρu)
    have h2 := hb.2 (ball x u) isOpen_ball
    have hsmall : ∀ᶠ i in atTop, rs i * v < r₀ := by
      have h0 : Tendsto (fun i ↦ rs i * v) atTop (𝓝 0) := by simpa using hr0.mul_const v
      exact h0.eventually_lt_const hr₀
    have h3 : ∀ᶠ i in atTop,
        (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x u)
          ≤ ENNReal.ofReal (d * v ^ s) * (cs i * ENNReal.ofReal (rs i ^ s)) := by
      filter_upwards [hnear (v - u) hεpos, hsmall] with i hi hsm
      obtain ⟨y, hyspt, hy⟩ := hi
      have hsub : ball (a + rs i • x) (rs i * u) ⊆ closedBall y (rs i * v) := by
        intro z hz
        rw [mem_ball] at hz
        rw [mem_closedBall]
        have : dist z y ≤ dist z (a + rs i • x) + dist (a + rs i • x) y :=
          dist_triangle _ _ _
        have hy' : dist (a + rs i • x) y < rs i * (v - u) := by
          rwa [dist_comm]
        refine le_of_lt ?_
        calc dist z y ≤ dist z (a + rs i • x) + dist (a + rs i • x) y := this
          _ < rs i * u + rs i * (v - u) := by gcongr
          _ = rs i * v := by ring
      rw [blowUp_smul_apply_ball μ a x (hrpos i) (cs i) u]
      calc cs i * μ (ball (a + rs i • x) (rs i * u))
          ≤ cs i * μ (closedBall y (rs i * v)) := by gcongr
        _ ≤ cs i * ENNReal.ofReal (d * (rs i * v) ^ s) := by
            gcongr
            exact hupper y hyspt _ (mul_pos (hrpos i) hvpos) hsm
        _ = ENNReal.ofReal (d * v ^ s) * (cs i * ENNReal.ofReal (rs i ^ s)) := by
            rw [ofReal_mul_rpow_mul hd hvpos.le (hrpos i).le]
            ring
    have hlim : Tendsto
        (fun i ↦ ENNReal.ofReal (d * v ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))) atTop
        (𝓝 (ENNReal.ofReal (d * v ^ s) * lam)) :=
      ENNReal.Tendsto.const_mul hlam (Or.inr ENNReal.ofReal_ne_top)
    have h4 : liminf (fun i ↦ (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x u)) atTop
        ≤ ENNReal.ofReal (d * v ^ s) * lam := by
      calc liminf (fun i ↦ (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x u)) atTop
          ≤ liminf (fun i ↦ ENNReal.ofReal (d * v ^ s) *
              (cs i * ENNReal.ofReal (rs i ^ s))) atTop :=
            liminf_le_liminf h3
        _ = ENNReal.ofReal (d * v ^ s) * lam := hlim.liminf_eq
    exact h1.trans (h2.trans h4)
  have hcont : Tendsto (fun v : ℝ ↦ ENNReal.ofReal (d * v ^ s) * lam) (𝓝[>] ρ)
      (𝓝 (ENNReal.ofReal (d * ρ ^ s) * lam)) := by
    have h1 : ContinuousAt (fun v : ℝ ↦ d * v ^ s) ρ := by
      exact continuousAt_const.mul (Real.continuousAt_rpow_const ρ s (Or.inl hρ.ne'))
    have h2 : ContinuousAt (fun v : ℝ ↦ ENNReal.ofReal (d * v ^ s)) ρ :=
      ENNReal.continuous_ofReal.continuousAt.comp h1
    exact (ENNReal.Tendsto.mul_const (h2.tendsto.mono_left nhdsWithin_le_nhds)
      (Or.inr hlamfin))
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall key)
lemma le_tangent_closedBall
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hr₀ : 0 < r₀) {P : Set (EuclideanSpace ℝ (Fin n))}
    (hlower : ∀ y ∈ P, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hlam : Tendsto (fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) atTop (𝓝 lam))
    (hlamfin : lam ≠ ∞)
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    {x : EuclideanSpace ℝ (Fin n)}
    (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ y ∈ P, dist y (a + rs i • x) < rs i * ε)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ENNReal.ofReal (t * d * ρ ^ s) * lam ≤ ν (closedBall x ρ) := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have hcompact := hb.1 (closedBall x ρ) (isCompact_closedBall _ _)
  have key : ∀ w : ℝ, 0 < w → w < ρ →
      ENNReal.ofReal (t * d * w ^ s) * lam ≤ ν (closedBall x ρ) := by
    intro w hw hwρ
    have hεpos : 0 < ρ - w := by linarith
    have hsmall : ∀ᶠ i in atTop, rs i * w < r₀ := by
      have h0 : Tendsto (fun i ↦ rs i * w) atTop (𝓝 0) := by simpa using hr0.mul_const w
      exact h0.eventually_lt_const hr₀
    have h3 : ∀ᶠ i in atTop,
        ENNReal.ofReal (t * d * w ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))
          ≤ (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall x ρ) := by
      filter_upwards [hnear (ρ - w) hεpos, hsmall] with i hi hsm
      obtain ⟨y, hyspt, hy⟩ := hi
      have hsub : closedBall y (rs i * w) ⊆ closedBall (a + rs i • x) (rs i * ρ) := by
        intro z hz
        rw [mem_closedBall] at hz ⊢
        calc dist z (a + rs i • x) ≤ dist z y + dist y (a + rs i • x) := dist_triangle _ _ _
          _ ≤ rs i * w + rs i * (ρ - w) := by gcongr
          _ = rs i * ρ := by ring
      rw [blowUp_smul_apply_closedBall μ a x (hrpos i) (cs i) ρ]
      calc ENNReal.ofReal (t * d * w ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))
          = cs i * ENNReal.ofReal (t * d * (rs i * w) ^ s) := by
            rw [ofReal_mul_rpow_mul (mul_nonneg ht hd) hw.le (hrpos i).le]
            ring
        _ ≤ cs i * μ (closedBall y (rs i * w)) := by
            gcongr
            exact hlower y hyspt _ (mul_pos (hrpos i) hw) hsm
        _ ≤ cs i * μ (closedBall (a + rs i • x) (rs i * ρ)) := by
            gcongr
    have hlim : Tendsto
        (fun i ↦ ENNReal.ofReal (t * d * w ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))) atTop
        (𝓝 (ENNReal.ofReal (t * d * w ^ s) * lam)) :=
      ENNReal.Tendsto.const_mul hlam (Or.inr ENNReal.ofReal_ne_top)
    calc ENNReal.ofReal (t * d * w ^ s) * lam
        = liminf (fun i ↦ ENNReal.ofReal (t * d * w ^ s) *
            (cs i * ENNReal.ofReal (rs i ^ s))) atTop := hlim.liminf_eq.symm
      _ ≤ liminf (fun i ↦
            (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall x ρ)) atTop :=
          liminf_le_liminf h3
      _ ≤ limsup (fun i ↦
            (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall x ρ)) atTop :=
          liminf_le_limsup
      _ ≤ ν (closedBall x ρ) := hcompact
  have hcont : Tendsto (fun w : ℝ ↦ ENNReal.ofReal (t * d * w ^ s) * lam) (𝓝[<] ρ)
      (𝓝 (ENNReal.ofReal (t * d * ρ ^ s) * lam)) := by
    have h1 : ContinuousAt (fun w : ℝ ↦ t * d * w ^ s) ρ :=
      continuousAt_const.mul (Real.continuousAt_rpow_const ρ s (Or.inl hρ.ne'))
    have h2 : ContinuousAt (fun w : ℝ ↦ ENNReal.ofReal (t * d * w ^ s)) ρ :=
      ENNReal.continuous_ofReal.continuousAt.comp h1
    exact ENNReal.Tendsto.mul_const (h2.tendsto.mono_left nhdsWithin_le_nhds) (Or.inr hlamfin)
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hρ)] with w hw1 hw2
  exact key w hw2 hw1
lemma tangent_scaling_lt_top
    (hd : 0 < d) (ht : 0 < t) (hr₀ : 0 < r₀) {P : Set (EuclideanSpace ℝ (Fin n))}
    (ha : a ∈ P)
    (hlower : ∀ y ∈ P, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hlam : Tendsto (fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) atTop (𝓝 lam))
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν) :
    lam ≠ ∞ := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have hcompact := hb.1 (closedBall 0 1) (isCompact_closedBall _ _)
  have hsmall : ∀ᶠ i in atTop, rs i < r₀ := hr0.eventually_lt_const hr₀
  have h3 : ∀ᶠ i in atTop,
      ENNReal.ofReal (t * d) * (cs i * ENNReal.ofReal (rs i ^ s))
        ≤ (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall 0 1) := by
    filter_upwards [hsmall] with i hsm
    rw [blowUp_smul_apply_closedBall μ a 0 (hrpos i) (cs i) 1, smul_zero, add_zero, mul_one]
    calc ENNReal.ofReal (t * d) * (cs i * ENNReal.ofReal (rs i ^ s))
        = cs i * ENNReal.ofReal (t * d * rs i ^ s) := by
          rw [show t * d * rs i ^ s = (t * d) * rs i ^ s from rfl,
            ENNReal.ofReal_mul (mul_nonneg ht.le hd.le)]
          ring
      _ ≤ cs i * μ (closedBall a (rs i)) := by
          gcongr
          exact hlower a ha _ (hrpos i) hsm
  have hlim : Tendsto
      (fun i ↦ ENNReal.ofReal (t * d) * (cs i * ENNReal.ofReal (rs i ^ s))) atTop
      (𝓝 (ENNReal.ofReal (t * d) * lam)) :=
    ENNReal.Tendsto.const_mul hlam (Or.inr ENNReal.ofReal_ne_top)
  have hle : ENNReal.ofReal (t * d) * lam ≤ ν (closedBall 0 1) := by
    calc ENNReal.ofReal (t * d) * lam
        = liminf (fun i ↦ ENNReal.ofReal (t * d) *
            (cs i * ENNReal.ofReal (rs i ^ s))) atTop := hlim.liminf_eq.symm
      _ ≤ liminf (fun i ↦
            (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall 0 1)) atTop :=
          liminf_le_liminf h3
      _ ≤ limsup (fun i ↦
            (cs i • Measure.map (blowUpMap a (rs i)) μ) (closedBall 0 1)) atTop :=
          liminf_le_limsup
      _ ≤ ν (closedBall 0 1) := hcompact
  intro hlamtop
  rw [hlamtop] at hle
  rw [ENNReal.mul_top (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)] at hle
  exact (regular_measure_closedBall_lt_top hν 0 1).ne (top_le_iff.mp hle)
lemma tangent_scaling_pos
    (hd : 0 < d) (hr₀ : 0 < r₀) {P : Set (EuclideanSpace ℝ (Fin n))}
    (ha : a ∈ P)
    (hupper : ∀ y ∈ P, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hlam : Tendsto (fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) atTop (𝓝 lam))
    (hν0 : ν ≠ 0)
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν) :
    0 < lam := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  obtain ⟨R, hR1, hRpos⟩ := exists_ball_pos_of_ne_zero hν0
  have hRpos' : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR1
  have hopen := hb.2 (ball 0 R) isOpen_ball
  have hsmall : ∀ᶠ i in atTop, rs i * R < r₀ := by
    have h0 : Tendsto (fun i ↦ rs i * R) atTop (𝓝 0) := by simpa using hr0.mul_const R
    exact h0.eventually_lt_const hr₀
  have h3 : ∀ᶠ i in atTop,
      (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball 0 R)
        ≤ ENNReal.ofReal (d * R ^ s) * (cs i * ENNReal.ofReal (rs i ^ s)) := by
    filter_upwards [hsmall] with i hsm
    rw [blowUp_smul_apply_ball μ a 0 (hrpos i) (cs i) R, smul_zero, add_zero]
    calc cs i * μ (ball a (rs i * R))
        ≤ cs i * μ (closedBall a (rs i * R)) := by
          gcongr
          exact ball_subset_closedBall
      _ ≤ cs i * ENNReal.ofReal (d * (rs i * R) ^ s) := by
          gcongr
          exact hupper a ha _ (mul_pos (hrpos i) hRpos') hsm
      _ = ENNReal.ofReal (d * R ^ s) * (cs i * ENNReal.ofReal (rs i ^ s)) := by
          rw [ofReal_mul_rpow_mul hd.le hRpos'.le (hrpos i).le]
          ring
  have hlim : Tendsto
      (fun i ↦ ENNReal.ofReal (d * R ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))) atTop
      (𝓝 (ENNReal.ofReal (d * R ^ s) * lam)) :=
    ENNReal.Tendsto.const_mul hlam (Or.inr ENNReal.ofReal_ne_top)
  have hle : ν (ball 0 R) ≤ ENNReal.ofReal (d * R ^ s) * lam := by
    calc ν (ball 0 R)
        ≤ liminf (fun i ↦
            (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball 0 R)) atTop := hopen
      _ ≤ liminf (fun i ↦ ENNReal.ofReal (d * R ^ s) *
            (cs i * ENNReal.ofReal (rs i ^ s))) atTop := liminf_le_liminf h3
      _ = ENNReal.ofReal (d * R ^ s) * lam := hlim.liminf_eq
  have hnonneg : (0 : ℝ≥0∞) ≤ lam := by exact zero_le
  rcases eq_or_lt_of_le hnonneg with h | h
  · have hle_zero : ν (ball 0 R) ≤ 0 := by
      have hfactor : ENNReal.ofReal (d * R ^ s) * lam = 0 := by
        rw [← h, mul_zero]
      simpa [hfactor] using hle
    exact absurd (le_antisymm hle_zero (by exact zero_le)) hRpos.ne'
  · exact h
end Engine
section Doubling
variable {s d t r₀ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)}
lemma limsup_ball_ratio_lt_top_of_uniform
    (hd : 0 < d) (ht : 0 < t) (hr₀ : 0 < r₀) (ha : a ∈ Measure.support μ)
    (hupper : ∀ y ∈ Measure.support μ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    (hlower : ∀ y ∈ Measure.support μ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ)) :
    limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞ := by
  set K : ℝ := (4 : ℝ) ^ s / t with hK
  have hKpos : 0 < K := by
    apply div_pos _ ht
    exact Real.rpow_pos_of_pos (by norm_num) s
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      μ (ball a (2 * ρ)) / μ (ball a ρ) ≤ ENNReal.ofReal K := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r₀ / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    filter_upwards [h1, h2] with ρ hρ hρ'
    have hρ2 : (0 : ℝ) < 2 * ρ := by linarith
    have hρhalf : (0 : ℝ) < ρ / 2 := by linarith
    have hkey : μ (ball a (2 * ρ)) ≤ ENNReal.ofReal K * μ (ball a ρ) := by
      have hup : μ (ball a (2 * ρ)) ≤ ENNReal.ofReal (d * (2 * ρ) ^ s) :=
        le_trans (measure_mono ball_subset_closedBall)
          (hupper a ha _ hρ2 (by linarith))
      have hlo : ENNReal.ofReal (t * d * (ρ / 2) ^ s) ≤ μ (ball a ρ) :=
        le_trans (hlower a ha _ hρhalf (by linarith))
          (measure_mono (closedBall_subset_ball (by linarith)))
      have hid : d * (2 * ρ) ^ s = K * (t * d * (ρ / 2) ^ s) := by
        have h4 : (2 : ℝ) * ρ = 4 * (ρ / 2) := by ring
        rw [h4, Real.mul_rpow (by norm_num) hρhalf.le, hK]
        field_simp
      calc μ (ball a (2 * ρ)) ≤ ENNReal.ofReal (d * (2 * ρ) ^ s) := hup
        _ = ENNReal.ofReal K * ENNReal.ofReal (t * d * (ρ / 2) ^ s) := by
            rw [hid, ENNReal.ofReal_mul hKpos.le]
        _ ≤ ENNReal.ofReal K * μ (ball a ρ) := by gcongr
    exact ENNReal.div_le_of_le_mul hkey
  exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) hev) ENNReal.ofReal_lt_top
end Doubling
section DensityPoint
variable {s p q r₀ : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)} {rs : ℕ → ℝ} {cs : ℕ → ℝ≥0∞}
  {B : Set (EuclideanSpace ℝ (Fin n))}
end DensityPoint
end
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
end
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
theorem mattila_14_7_4 {s d t r₀ : ℝ} (hd : 0 < d) (ht : 0 < t) (hr₀ : 0 < r₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    (hbounds : ∀ y ∈ Measure.support μ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) ∧
        μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ Measure.support μ) :
    (∃ ν, IsTangentMeasure μ ν a) ∧
      ∀ ν, IsTangentMeasure μ ν a →
        ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
          ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
            ENNReal.ofReal t * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ) ∧
              ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
  have hupper : ∀ y ∈ Measure.support μ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).2
  have hlower : ∀ y ∈ Measure.support μ, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).1
  have hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞ :=
    limsup_ball_ratio_lt_top_of_uniform hd ht hr₀ ha hupper hlower
  constructor
  · obtain ⟨φ, ν, -, htan, -⟩ :=
      exists_subseq_blowUp_weaklyConverges_tangentMeasure μ hμ a ha hdoub
        (fun i ↦ 1 / ((i : ℝ) + 1)) (fun i ↦ by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨ν, htan⟩
  · rintro ν ⟨hν, hν0, rs, cs, hrpos, hcpos, hcfin, hr0, hconv⟩
    obtain ⟨lam, -, φ, hφ, hlam⟩ := (isCompact_univ (X := ℝ≥0∞)).tendsto_subseq
      (x := fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) (fun i ↦ mem_univ _)
    have hrpos' : ∀ j, 0 < rs (φ j) := fun j ↦ hrpos _
    have hr0' : Tendsto (fun j ↦ rs (φ j)) atTop (𝓝 0) := hr0.comp hφ.tendsto_atTop
    have hconv' : Measure.WeaklyConverges
        (fun j ↦ cs (φ j) • Measure.map (blowUpMap a (rs (φ j))) μ) ν :=
        hconv.comp hφ.tendsto_atTop
    have hseq' : ∀ j, Measure.Regular (cs (φ j) • Measure.map (blowUpMap a (rs (φ j))) μ) :=
      fun j ↦ regular_smul_map_blowUp hμ a (hrpos _).ne' (hcfin _)
    have hlamfin : lam ≠ ∞ :=
      tangent_scaling_lt_top hd ht hr₀ ha hlower hrpos' hr0' hlam hseq' hν hconv'
    have hlampos : 0 < lam :=
      tangent_scaling_pos hd hr₀ ha hupper hrpos' hr0' hlam hν0 hseq' hν hconv'
    refine ⟨ENNReal.ofReal d * lam, ?_, ?_, ?_⟩
    · exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hd).ne' hlampos.ne'
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlamfin
    · intro x hx ρ hρ
      have hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∃ y ∈ Measure.support μ, dist y (a + rs (φ j) • x) < rs (φ j) * ε :=
        fun ε hε ↦ tangent_exists_nearby_support_point hrpos' hseq' hν hconv' hx hε
      have hup := tangent_closedBall_le hd.le hr₀ hupper hrpos' hr0' hlam hlamfin hseq' hν hconv'
        hnear hρ
      have hlo := le_tangent_closedBall hd.le ht.le hr₀ hlower hrpos' hr0' hlam hlamfin
        hseq' hν hconv' hnear hρ
      constructor
      · refine le_trans (le_of_eq ?_) hlo
        rw [ENNReal.ofReal_mul (mul_nonneg ht.le hd.le), ENNReal.ofReal_mul ht.le]
        ring
      · refine le_trans hup (le_of_eq ?_)
        rw [ENNReal.ofReal_mul hd.le]
        ring
end
end
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
def IsSUniform (s : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < s ∧ ν.Regular ∧ ν ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → ν (closedBall x r) = ENNReal.ofReal (c * r ^ s)
namespace SUniformAux
lemma measure_le_mul_of_closedBall_le {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ₁]
    [μ₂.OuterRegular] {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKtop : K ≠ ∞)
    (S : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∀ x ∈ S, ∀ δ > 0, ∃ r ∈ Ioo 0 δ, μ₁ (closedBall x r) ≤ K * μ₂ (closedBall x r)) :
    μ₁ S ≤ K * μ₂ S := by
  have hU : ∀ U, S ⊆ U → IsOpen U → μ₁ S ≤ K * μ₂ U := by
    intro U hSU hUo
    have hR : ∀ x ∈ S, ∃ ε > 0, ball x ε ⊆ U := fun x hx ↦ Metric.isOpen_iff.1 hUo x (hSU hx)
    choose! R hRpos hRU using hR
    obtain ⟨t, r, htc, htS, hr, hnull, hdisj⟩ :=
      Besicovitch.exists_disjoint_closedBall_covering_ae μ₁
        (fun x ↦ {ρ | μ₁ (closedBall x ρ) ≤ K * μ₂ (closedBall x ρ)}) S
        (fun x hx δ hδ ↦ by
          obtain ⟨ρ, hρ, hρK⟩ := h x hx δ hδ
          exact ⟨ρ, hρK, hρ⟩) R hRpos
    have hsub : ⋃ x ∈ t, closedBall x (r x) ⊆ U := by
      refine iUnion₂_subset fun x hx ↦ ?_
      exact (closedBall_subset_ball (hr x hx).2.2).trans (hRU x (htS hx))
    calc μ₁ S ≤ μ₁ (S \ ⋃ x ∈ t, closedBall x (r x)) + μ₁ (⋃ x ∈ t, closedBall x (r x)) := by
          refine (measure_mono ?_).trans (measure_union_le _ _)
          intro y hy
          by_cases hy' : y ∈ ⋃ x ∈ t, closedBall x (r x)
          · exact Or.inr hy'
          · exact Or.inl ⟨hy, hy'⟩
      _ = ∑' x : t, μ₁ (closedBall x (r x)) := by
          rw [hnull, zero_add, measure_biUnion htc hdisj fun _ _ ↦ measurableSet_closedBall]
      _ ≤ ∑' x : t, K * μ₂ (closedBall x (r x)) := ENNReal.tsum_le_tsum fun x ↦ (hr x x.2).1
      _ = K * μ₂ (⋃ x ∈ t, closedBall x (r x)) := by
          rw [ENNReal.tsum_mul_left, measure_biUnion htc hdisj fun _ _ ↦ measurableSet_closedBall]
      _ ≤ K * μ₂ U := by gcongr
  rw [mul_comm, ← ENNReal.div_le_iff hK0 hKtop, Set.measure_eq_iInf_isOpen S μ₂]
  refine le_iInf fun U ↦ le_iInf fun hSU ↦ le_iInf fun hUo ↦ ?_
  rw [ENNReal.div_le_iff hK0 hKtop, mul_comm]
  exact hU U hSU hUo
lemma volume_closedBall_eq (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin]
lemma isSUniform_of_isTangentMeasure {s : ℝ} {ν lam : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ν.support)
    (htan : IsTangentMeasure ν lam a) :
    IsSUniform s lam ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ lam.support := by
  obtain ⟨hs, hreg, -, c, hc, hball⟩ := hν
  have hbounds : ∀ y ∈ ν.support, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ENNReal.ofReal (1 * c * ρ ^ s) ≤ ν (closedBall y ρ) ∧
        ν (closedBall y ρ) ≤ ENNReal.ofReal (c * ρ ^ s) := by
    intro y hy ρ hρ _
    rw [hball y hy ρ hρ, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨-, htan'⟩ := mattila_14_7_4 hc one_pos one_pos ν hreg hbounds a ha
  obtain ⟨c', hc'0, hc'top, hc'⟩ := htan' lam htan
  have hdoub := limsup_ball_ratio_lt_top_of_uniform hc one_pos one_pos ha
    (fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).2) (fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).1)
  refine ⟨⟨hs, htan.1, htan.2.1, c'.toReal, ENNReal.toReal_pos hc'0.ne' hc'top, ?_⟩,
    zero_mem_support_of_isTangentMeasure ν lam hreg a ha hdoub htan⟩
  intro x hx r hr
  obtain ⟨h1, h2⟩ := hc' x hx r hr
  rw [ENNReal.ofReal_one, one_mul] at h1
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc'top]
  exact le_antisymm h2 h1
lemma exists_isTangentMeasure {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ν.support) :
    ∃ lam, IsTangentMeasure ν lam a := by
  obtain ⟨-, hreg, -, c, hc, hball⟩ := hν
  have hbounds : ∀ y ∈ ν.support, ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ENNReal.ofReal (1 * c * ρ ^ s) ≤ ν (closedBall y ρ) ∧
        ν (closedBall y ρ) ≤ ENNReal.ofReal (c * ρ ^ s) := by
    intro y hy ρ hρ _
    rw [hball y hy ρ hρ, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  exact (mattila_14_7_4 hc one_pos one_pos ν hreg hbounds a ha).1
lemma not_isSUniform_of_lt {s : ℝ} (hs : (n : ℝ) < s) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    ¬ IsSUniform s ν := by
  rintro ⟨hs, hreg, hne, c, hc, hball⟩
  let _ : ν.Regular := hreg
  apply hne
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hω
  have hω0 : ω ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
  have hR : ∀ R : ℝ, ν (ball 0 R) = 0 := by
    intro R
    have hfinvol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≠ ∞ := measure_ball_lt_top.ne
    have hle : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ∞ →
        ν (ball 0 R ∩ ν.support) ≤ ε * volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
      intro ε hε0 hεtop
      refine (measure_le_mul_of_closedBall_le hε0 hεtop _ ?_).trans
        (by gcongr; exact inter_subset_left)
      intro x hx δ hδ
      have hεω : 0 < (ε * ω).toReal :=
        ENNReal.toReal_pos (mul_ne_zero hε0 hω0) (ENNReal.mul_ne_top hεtop hωtop)
      have htend : Tendsto (fun r : ℝ ↦ c * r ^ (s - n)) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuousAt_rpow_const 0 (s - n) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at h
        simpa using (h.mono_left nhdsWithin_le_nhds).const_mul c
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (s - n) < (ε * ω).toReal ∧ r ∈ Ioo 0 δ :=
        (htend.eventually (gt_mem_nhds hεω)).and (Ioo_mem_nhdsGT hδ)
      obtain ⟨r, hr1, hr2⟩ := hev.exists
      refine ⟨r, hr2, ?_⟩
      rw [hball x hx.2 r hr2.1, volume_closedBall_eq x hr2.1.le]
      have hle' : c * r ^ s ≤ (ε * ω).toReal * r ^ n := by
        have : r ^ s = r ^ (s - n) * r ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr2.1]; ring_nf
        rw [this, ← mul_assoc]
        have : (0 : ℝ) ≤ r ^ n := by have := hr2.1.le; positivity
        gcongr
      calc ENNReal.ofReal (c * r ^ s) ≤ ENNReal.ofReal ((ε * ω).toReal * r ^ n) :=
            ENNReal.ofReal_le_ofReal hle'
        _ = ε * (ENNReal.ofReal (r ^ n) * ω) := by
            rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (ENNReal.mul_ne_top hεtop hωtop)]
            ring
    have h0 : ν (ball 0 R ∩ ν.support) = 0 := by
      have htend : Tendsto (fun k : ℕ ↦ (k : ℝ≥0∞)⁻¹ *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) R)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hfinvol)
      refine le_antisymm (ge_of_tendsto htend ?_) (by simp)
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact hle _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
        (ENNReal.inv_ne_top.2 (by exact_mod_cast (show k ≠ 0 by omega)))
    rwa [measure_inter_conull Measure.measure_compl_support] at h0
  have hsub : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ k : ℕ, ball 0 ((k : ℝ) + 1) := by
    intro x _
    obtain ⟨k, hk⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.2 ⟨k, by simp only [mem_ball]; linarith⟩
  exact Measure.measure_univ_eq_zero.mp
    (le_antisymm ((measure_mono hsub).trans_eq (measure_iUnion_null fun k ↦ hR _)) (by simp))
lemma measure_open_eq_zero_of_isTangentMeasure {μ lam : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) {a : EuclideanSpace ℝ (Fin n)} (htan : IsTangentMeasure μ lam a)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : IsOpen G)
    (hsmall : ∃ ρ > 0, ∀ r : ℝ, 0 < r → r < ρ → ∀ z ∈ μ.support, blowUpMap a r z ∉ G) :
    lam G = 0 := by
  obtain ⟨ρ, hρ, hsm⟩ := hsmall
  obtain ⟨hlam, -, r, c, hr, -, hcfin, hr0, hconv⟩ := htan
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ lam
    (fun i ↦ regular_smul_map_blowUp hμ a (hr i).ne' (hcfin i)) hlam).mp hconv
  have hopen := hb.2 G hG
  have hev : ∀ᶠ k in atTop, (c k • μ.map (blowUpMap a (r k))) G = (fun _ ↦ (0 : ℝ≥0∞)) k := by
    filter_upwards [hr0.eventually (gt_mem_nhds hρ)] with k hk
    rw [Measure.smul_apply, Measure.map_apply (measurable_blowUpMap a _) hG.measurableSet,
      smul_eq_mul, measure_eq_zero_of_disjoint_support (V := blowUpMap a (r k) ⁻¹' G)
        (fun y hy hys ↦ hsm (r k) (hr k) hk y hys hy), mul_zero]
  have hlim : liminf (fun k ↦ (c k • μ.map (blowUpMap a (r k))) G) atTop = 0 := by
    rw [liminf_congr hev, liminf_const]
  exact le_antisymm (hopen.trans hlim.le) (by simp)
lemma exists_halfSpace {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsSUniform s ν)
    (hspt : ν.support ≠ univ) :
    ∃ (e : EuclideanSpace ℝ (Fin n)) (lam : Measure (EuclideanSpace ℝ (Fin n))),
      e ≠ 0 ∧ IsSUniform s lam ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ lam.support ∧
      lam.support ⊆ {x | 0 ≤ inner ℝ x e} := by
  obtain ⟨-, hreg, hne, -⟩ := id hν
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 hspt
  have hsptne : ν.support.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    apply hne
    have h0 := Measure.measure_compl_support (μ := ν)
    rw [h, compl_empty] at h0
    exact Measure.measure_univ_eq_zero.mp h0
  obtain ⟨y, hy, hdist⟩ := Measure.isClosed_support.exists_infDist_eq_dist hsptne z
  have hd : 0 < dist z y := by
    rw [← hdist]
    exact (Measure.isClosed_support.notMem_iff_infDist_pos hsptne).1 hz
  have hhole : ∀ p, dist p z < dist z y → p ∉ ν.support := by
    intro p hp
    apply Metric.notMem_of_dist_lt_infDist (x := z)
    rw [hdist, dist_comm]
    exact hp
  set e := y - z with he_def
  have hnorm_e : ‖e‖ = dist z y := by rw [he_def, ← dist_eq_norm, dist_comm]
  have he : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm_e
    linarith
  obtain ⟨lam, htan⟩ := exists_isTangentMeasure hν hy
  obtain ⟨hlam, h0⟩ := isSUniform_of_isTangentMeasure hν hy htan
  refine ⟨e, lam, he, hlam, h0, ?_⟩
  intro x hx
  by_contra hneg
  simp only [mem_ofPred_eq, not_le] at hneg
  set η := -inner ℝ x e with hη
  have hηpos : 0 < η := by linarith
  have henorm : 0 < ‖e‖ := norm_pos_iff.2 he
  set ε := η / (2 * ‖e‖) with hε
  have hεpos : 0 < ε := by positivity
  set M := ‖x‖ + ε with hM
  have hMnn : 0 ≤ M := by positivity
  have hzero : lam (ball x ε) = 0 := by
    refine measure_open_eq_zero_of_isTangentMeasure hreg htan isOpen_ball
      ⟨η / (M ^ 2 + 1), by positivity, fun r hr hrρ p hp hpG ↦ ?_⟩
    set w := blowUpMap y r p with hw
    have hp_eq : p - z = e + r • w := by
      rw [hw, blowUpMap, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, he_def]
      abel
    have hwx : ‖w - x‖ < ε := by rw [← dist_eq_norm]; exact hpG
    have hwM : ‖w‖ ≤ M := by
      have := norm_le_norm_add_norm_sub' w x
      rw [hM]
      linarith
    have hinner : inner ℝ e w ≤ -η / 2 := by
      have h1 : inner ℝ e w = inner ℝ x e + inner ℝ (w - x) e := by
        have k1 := inner_sub_left (𝕜 := ℝ) w x e
        have k2 := real_inner_comm e w
        linarith
      have h2 : inner ℝ (w - x) e ≤ ‖w - x‖ * ‖e‖ := real_inner_le_norm _ _
      have h3 : ‖w - x‖ * ‖e‖ ≤ ε * ‖e‖ := by gcongr
      have h4 : ε * ‖e‖ = η / 2 := by rw [hε]; field_simp
      linarith
    have hsq : ‖p - z‖ ^ 2 < (dist z y) ^ 2 := by
      rw [hp_eq, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hnorm_e]
      have hrM : r * M ^ 2 < η := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < M ^ 2 + 1)).1 hrρ
        nlinarith
      have hw2 : ‖w‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwM 2
      have k1 : r * inner ℝ e w ≤ r * (-η / 2) := mul_le_mul_of_nonneg_left hinner hr.le
      have k2 : (r * ‖w‖) ^ 2 ≤ r ^ 2 * M ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hw2 (sq_nonneg r)
      have k3 : r ^ 2 * M ^ 2 < r * η := by
        have := mul_lt_mul_of_pos_left hrM hr
        nlinarith
      linarith
    have hlt : dist p z < dist z y := by
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hd.le hsq
    exact hhole p hlt hp
  exact ((Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hεpos)).ne' hzero
lemma measure_singleton_eq_zero {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) (x : EuclideanSpace ℝ (Fin n)) : ν {x} = 0 := by
  obtain ⟨hs, -, -, c, hc, hball⟩ := hν
  by_cases hx : x ∈ ν.support
  · have htend : Tendsto (fun ρ : ℝ ↦ ENNReal.ofReal (c * ρ ^ s)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
      rw [Real.zero_rpow hs.ne'] at h
      have h2 : Tendsto (fun ρ : ℝ ↦ c * ρ ^ s) (𝓝[>] 0) (𝓝 (c * 0)) :=
        (h.mono_left nhdsWithin_le_nhds).const_mul c
      rw [mul_zero] at h2
      convert (ENNReal.continuous_ofReal.tendsto 0).comp h2 using 1
      · funext ρ
        rfl
      · simp
    refine le_antisymm (ge_of_tendsto htend ?_) (by simp)
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [← hball x hx ρ hρ]
    exact measure_mono (by simpa using (mem_closedBall_self hρ.le : x ∈ closedBall x ρ))
  · exact measure_eq_zero_of_disjoint_support (fun y hy ↦ by rw [mem_singleton_iff.1 hy]; exact hx)
lemma measure_closedBall_eq_of_mem_support {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support)
    (hy : y ∈ ν.support) (t : ℝ) : ν (closedBall x t) = ν (closedBall y t) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [closedBall_eq_empty.2 ht, closedBall_eq_empty.2 ht]
  · rw [closedBall_zero, closedBall_zero, measure_singleton_eq_zero hν,
      measure_singleton_eq_zero hν]
  · obtain ⟨-, -, -, c, -, hball⟩ := hν
    rw [hball x hx t ht, hball y hy t ht]
lemma setIntegral_comp_dist_eq {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ν.support)
    (hy : y ∈ ν.support) (r : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ z in closedBall y r, g (dist z y) ∂ν = ∫ z in closedBall x r, g (dist z x) ∂ν := by
  let _ : ν.Regular := hν.2.1
  have hmeas : ∀ p : EuclideanSpace ℝ (Fin n), Measurable (fun z ↦ dist z p) :=
    fun p ↦ (continuous_id.dist continuous_const).measurable
  have _ : IsFiniteMeasure (ν.restrict (closedBall y r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hmapeq : (ν.restrict (closedBall y r)).map (fun z ↦ dist z y) =
      (ν.restrict (closedBall x r)).map (fun z ↦ dist z x) := by
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [Measure.map_apply (hmeas y) measurableSet_Iic, Measure.map_apply (hmeas x) measurableSet_Iic,
      Measure.restrict_apply (measurableSet_Iic.preimage (hmeas y)),
      Measure.restrict_apply (measurableSet_Iic.preimage (hmeas x))]
    have hpre : ∀ p : EuclideanSpace ℝ (Fin n),
        (fun z ↦ dist z p) ⁻¹' Iic t ∩ closedBall p r = closedBall p (min t r) := by
      intro p
      ext z
      simp
    rw [hpre, hpre, measure_closedBall_eq_of_mem_support hν hy hx]
  rw [← integral_map (hmeas y).aemeasurable hg.aestronglyMeasurable,
    ← integral_map (hmeas x).aemeasurable hg.aestronglyMeasurable, hmapeq]
lemma support_subset_of_integral_inner_eq_zero {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {e : EuclideanSpace ℝ (Fin n)}
    (hH : ν.support ⊆ {x | 0 ≤ inner ℝ x e})
    (h : ∀ r : ℝ, 0 < r → ∫ z in closedBall 0 r, inner ℝ z e ∂ν = 0) :
    ν.support ⊆ {x | inner ℝ x e = 0} := by
  let _ : ν.Regular := hν.2.1
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < inner ℝ x₀ e := lt_of_le_of_ne (hH hx₀) (Ne.symm hne)
  set r := ‖x₀‖ + 1 with hr
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ inner ℝ z e :=
    continuous_id.inner continuous_const
  have hint : IntegrableOn (fun z ↦ inner ℝ z e) (closedBall 0 r) ν :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hnn : 0 ≤ᵐ[ν.restrict (closedBall 0 r)] fun z ↦ inner ℝ z e := by
    refine ae_restrict_of_ae ?_
    have : ∀ᵐ z ∂ν, z ∈ ν.support := mem_ae_iff.2 Measure.measure_compl_support
    filter_upwards [this] with z hz using hH hz
  have hzero := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hint).1 (h r (by positivity))
  set U := ball (0 : EuclideanSpace ℝ (Fin n)) r ∩ {z | inner ℝ x₀ e / 2 < inner ℝ z e} with hU
  have hUopen : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const hcont)
  have hxU : x₀ ∈ U := ⟨by rw [mem_ball_zero_iff]; linarith, by
    simp only [mem_ofPred_eq]; linarith⟩
  have hUpos : 0 < ν U := (Measure.mem_support_iff_forall x₀).1 hx₀ U (hUopen.mem_nhds hxU)
  have hU0 : ν U = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_closedBall, ae_iff] at hzero
    refine measure_mono_null (fun z hz ↦ ?_) hzero
    simp only [mem_ofPred_eq, Classical.not_imp, Pi.zero_apply]
    refine ⟨ball_subset_closedBall hz.1, ?_⟩
    have := hz.2
    simp only [mem_ofPred_eq] at this
    linarith
  exact hUpos.ne' hU0
lemma support_tangent_subset_of_estimate {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) {m : EuclideanSpace ℝ (Fin n)} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hest : ∀ y ∈ ν.support, ‖y‖ ≤ δ → |inner ℝ y m| ≤ C * ‖y‖ ^ 2)
    {lam : Measure (EuclideanSpace ℝ (Fin n))} (htan : IsTangentMeasure ν lam 0) :
    lam.support ⊆ {x | inner ℝ x m = 0} := by
  intro x hx
  by_contra hne
  have hxm : 0 < |inner ℝ x m| := abs_pos.2 hne
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set η := |inner ℝ x m| / (2 * ‖x‖) with hη
  have hηpos : 0 < η := by positivity
  set R := ‖x‖ + 1 with hR
  have hRpos : 0 < R := by positivity
  set G := {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < R} ∩ {z | η * ‖z‖ < |inner ℝ z m|} with hG
  have hGopen : IsOpen G :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const).abs)
  have hxG : x ∈ G := by
    refine ⟨by simp only [mem_ofPred_eq]; linarith, ?_⟩
    simp only [mem_ofPred_eq]
    have : η * ‖x‖ = |inner ℝ x m| / 2 := by rw [hη]; field_simp
    linarith
  have hzero : lam G = 0 := by
    refine measure_open_eq_zero_of_isTangentMeasure hν.2.1 htan hGopen
      ⟨min (δ / R) (η / (C * R + 1)), by positivity, fun r hr hrρ z hz hzG ↦ ?_⟩
    have hT : blowUpMap 0 r z = r⁻¹ • z := by simp [blowUpMap]
    rw [hT] at hzG
    obtain ⟨h1, h2⟩ := hzG
    simp only [mem_ofPred_eq, norm_smul, real_inner_smul_left, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, abs_mul] at h1 h2
    have hr1 : r < δ / R := lt_of_lt_of_le hrρ (min_le_left _ _)
    have hr2 : r < η / (C * R + 1) := lt_of_lt_of_le hrρ (min_le_right _ _)
    have hz1 : ‖z‖ < r * R := by
      rw [inv_mul_lt_iff₀ hr] at h1
      exact h1
    have hz2 : η * ‖z‖ < |inner ℝ z m| := by
      have h2' : r⁻¹ * (η * ‖z‖) < r⁻¹ * |inner ℝ z m| := by
        convert h2 using 1; ring
      exact lt_of_mul_lt_mul_left h2' (inv_nonneg.2 hr.le)
    have hzδ : ‖z‖ ≤ δ := by
      have := (lt_div_iff₀ hRpos).1 hr1
      linarith
    have hest' := hest z hz hzδ
    have hCr : C * (r * R) ≤ η := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < C * R + 1)).1 hr2
      nlinarith
    have hzn : 0 ≤ ‖z‖ := norm_nonneg z
    have : C * ‖z‖ ^ 2 ≤ η * ‖z‖ := by
      have h3 : C * ‖z‖ ≤ C * (r * R) := mul_le_mul_of_nonneg_left hz1.le hC
      nlinarith
    linarith
  exact ((Measure.mem_support_iff_forall x).1 hx G (hGopen.mem_nhds hxG)).ne' hzero
lemma rpow_add_sub_rpow_le {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → (r + t) ^ s - r ^ s ≤ L * t := by
  refine ⟨s * (r ^ (s - 1) + (2 * r) ^ (s - 1)), by positivity, fun t ht0 htr ↦ ?_⟩
  have key := (convex_Icc r (2 * r)).image_sub_le_mul_sub_of_deriv_le (f := fun x : ℝ ↦ x ^ s)
    (C := s * (r ^ (s - 1) + (2 * r) ^ (s - 1)))
    (fun x _ ↦ (Real.continuousAt_rpow_const x s (Or.inr hs.le)).continuousWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      exact (Real.differentiableAt_rpow_const_of_ne s (by linarith [hx.1])).differentiableWithinAt)
    (by
      rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [Real.deriv_rpow_const]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      rcases le_total 0 (s - 1) with h | h
      · have := Real.rpow_le_rpow hx0.le hx.2.le h
        have : 0 ≤ r ^ (s - 1) := by positivity
        linarith
      · have := Real.rpow_le_rpow_of_nonpos hr hx.1.le h
        have : 0 ≤ (2 * r) ^ (s - 1) := by positivity
        linarith)
    r ⟨le_rfl, by linarith⟩ (r + t) ⟨by linarith, by linarith⟩ (by linarith)
  simpa using key
lemma abs_inner_integral_le {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : IsSUniform s ν) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ν.support) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ ν.support, ‖y‖ ≤ r →
      |inner ℝ y (∫ z in closedBall 0 r, z ∂ν)| ≤ C * ‖y‖ ^ 2 := by
  let _ : ν.Regular := hν.2.1
  obtain ⟨hs, -, -, c, hc, hball⟩ := id hν
  obtain ⟨L, hL0, hL⟩ := rpow_add_sub_rpow_le hs hr
  set B0 := closedBall (0 : EuclideanSpace ℝ (Fin n)) r with hB0
  refine ⟨ν.real B0 + 3 * r * c * L, add_nonneg measureReal_nonneg (by positivity),
    fun y hy hyr ↦ ?_⟩
  set t := ‖y‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg y
  set By := closedBall y r with hBy
  set fy : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ r ^ 2 - ‖z - y‖ ^ 2 with hfy
  have hfyc : Continuous fy := by fun_prop
  have hint : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, Continuous f → IntegrableOn f K ν :=
    fun K hK f hf ↦ hf.continuousOn.integrableOn_compact hK
  have hK0 : IsCompact B0 := isCompact_closedBall _ _
  have hKy : IsCompact By := isCompact_closedBall _ _
  have hreal : ∀ p ∈ ν.support, ∀ ρ : ℝ, 0 < ρ → ν.real (closedBall p ρ) = c * ρ ^ s := by
    intro p hp ρ hρ
    rw [measureReal_def, hball p hp ρ hρ, ENNReal.toReal_ofReal (by positivity)]
  have hex5 : ∫ z in By, fy z ∂ν = ∫ z in B0, (r ^ 2 - ‖z‖ ^ 2) ∂ν := by
    have := setIntegral_comp_dist_eq hν h0 hy r (g := fun u ↦ r ^ 2 - u ^ 2) (by fun_prop)
    simpa [dist_eq_norm] using this
  have hm : inner ℝ y (∫ z in B0, z ∂ν) = ∫ z in B0, inner ℝ y z ∂ν :=
    (integral_inner (continuous_id.continuousOn.integrableOn_compact hK0) y).symm
  have hpt : ∀ z, 2 * inner ℝ y z = t ^ 2 + fy z - (r ^ 2 - ‖z‖ ^ 2) := by
    intro z
    have h1 := norm_sub_sq_real z y
    have h2 := real_inner_comm y z
    simp only [hfy]
    linarith
  have h2 : 2 * ∫ z in B0, inner ℝ y z ∂ν =
      t ^ 2 * ν.real B0 + ∫ z in B0, fy z ∂ν - ∫ z in By, fy z ∂ν := by
    rw [hex5, ← integral_const_mul]
    simp_rw [hpt]
    rw [integral_sub (hint _ hK0 (fun a ↦ t ^ 2 + fy a) (continuous_const.add hfyc))
        (hint _ hK0 (fun a ↦ r ^ 2 - ‖a‖ ^ 2) (by fun_prop)),
      integral_add (hint _ hK0 (fun _ ↦ t ^ 2) continuous_const) (hint _ hK0 fy hfyc),
      setIntegral_const,
      smul_eq_mul]
    ring
  have hsplit0 := integral_inter_add_sdiff (μ := ν) (f := fy) (s := B0) (t := By)
    measurableSet_closedBall (hint _ hK0 _ hfyc)
  have hsplity := integral_inter_add_sdiff (μ := ν) (f := fy) (s := By) (t := B0)
    measurableSet_closedBall (hint _ hKy _ hfyc)
  rw [inter_comm] at hsplity
  have hbd1 : ∀ z ∈ B0 \ By, ‖fy z‖ ≤ 3 * r * t := by
    rintro z ⟨hz0, hzy⟩
    simp only [hB0, hBy, mem_closedBall, dist_eq_norm, sub_zero, not_le] at hz0 hzy
    have htri : ‖z - y‖ ≤ ‖z‖ + t := norm_sub_le _ _
    simp only [hfy, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg z]
  have hbd2 : ∀ z ∈ By \ B0, ‖fy z‖ ≤ 3 * r * t := by
    rintro z ⟨hzy, hz0⟩
    simp only [hB0, hBy, mem_closedBall, dist_eq_norm, sub_zero, not_le] at hz0 hzy
    have htri : ‖z‖ ≤ ‖z - y‖ + t := by
      have := norm_add_le (z - y) y
      rwa [sub_add_cancel] at this
    have hlow : r - t ≤ ‖z - y‖ := by linarith
    have hsq : (r - t) ^ 2 ≤ ‖z - y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hlow 2
    simp only [hfy, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg (z - y)]
  have hfin : ∀ S : Set (EuclideanSpace ℝ (Fin n)), ∀ p : EuclideanSpace ℝ (Fin n), ∀ ρ : ℝ,
      S ⊆ closedBall p ρ → ν S < ⊤ :=
    fun S p ρ hS ↦ (measure_mono hS).trans_lt measure_closedBall_lt_top
  have hI1 : |∫ z in B0 \ By, fy z ∂ν| ≤ 3 * r * t * ν.real (B0 \ By) := by
    have := norm_setIntegral_le_of_norm_le_const (hfin _ 0 r sdiff_subset) hbd1
    simpa [Real.norm_eq_abs] using this
  have hI2 : |∫ z in By \ B0, fy z ∂ν| ≤ 3 * r * t * ν.real (By \ B0) := by
    have := norm_setIntegral_le_of_norm_le_const (hfin _ y r sdiff_subset) hbd2
    simpa [Real.norm_eq_abs] using this
  have hmass : ∀ p q : EuclideanSpace ℝ (Fin n), p ∈ ν.support → dist q p ≤ t →
      ν.real (closedBall q r \ closedBall p r) ≤ c * L * t := by
    intro p q hp hqp
    have hsub : closedBall q r \ closedBall p r ⊆ closedBall p (r + t) \ closedBall p r :=
      sdiff_subset_sdiff_left (closedBall_subset_closedBall' (by linarith))
    have hLt := mul_le_mul_of_nonneg_left (hL t ht0 hyr) hc.le
    calc ν.real (closedBall q r \ closedBall p r)
        ≤ ν.real (closedBall p (r + t) \ closedBall p r) :=
          measureReal_mono hsub (hfin _ p (r + t) sdiff_subset).ne
      _ = ν.real (closedBall p (r + t)) - ν.real (closedBall p r) :=
          measureReal_sdiff (closedBall_subset_closedBall (by linarith)) measurableSet_closedBall
            measure_closedBall_lt_top.ne
      _ = c * (r + t) ^ s - c * r ^ s := by
          rw [hreal p hp _ (by linarith), hreal p hp r hr]
      _ ≤ c * L * t := by linarith
  have hM1 : ν.real (B0 \ By) ≤ c * L * t :=
    hmass y 0 hy (by rw [dist_zero_left])
  have hM2 : ν.real (By \ B0) ≤ c * L * t :=
    hmass 0 y h0 (by rw [dist_zero_right])
  have hrt : 0 ≤ 3 * r * t := by positivity
  have hI1' := hI1.trans (mul_le_mul_of_nonneg_left hM1 hrt)
  have hI2' := hI2.trans (mul_le_mul_of_nonneg_left hM2 hrt)
  have hkey : 2 * ∫ z in B0, inner ℝ y z ∂ν =
      t ^ 2 * ν.real B0 + ∫ z in B0 \ By, fy z ∂ν - ∫ z in By \ B0, fy z ∂ν := by
    linarith
  have hnn : 0 ≤ ν.real B0 * t ^ 2 := mul_nonneg measureReal_nonneg (sq_nonneg t)
  rw [hm, abs_le]
  have a1 := abs_le.1 hI1'
  have a2 := abs_le.1 hI2'
  constructor <;> nlinarith
lemma exists_hyperplane {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : IsSUniform s ν)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ν.support) {e : EuclideanSpace ℝ (Fin n)}
    (he : e ≠ 0) (hH : ν.support ⊆ {x | 0 ≤ inner ℝ x e}) :
    ∃ (w : EuclideanSpace ℝ (Fin n)) (lam : Measure (EuclideanSpace ℝ (Fin n))),
      w ≠ 0 ∧ IsSUniform s lam ∧ lam.support ⊆ {x | inner ℝ x w = 0} := by
  let _ : ν.Regular := hν.2.1
  by_cases hA : ∀ r : ℝ, 0 < r → ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, z ∂ν = 0
  · refine ⟨e, ν, he, hν, support_subset_of_integral_inner_eq_zero hν hH fun r hr ↦ ?_⟩
    have hi : Integrable (fun z ↦ z) (ν.restrict (closedBall 0 r)) :=
      continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have := integral_inner (𝕜 := ℝ) hi e
    simp_rw [real_inner_comm e]
    rw [this, hA r hr, inner_zero_right]
  · push Not at hA
    obtain ⟨r, hr, hm⟩ := hA
    obtain ⟨C, hC, hest⟩ := abs_inner_integral_le hν h0 hr
    obtain ⟨lam, htan⟩ := exists_isTangentMeasure hν h0
    exact ⟨_, lam, hm, (isSUniform_of_isTangentMeasure hν h0 htan).1,
      support_tangent_subset_of_estimate hν hC hr hest htan⟩
lemma exists_isSUniform_of_hyperplane {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hν : IsSUniform s ν) {w : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ≠ 0)
    (hV : ν.support ⊆ {x | inner ℝ x w = 0}) :
    ∃ ν' : Measure (EuclideanSpace ℝ (Fin n)), IsSUniform s ν' := by
  classical
  obtain ⟨hs, hreg, hne, c, hc, hball⟩ := hν
  let _ : ν.Regular := hreg
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ w)ᗮ with hVdef
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hfin : Module.finrank ℝ V = n := Submodule.finrank_orthogonal_span_singleton hw
  set L : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hfin)).repr with hL
  set f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ L (V.orthogonalProjectionOnto x) with hf
  set h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ (L.symm y : EuclideanSpace ℝ (Fin (n + 1))) with hh
  have hf_cont : Continuous f := L.continuous.comp (V.orthogonalProjectionOnto).continuous
  have hh_iso : Isometry h := isometry_subtype_coe.comp L.symm.isometry
  have hsptV : ∀ z ∈ ν.support, z ∈ V := fun z hz ↦ by
    rw [hVdef, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hV hz
  have hhf : ∀ z ∈ ν.support, h (f z) = z := by
    intro z hz
    simp only [hh, hf, LinearIsometryEquiv.symm_apply_apply]
    rw [show V.orthogonalProjectionOnto z = ⟨z, hsptV z hz⟩ from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hsptV z hz⟩]
  have hdist : ∀ z ∈ ν.support, ∀ y, dist (f z) y = dist z (h y) := by
    intro z hz y
    rw [← hh_iso.dist_eq, hhf z hz]
  set ν' := ν.map f with hν'
  have hmapply : ∀ A, MeasurableSet A → ν' A = ν (f ⁻¹' A ∩ ν.support) := by
    intro A hA
    rw [hν', Measure.map_apply hf_cont.measurable hA,
      measure_inter_conull Measure.measure_compl_support]
  have hpre_cball : ∀ y r, f ⁻¹' closedBall y r ∩ ν.support = closedBall (h y) r ∩ ν.support := by
    intro y r
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_closedBall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← hdist z h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hdist z h2], h2⟩
  have hpre_ball : ∀ y r, f ⁻¹' ball y r ∩ ν.support = ball (h y) r ∩ ν.support := by
    intro y r
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ball]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [← hdist z h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [hdist z h2], h2⟩
  have hν'ball : ∀ y r, ν' (closedBall y r) = ν (closedBall (h y) r) := by
    intro y r
    rw [hmapply _ measurableSet_closedBall, hpre_cball,
      measure_inter_conull Measure.measure_compl_support]
  have hspt' : ∀ y ∈ ν'.support, h y ∈ ν.support := by
    intro y hy
    by_contra hny
    obtain ⟨ε, hε, hεball⟩ :=
      Metric.isOpen_iff.1 Measure.isClosed_support.isOpen_compl (h y) hny
    have h0 : ν' (ball y ε) = 0 := by
      rw [hmapply _ measurableSet_ball, hpre_ball]
      refine measure_mono_null (fun z hz ↦ ?_) (measure_empty (μ := ν))
      exact hεball hz.1 hz.2
    exact ((Measure.mem_support_iff_forall y).1 hy _ (ball_mem_nhds y hε)).ne' h0
  have hlocfin : IsLocallyFiniteMeasure ν' := by
    refine ⟨fun y ↦ ⟨ball y 1, ball_mem_nhds y one_pos, ?_⟩⟩
    rw [hmapply _ measurableSet_ball, hpre_ball]
    exact lt_of_le_of_lt (measure_mono inter_subset_left) (regular_measure_ball_lt_top hreg _ _)
  refine ⟨ν', hs, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν', ?_, c, hc,
    ?_⟩
  · intro h0
    apply hne
    have huniv : ν' univ = ν univ := by
      rw [hν', Measure.map_apply hf_cont.measurable MeasurableSet.univ, preimage_univ]
    rw [h0, Measure.coe_zero, Pi.zero_apply] at huniv
    exact Measure.measure_univ_eq_zero.mp huniv.symm
  · intro y hy r hr
    rw [hν'ball]
    exact hball _ (hspt' y hy) r hr
lemma exists_lower_dim {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hν : IsSUniform s ν) (hspt : ν.support ≠ univ) :
    ∃ ν' : Measure (EuclideanSpace ℝ (Fin n)), IsSUniform s ν' := by
  obtain ⟨e, lam, he, hlam, h0, hH⟩ := exists_halfSpace hν hspt
  obtain ⟨w, lam', hw, hlam', hV⟩ := exists_hyperplane hlam h0 he hH
  exact exists_isSUniform_of_hyperplane hlam' hw hV
lemma eq_smul_volume_of_forall_closedBall {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : ν.Regular) {c : ℝ} (hc : 0 < c)
    (hball : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      ν (closedBall x r) = ENNReal.ofReal (c * r ^ (n : ℝ))) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K ≠ ∞ ∧ ν = K • volume := by
  let _ : ν.Regular := hν
  set ω := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hω
  have hω0 : ω ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hωtop : ω ≠ ∞ := measure_ball_lt_top.ne
  set K := ENNReal.ofReal c / ω with hK
  have hK0 : K ≠ 0 := ENNReal.div_ne_zero.2 ⟨(ENNReal.ofReal_pos.2 hc).ne', hωtop⟩
  have hKtop : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hω0
  have heq : ∀ x r, 0 < r → ν (closedBall x r) = K * volume (closedBall x r) := by
    intro x r hr
    rw [hball x r hr, volume_closedBall_eq x hr.le, Real.rpow_natCast, ENNReal.ofReal_mul hc.le,
      hK]
    calc ENNReal.ofReal c * ENNReal.ofReal (r ^ n)
        = (ENNReal.ofReal c / ω * ω) * ENNReal.ofReal (r ^ n) := by
          rw [ENNReal.div_mul_cancel hω0 hωtop]
      _ = ENNReal.ofReal c / ω * (ENNReal.ofReal (r ^ n) * ω) := by ring
  have h1 : ∀ S, ν S ≤ K * volume S := fun S ↦
    measure_le_mul_of_closedBall_le hK0 hKtop S
      (fun x _ δ hδ ↦ ⟨δ / 2, ⟨by positivity, by linarith⟩, (heq x _ (by positivity)).le⟩)
  have h2 : ∀ S, volume S ≤ K⁻¹ * ν S := fun S ↦
    measure_le_mul_of_closedBall_le (ENNReal.inv_ne_zero.2 hKtop) (ENNReal.inv_ne_top.2 hK0) S
      (fun x _ δ hδ ↦ ⟨δ / 2, ⟨by positivity, by linarith⟩, by
        rw [heq x _ (by positivity), ← mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop, one_mul]⟩)
  refine ⟨K, pos_iff_ne_zero.2 hK0, hKtop, Measure.ext fun S _ ↦ le_antisymm (h1 S) ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  calc K * volume S ≤ K * (K⁻¹ * ν S) := by gcongr; exact h2 S
    _ = ν S := by rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKtop, one_mul]
end SUniformAux
open SUniformAux
theorem mattila_14_11 (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : IsSUniform (n : ℝ) ν) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K ≠ ∞ ∧ ν = K • volume := by
  obtain ⟨hs, hreg, -, c, hc, hball⟩ := id hν
  by_cases hspt : ν.support = univ
  · exact eq_smul_volume_of_forall_closedBall hreg hc
      (fun x r hr ↦ hball x (hspt ▸ mem_univ x) r hr)
  · exfalso
    cases n with
    | zero => simp at hs
    | succ m =>
      obtain ⟨ν', hν'⟩ := exists_lower_dim hν hspt
      exact not_isSUniform_of_lt (by push_cast; linarith) ν' hν'
end
end
section
open scoped BigOperators ENNReal
open MeasureTheory Set
section MeasureRestrict
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] {μ : Measure X}
end MeasureRestrict
section MeasureApproximation
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
end MeasureApproximation
end
section
open MeasureTheory Measure Metric Set Filter ENNReal
open scoped NNReal Topology
variable {X : Type*} [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
end
section
open MeasureTheory Measure Metric Set Filter ENNReal
open scoped NNReal Topology
variable {X : Type*} [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
end
/-
Local research adaptation of tdwag123/PreissFormalization
https://github.com/tdwag123/PreissFormalization
Sources preserved in refs/pr.  Not cleared for redistribution.
-/
section
namespace Preiss
abbrev Euclidean (n : Nat) := EuclideanSpace Real (Fin n)
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
def HasPositiveFiniteDensityAt (m : ℕ) (μ : Measure X) (x : X) : Prop :=
  0 < dimensional_lower_density μ.toOuterMeasure (m : ℝ) x ∧
    dimensional_lower_density μ.toOuterMeasure (m : ℝ) x =
      dimensional_upper_density μ.toOuterMeasure (m : ℝ) x ∧
    dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞
theorem HasPositiveFiniteDensityAt.hasDensity {m : ℕ} {μ : Measure X} {x : X}
    (h : HasPositiveFiniteDensityAt m μ x) : HasDensity μ.toOuterMeasure (m : ℝ) x :=
  density_exists_of_lower_eq_upper (m : ℝ) x h.2.1
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n : Nat}
noncomputable def dimensionalBlowup (m : ℕ) (μ : Measure (Euclidean n))
    (x : Euclidean n) (r : ℝ) : Measure (Euclidean n) :=
  (ENNReal.ofReal (r ^ m))⁻¹ • μ.map (fun y => r⁻¹ • (y - x))
end Preiss
end
section
open MeasureTheory Filter Topology
namespace Preiss
variable {n : Nat}
def IsDimensionalTangent (m : ℕ) (μ ν : Measure (Euclidean n))
    (x : Euclidean n) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧ ∃ r : ℕ → ℝ,
    (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      Measure.WeaklyConverges (fun i ↦ dimensionalBlowup m μ x (r i)) ν
def IsTangentAtInfinity (m : ℕ) (μ ν : Measure (Euclidean n)) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧ ∃ r : ℕ → ℝ,
    (∀ i, 0 < r i) ∧ Tendsto r atTop atTop ∧
      Measure.WeaklyConverges (fun i ↦ dimensionalBlowup m μ 0 (r i)) ν
end Preiss
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
theorem measure_support_map_homeomorph
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) (μ : Measure X) :
    (μ.map e).support = e '' μ.support := by
  have hmem (x : Y) : x ∈ (μ.map e).support ↔ e.symm x ∈ μ.support := by
    simp only [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq]
    constructor
    · intro h U hxU hU
      have hpos := h (e '' U) ⟨e.symm x, hxU, e.apply_symm_apply x⟩ (e.isOpenMap U hU)
      rw [Measure.map_apply e.continuous.measurable (e.isOpenMap U hU).measurableSet] at hpos
      simpa only [e.injective.preimage_image] using hpos
    · intro h U hxU hU
      rw [Measure.map_apply e.continuous.measurable hU.measurableSet]
      exact h (e ⁻¹' U) (by simpa only [mem_preimage, e.apply_symm_apply] using hxU)
        (hU.preimage e.continuous)
  ext x
  rw [hmem]
  constructor
  · intro hx
    exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [e.symm_apply_apply] using hy
theorem measure_support_smul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall, Measure.smul_apply, smul_eq_mul,
    ENNReal.mul_pos_iff, pos_iff_ne_zero.mpr hc, true_and]
end Preiss
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem dimensionalBlowup_support (μ : Measure (Euclidean n)) (a : Euclidean n)
    {r : ℝ} (hr : 0 < r) :
    (dimensionalBlowup m μ a r).support =
      (fun y ↦ r⁻¹ • (y - a)) '' μ.support := by
  unfold dimensionalBlowup
  rw [measure_support_smul _ (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
  let e : Euclidean n ≃ₜ Euclidean n :=
    (Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  exact measure_support_map_homeomorph e μ
theorem regular_dimensionalBlowup (μ : Measure (Euclidean n)) (hμ : μ.Regular)
    (a : Euclidean n) {r : ℝ} (hr : 0 < r) :
    (dimensionalBlowup m μ a r).Regular := by
  have : μ.Regular := hμ
  let e : Euclidean n ≃ₜ Euclidean n :=
    (Homeomorph.subRight a).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have : (μ.map e).Regular := Measure.Regular.map e
  change ((ENNReal.ofReal (r ^ m))⁻¹ • μ.map e).Regular
  exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr
    ((ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'))
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric
namespace Preiss
variable {n : Nat}
def IsUnitUniform (m : ℕ) (ν : Measure (Euclidean n)) : Prop :=
  ν.Regular ∧ (0 : Euclidean n) ∈ ν.support ∧
    ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r →
      ν (closedBall x r) = ENNReal.ofReal (r ^ m)
def IsConical (m : ℕ) (ν : Measure (Euclidean n)) : Prop :=
  ∀ r : ℝ, 0 < r → dimensionalBlowup m ν 0 r = ν
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
theorem dimensionalBlowup_comp (μ : Measure (Euclidean n)) (a b : Euclidean n)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    dimensionalBlowup m (dimensionalBlowup m μ a r) b s =
      dimensionalBlowup m μ (a + r • b) (r * s) := by
  have hrmap : Measurable (fun y : Euclidean n => r⁻¹ • (y - a)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  have hsmap : Measurable (fun y : Euclidean n => s⁻¹ • (y - b)) :=
    ((continuous_id.sub continuous_const).const_smul s⁻¹).measurable
  have hcomp : (fun y : Euclidean n => s⁻¹ • (y - b)) ∘
      (fun y : Euclidean n => r⁻¹ • (y - a)) =
      (fun y : Euclidean n => (r * s)⁻¹ • (y - (a + r • b))) := by
    funext y
    simp [Function.comp_def, smul_sub, smul_add, smul_smul, mul_inv_rev,
      mul_assoc, mul_comm, mul_left_comm, hr.ne', sub_add_eq_sub_sub]
  have hcoeff : (ENNReal.ofReal (s ^ m))⁻¹ * (ENNReal.ofReal (r ^ m))⁻¹ =
      (ENNReal.ofReal ((r * s) ^ m))⁻¹ := by
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.le m),
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
    exact mul_comm _ _
  unfold dimensionalBlowup
  rw [Measure.map_smul, Measure.map_map hsmap hrmap,
    smul_smul, hcomp, hcoeff]
theorem dimensionalBlowup_smul (μ : Measure (Euclidean n)) (a : Euclidean n)
    (r : ℝ) (hr : 0 < r) (c : ℝ≥0∞) :
    dimensionalBlowup m (c • μ) a r = c • dimensionalBlowup m μ a r := by
  have hmap : Measurable (fun y : Euclidean n => r⁻¹ • (y - a)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  unfold dimensionalBlowup
  rw [Measure.map_smul, smul_comm]
theorem dimensionalBlowup_map_linearIsometry {k : ℕ}
    (L : Euclidean n →ₗᵢ[ℝ] Euclidean k) (μ : Measure (Euclidean n))
    (a : Euclidean n) (r : ℝ) (hr : 0 < r) :
    dimensionalBlowup m (μ.map L) (L a) r = (dimensionalBlowup m μ a r).map L := by
  have hn : Measurable (fun y : Euclidean n => r⁻¹ • (y - a)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  have hk : Measurable (fun y : Euclidean k => r⁻¹ • (y - L a)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  have hcomp : (fun y : Euclidean k => r⁻¹ • (y - L a)) ∘ L =
      L ∘ (fun y : Euclidean n => r⁻¹ • (y - a)) := by
    funext y
    simp only [Function.comp_apply, map_smul, map_sub]
  unfold dimensionalBlowup
  rw [Measure.map_smul,
    Measure.map_map hk L.continuous.measurable,
    Measure.map_map L.continuous.measurable hn, hcomp]
end Preiss
end
section
open MeasureTheory Metric Set Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
def IsUniformWithConstant (m : ℕ) (q : ℝ) (μ : Measure (Euclidean n)) : Prop :=
  μ.Regular ∧ μ.support.Nonempty ∧ 0 < q ∧
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
      μ (closedBall x r) = ENNReal.ofReal (q * r ^ m)
theorem isUnitUniform_iff_constant_one (μ : Measure (Euclidean n)) :
    IsUnitUniform m μ ↔ IsUniformWithConstant m 1 μ ∧ (0 : Euclidean n) ∈ μ.support := by
  constructor
  · rintro ⟨hreg, hzero, hball⟩
    refine ⟨⟨hreg, ⟨0, hzero⟩, zero_lt_one, ?_⟩, hzero⟩
    simpa only [one_mul] using hball
  · rintro ⟨⟨hreg, _, _, hball⟩, hzero⟩
    exact ⟨hreg, hzero, by simpa only [one_mul] using hball⟩
theorem uniformWithConstant_dimensionalBlowup (μ : Measure (Euclidean n))
    {q : ℝ} (hμ : IsUniformWithConstant m q μ) (a : Euclidean n)
    {r : ℝ} (hr : 0 < r) :
    IsUniformWithConstant m q (dimensionalBlowup m μ a r) := by
  refine ⟨regular_dimensionalBlowup μ hμ.1 a hr, ?_, hμ.2.2.1, ?_⟩
  · rw [dimensionalBlowup_support μ a hr]
    exact hμ.2.1.image _
  · intro x hx ρ hρ
    rw [dimensionalBlowup_support μ a hr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hkey (z : Euclidean n) : r⁻¹ • (z - a) - r⁻¹ • (y - a) = r⁻¹ • (z - y) := by
      rw [← smul_sub]
      congr 1
      abel
    have hpre : (fun z : Euclidean n ↦ r⁻¹ • (z - a)) ⁻¹'
        closedBall (r⁻¹ • (y - a)) ρ = closedBall y (r * ρ) := by
      ext z
      simp only [mem_preimage, mem_closedBall, dist_eq_norm, hkey, norm_smul,
        norm_inv, Real.norm_eq_abs, abs_of_pos hr]
      rw [inv_mul_le_iff₀ hr]
    have hmap : Measurable (fun z : Euclidean n ↦ r⁻¹ • (z - a)) :=
      ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
    rw [dimensionalBlowup, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hmap isClosed_closedBall.measurableSet, hpre,
      hμ.2.2.2 y hy (r * ρ) (mul_pos hr hρ)]
    have hreal : q * (r * ρ) ^ m = r ^ m * (q * ρ ^ m) := by rw [mul_pow]; ring
    rw [hreal, ENNReal.ofReal_mul (pow_nonneg hr.le m), ← mul_assoc,
      ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne')
        ENNReal.ofReal_ne_top, one_mul]
theorem isUnitUniform_dimensionalBlowup (μ : Measure (Euclidean n))
    (hμ : IsUnitUniform m μ) (a : Euclidean n) (ha : a ∈ μ.support)
    {r : ℝ} (hr : 0 < r) :
    IsUnitUniform m (dimensionalBlowup m μ a r) := by
  apply (isUnitUniform_iff_constant_one _).mpr
  refine ⟨uniformWithConstant_dimensionalBlowup μ
    ((isUnitUniform_iff_constant_one μ).mp hμ).1 a hr, ?_⟩
  rw [dimensionalBlowup_support μ a hr]
  exact ⟨a, ha, by simp⟩
theorem uniformWithConstant_smul (μ : Measure (Euclidean n))
    {q c : ℝ} (hμ : IsUniformWithConstant m q μ) (hc : 0 < c) :
    IsUniformWithConstant m (c * q) (ENNReal.ofReal c • μ) := by
  have : μ.Regular := hμ.1
  have hsupport : (ENNReal.ofReal c • μ).support = μ.support := by
    ext x
    simp only [Measure.mem_support_iff_forall, Measure.smul_apply, smul_eq_mul,
      ENNReal.mul_pos_iff, ENNReal.ofReal_pos.mpr hc, true_and]
  refine ⟨Measure.Regular.smul ENNReal.ofReal_ne_top, hsupport.symm ▸ hμ.2.1,
    mul_pos hc hμ.2.2.1, ?_⟩
  intro x hx r hr
  rw [hsupport] at hx
  rw [Measure.smul_apply, smul_eq_mul, hμ.2.2.2 x hx r hr,
    ← ENNReal.ofReal_mul hc.le, mul_assoc]
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported
namespace Preiss
variable {n : ℕ}
theorem vague_integral_moving_compact_test
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν)
    (K : Set (Euclidean n)) (hK : IsCompact K)
    (f : ℕ → C_c(Euclidean n, ℝ)) (g : C_c(Euclidean n, ℝ))
    (hfK : ∀ i x, x ∉ K → f i x = 0) (hgK : ∀ x, x ∉ K → g x = 0)
    (hfg : ∀ ε > 0, ∀ᶠ i in atTop, ∀ x, |f i x - g x| < ε) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 (∫ x, g x ∂ν)) := by
  obtain ⟨u, huK, hucompact, _, hubounds⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let cutoff : C_c(Euclidean n, ℝ) := ⟨u, hucompact⟩
  let C : ℝ := (∫ x, cutoff x ∂ν) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (integral_nonneg (fun x => (hubounds x).1)) zero_lt_one
  have hbound : ∀ᶠ i in atTop, (∫ x, cutoff x ∂μ i) < C :=
    (hlim cutoff).eventually (gt_mem_nhds (lt_add_one _))
  have hdiff : Tendsto (fun i => (∫ x, f i x ∂μ i) - ∫ x, g x ∂μ i)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / C := div_pos hε hC
    filter_upwards [hfg (ε / C) hδ, hbound] with i hi hBi
    letI : (μ i).Regular := hμ i
    have hdom : ∀ x, ‖f i x - g x‖ ≤ (ε / C) * cutoff x := by
      intro x
      by_cases hx : x ∈ K
      · change |f i x - g x| ≤ (ε / C) * u x
        have hux : u x = 1 := huK hx
        rw [hux, mul_one]
        exact (hi x).le
      · rw [hfK i x hx, hgK x hx, sub_self, norm_zero]
        exact mul_nonneg hδ.le (hubounds x).1
    have hestimate := norm_integral_le_of_norm_le (cutoff.integrable.const_mul (ε / C))
      (ae_of_all (μ i) hdom)
    have hle : |(∫ x, f i x ∂μ i) - ∫ x, g x ∂μ i| ≤
        (ε / C) * ∫ x, cutoff x ∂μ i := by
      rw [← integral_sub (f i).integrable g.integrable]
      simpa only [Real.norm_eq_abs, integral_const_mul] using hestimate
    have hlt : (ε / C) * (∫ x, cutoff x ∂μ i) < ε := by
      calc
        _ < (ε / C) * C := mul_lt_mul_of_pos_left hBi hδ
        _ = ε := div_mul_cancel₀ ε hC.ne'
    simpa only [Real.dist_eq, sub_zero] using hle.trans_lt hlt
  simpa only [zero_add, sub_add_cancel] using hdiff.add (hlim g)
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
theorem vague_smul_map_sub_div (μ : ℕ → Measure (Euclidean n))
    (ν : Measure (Euclidean n)) (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν)
    (a : ℕ → Euclidean n) (b : Euclidean n) (ha : Tendsto a atTop (𝓝 b))
    (r : ℕ → ℝ) (s : ℝ) (hr : ∀ i, 0 < r i) (hs : 0 < s)
    (hrs : Tendsto r atTop (𝓝 s)) (c : ℕ → ℝ) (d : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : 0 ≤ d) (hcd : Tendsto c atTop (𝓝 d)) :
    Measure.WeaklyConverges
      (fun i => ENNReal.ofReal (c i) • (μ i).map (fun z => (r i)⁻¹ • (z - a i)))
      (ENNReal.ofReal d • ν.map (fun z => s⁻¹ • (z - b))) := by
  intro f
  let P : Set (Euclidean n × ℝ) := insert (b, s) (range (fun i => (a i, r i)))
  have hP : IsCompact P := (ha.prodMk_nhds hrs).isCompact_insert_range
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let p₀ : P := ⟨(b, s), mem_insert _ _⟩
  let p : ℕ → P := fun i => ⟨(a i, r i), mem_insert_of_mem _ (mem_range_self i)⟩
  have hp : Tendsto p atTop (𝓝 p₀) := tendsto_subtype_rng.mpr (ha.prodMk_nhds hrs)
  have hpos (q : P) : 0 < q.val.2 := by
    rcases mem_insert_iff.mp q.property with h | ⟨i, hi⟩
    · simpa only [h] using hs
    · simpa only [← hi] using hr i
  let F (q : P) (z : Euclidean n) := f (q.val.2⁻¹ • (z - q.val.1))
  let T (w : P × Euclidean n) := w.1.val.1 + w.1.val.2 • w.2
  have hT : Continuous T :=
    (continuous_fst.subtype_val.fst).add
      ((continuous_fst.subtype_val.snd).smul continuous_snd)
  let K : Set (Euclidean n) := T '' (univ ×ˢ tsupport f)
  have hK : IsCompact K := (isCompact_univ.prod f.hasCompactSupport).image hT
  have hsupport (q : P) : Function.support (F q) ⊆ K := by
    intro z hz
    refine ⟨(q, q.val.2⁻¹ • (z - q.val.1)),
      ⟨mem_univ _, subset_tsupport f hz⟩, ?_⟩
    simp [T, smul_smul, (hpos q).ne']
  let g (q : P) : C_c(Euclidean n, ℝ) :=
    { toContinuousMap := ⟨F q, f.continuous.comp
        ((continuous_id.sub continuous_const).const_smul q.val.2⁻¹)⟩
      hasCompactSupport' := hK.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (hsupport q) hK.isClosed) }
  have hzero (q : P) (z : Euclidean n) (hz : z ∉ K) : g q z = 0 := by
    by_contra h
    exact hz (hsupport q h)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hF : Continuous (fun w : P × K => F w.1 w.2) :=
    f.continuous.comp
      (((continuous_fst.subtype_val.snd).inv₀ (fun w => (hpos w.1).ne')).smul
        (continuous_snd.subtype_val.sub continuous_fst.subtype_val.fst))
  have hunif : ∀ ε > 0, ∀ᶠ i in atTop, ∀ z, |g (p i) z - g p₀ z| < ε := by
    intro ε hε
    have hlocal := Metric.tendstoUniformly_iff.mp
      (Continuous.tendstoUniformly (fun q : P => fun z : K => F q z) hF p₀) ε hε
    filter_upwards [hp.eventually hlocal] with i hi
    intro z
    by_cases hz : z ∈ K
    · change |F (p i) z - F p₀ z| < ε
      calc
        _ = |F p₀ z - F (p i) z| := abs_sub_comm _ _
        _ = dist (F p₀ z) (F (p i) z) := (Real.dist_eq _ _).symm
        _ < ε := hi ⟨z, hz⟩
    · rw [hzero (p i) z hz, hzero p₀ z hz, sub_self, abs_zero]
      exact hε
  have hint := vague_integral_moving_compact_test μ ν hμ hν hlim K hK
    (fun i => g (p i)) (g p₀) (fun i => hzero (p i)) (hzero p₀) hunif
  have hchange (ρ : Measure (Euclidean n)) (q : P) (t : ℝ) (ht : 0 ≤ t) :
      (∫ z, f z ∂(ENNReal.ofReal t • ρ.map
        (fun z => q.val.2⁻¹ • (z - q.val.1)))) = t * ∫ z, g q z ∂ρ := by
    have hφ : Measurable (fun z : Euclidean n => q.val.2⁻¹ • (z - q.val.1)) :=
      ((continuous_id.sub continuous_const).const_smul q.val.2⁻¹).measurable
    have hf : AEStronglyMeasurable (fun z : Euclidean n => f z)
        (ρ.map (fun z => q.val.2⁻¹ • (z - q.val.1))) :=
      f.continuous.aestronglyMeasurable
    have hmap : (∫ z, f z ∂ρ.map (fun z => q.val.2⁻¹ • (z - q.val.1))) =
        ∫ z, g q z ∂ρ := integral_map hφ.aemeasurable hf
    rw [integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul]
    exact congrArg (fun v : ℝ => t * v) hmap
  have hseq : (fun i => ∫ z, f z ∂(ENNReal.ofReal (c i) •
      (μ i).map (fun z => (r i)⁻¹ • (z - a i)))) =
      (fun i => c i * ∫ z, g (p i) z ∂μ i) := by
    funext i
    exact hchange (μ i) (p i) (c i) (hc i)
  rw [hseq, hchange ν p₀ d hd]
  exact hcd.mul hint
theorem vague_dimensionalBlowup_moving (μ : ℕ → Measure (Euclidean n))
    (ν : Measure (Euclidean n)) (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν)
    (a : ℕ → Euclidean n) (b : Euclidean n) (ha : Tendsto a atTop (𝓝 b))
    (r : ℕ → ℝ) (s : ℝ) (hr : ∀ i, 0 < r i) (hs : 0 < s)
    (hrs : Tendsto r atTop (𝓝 s)) :
    Measure.WeaklyConverges (fun i => dimensionalBlowup m (μ i) (a i) (r i))
      (dimensionalBlowup m ν b s) := by
  have hcoeff : Tendsto (fun i => ((r i) ^ m)⁻¹) atTop (𝓝 ((s ^ m)⁻¹)) :=
    (hrs.pow m).inv₀ (pow_pos hs m).ne'
  have hconv := vague_smul_map_sub_div μ ν hμ hν hlim a b ha r s hr hs hrs
    (fun i => ((r i) ^ m)⁻¹) ((s ^ m)⁻¹)
    (fun i => le_of_lt (inv_pos.mpr (pow_pos (hr i) m)))
    (le_of_lt (inv_pos.mpr (pow_pos hs m))) hcoeff
  have hseq : (fun i => ENNReal.ofReal (((r i) ^ m)⁻¹) •
      (μ i).map (fun z => (r i)⁻¹ • (z - a i))) =
      (fun i => dimensionalBlowup m (μ i) (a i) (r i)) := by
    funext i
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (hr i) m)]
    rfl
  rw [hseq, ENNReal.ofReal_inv_of_pos (pow_pos hs m)] at hconv
  exact hconv
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
theorem IsDimensionalTangent.smul
    {μ ν : Measure (Euclidean n)} {x : Euclidean n}
    (h : IsDimensionalTangent m μ ν x) {c : ℝ≥0∞}
    (hc : 0 < c) (hctop : c < ∞) :
    IsDimensionalTangent m (c • μ) (c • ν) x := by
  obtain ⟨hreg, hne, r, hr, hr0, hlim⟩ := h
  haveI : ν.Regular := hreg
  refine ⟨Measure.Regular.smul hctop.ne, ?_, r, hr, hr0, ?_⟩
  · intro hzero
    have heq := congrArg (fun ξ : Measure (Euclidean n) => c⁻¹ • ξ) hzero
    apply hne
    simpa [smul_smul, ENNReal.inv_mul_cancel hc.ne' hctop.ne] using heq
  · intro f
    have heq (i) := dimensionalBlowup_smul (m := m) μ x (r i) (hr i) c
    simp only [heq, integral_smul_measure, smul_eq_mul]
    exact tendsto_const_nhds.mul (hlim f)
end Preiss
end
section
namespace Preiss
abbrev Plane (m n : ℕ) := {V : Submodule ℝ (Euclidean n) // Module.finrank ℝ V = m}
end Preiss
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
variable {n : Nat}
def IsFlat (m : ℕ) (ν : Measure (Euclidean n)) : Prop :=
  ∃ V : Plane m n, ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
    ν = c • (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem IsFlat.smul {ν : Measure (Euclidean n)} (hν : IsFlat m ν)
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) : IsFlat m (c • ν) := by
  obtain ⟨V, d, hd, hdtop, rfl⟩ := hν
  exact ⟨V, c * d, ENNReal.mul_pos_iff.mpr ⟨hc, hd⟩, ENNReal.mul_lt_top hctop hdtop, smul_smul c d _⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open Metric Set Filter Topology
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Preiss
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open Filter Topology
open scoped PiCountable
namespace Preiss
variable {A B : Type*}
end Preiss
end
section
open Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {X : Type*} [TopologicalSpace X]
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Metric Topology
open scoped CompactlySupported
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
end Preiss
end
section
open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported
noncomputable section
namespace Preiss
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
namespace Preiss
variable {A : Type*}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
theorem isUnitUniform_of_vague (ν : ℕ → Measure (Euclidean n))
    (hν : ∀ i, IsUnitUniform m (ν i)) (ξ : Measure (Euclidean n))
    (hξ : ξ.Regular) (hlim : Measure.WeaklyConverges ν ξ) :
    IsUnitUniform m ξ := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds ν ξ
    (fun i => (hν i).1) hξ).mp hlim
  have pass (x : Euclidean n)
      (hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∃ y ∈ (ν i).support, dist y x < ε) :
      ∀ r : ℝ, 0 < r → ξ (closedBall x r) = ENNReal.ofReal (r ^ m) := by
    intro r hr
    apply le_antisymm
    · have key : ∀ v : ℝ, r < v → ξ (closedBall x r) ≤ ENNReal.ofReal (v ^ m) := by
        intro v hv
        let u := (r + v) / 2
        have hru : r < u := by dsimp [u]; linarith
        have huv : u < v := by dsimp [u]; linarith
        have hvpos : 0 < v := hr.trans hv
        have hevent : ∀ᶠ i in atTop,
            ν i (ball x u) ≤ ENNReal.ofReal (v ^ m) := by
          filter_upwards [hnear (v - u) (sub_pos.mpr huv)] with i hi
          obtain ⟨y, hy, hdist⟩ := hi
          have hsub : ball x u ⊆ closedBall y v := by
            intro z hz
            have hz' : dist z x < u := hz
            have hxy : dist x y < v - u := by rwa [dist_comm]
            have htri := dist_triangle z x y
            change dist z y ≤ v
            linarith
          calc ν i (ball x u) ≤ ν i (closedBall y v) := measure_mono hsub
            _ = ENNReal.ofReal (v ^ m) := (hν i).2.2 y hy v hvpos
        calc ξ (closedBall x r) ≤ ξ (ball x u) :=
            measure_mono (closedBall_subset_ball hru)
          _ ≤ liminf (fun i => ν i (ball x u)) atTop := hb.2 _ isOpen_ball
          _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (v ^ m)) atTop :=
            liminf_le_liminf hevent
          _ = ENNReal.ofReal (v ^ m) := liminf_const _
      have hcont : Tendsto (fun v : ℝ => ENNReal.ofReal (v ^ m)) (𝓝[>] r)
          (𝓝 (ENNReal.ofReal (r ^ m))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_pow m)).tendsto r).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall key)
    · have key : ∀ w : ℝ, 0 < w → w < r →
          ENNReal.ofReal (w ^ m) ≤ ξ (closedBall x r) := by
        intro w hw hwr
        have hevent : ∀ᶠ i in atTop,
            ENNReal.ofReal (w ^ m) ≤ ν i (closedBall x r) := by
          filter_upwards [hnear (r - w) (sub_pos.mpr hwr)] with i hi
          obtain ⟨y, hy, hdist⟩ := hi
          have hsub : closedBall y w ⊆ closedBall x r := by
            intro z hz
            have hz' : dist z y ≤ w := hz
            have htri := dist_triangle z y x
            change dist z x ≤ r
            linarith
          calc ENNReal.ofReal (w ^ m) = ν i (closedBall y w) :=
              ((hν i).2.2 y hy w hw).symm
            _ ≤ ν i (closedBall x r) := measure_mono hsub
        calc ENNReal.ofReal (w ^ m) =
              liminf (fun _ : ℕ => ENNReal.ofReal (w ^ m)) atTop := (liminf_const _).symm
          _ ≤ liminf (fun i => ν i (closedBall x r)) atTop := liminf_le_liminf hevent
          _ ≤ limsup (fun i => ν i (closedBall x r)) atTop := liminf_le_limsup
          _ ≤ ξ (closedBall x r) := hb.1 _ (isCompact_closedBall _ _)
      have hcont : Tendsto (fun w : ℝ => ENNReal.ofReal (w ^ m)) (𝓝[<] r)
          (𝓝 (ENNReal.ofReal (r ^ m))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_pow m)).tendsto r).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto hcont ?_
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_gt_nhds hr)] with w hw1 hw2
      exact key w hw2 hw1
  have hzero := pass 0 (fun ε hε => Eventually.of_forall
    (fun i => ⟨0, (hν i).2.1, by simpa using hε⟩))
  have hsupport : (0 : Euclidean n) ∈ ξ.support := by
    apply Metric.nhds_basis_ball.mem_measureSupport.mpr
    intro r hr
    have hmass : 0 < ξ (closedBall 0 (r / 2)) := by
      rw [hzero (r / 2) (half_pos hr)]
      exact ENNReal.ofReal_pos.mpr (pow_pos (half_pos hr) m)
    exact hmass.trans_le (measure_mono (closedBall_subset_ball (half_lt_self hr)))
  refine ⟨hξ, hsupport, ?_⟩
  intro x hx
  apply pass x
  intro ε hε
  have hpos : 0 < ξ (ball x ε) :=
    (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hε)
  have hevent : ∀ᶠ i in atTop, 0 < ν i (ball x ε) :=
    eventually_lt_of_lt_liminf (hpos.trans_le (hb.2 _ isOpen_ball))
  filter_upwards [hevent] with i hi
  obtain ⟨y, hyball, hysupport⟩ := Measure.nonempty_inter_support_of_pos hi
  exact ⟨y, hysupport, hyball⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
namespace Preiss
variable {m n : ℕ}
theorem exists_linearIsometry_range_plane (V : Plane m n) :
    ∃ L : Euclidean m →ₗᵢ[ℝ] Euclidean n, Set.range L = (V.1 : Set (Euclidean n)) := by
  classical
  let e : Euclidean m ≃ₗᵢ[ℝ] V.1 :=
    ((stdOrthonormalBasis ℝ V.1).reindex (finCongr V.property)).repr.symm
  let L : Euclidean m →ₗᵢ[ℝ] Euclidean n := V.1.subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨L, ?_⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (e z).property
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    change ((e (e.symm ⟨x, hx⟩) : V.1) : Euclidean n) = x
    simp
end Preiss
end
section
open MeasureTheory Set Filter Topology
namespace Preiss
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem measure_support_map_of_continuous_of_isClosedMap
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f)
    (μ : Measure X) (hμ : μ.Regular) : (μ.map f).support = f '' μ.support := by
  classical
  letI : μ.Regular := hμ
  ext y
  rw [Measure.support_eq_forall_isOpen (μ := μ.map f)]
  constructor
  · intro hy
    by_contra hy'
    have hopen : IsOpen (f '' μ.support)ᶜ :=
      (hclosed _ Measure.isClosed_support).isOpen_compl
    have hpos := hy _ hy' hopen
    rw [Measure.map_apply hf.measurable hopen.measurableSet] at hpos
    have hsub : f ⁻¹' (f '' μ.support)ᶜ ⊆ μ.supportᶜ := by
      intro x hx hxs
      exact hx ⟨x, hxs, rfl⟩
    have hzero := measure_mono_null hsub (Measure.measure_compl_support_of_regular (μ := μ))
    exact (ne_of_gt hpos) hzero
  · rintro ⟨x, hx, rfl⟩ U hxU hU
    rw [Measure.map_apply hf.measurable hU.measurableSet]
    rw [Measure.support_eq_forall_isOpen] at hx
    exact hx (f ⁻¹' U) hxU (hU.preimage hf)
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n k : ℕ}
theorem uniformWithConstant_transport (L : Euclidean k →ₗᵢ[ℝ] Euclidean n)
    (μ : Measure (Euclidean n)) {q : ℝ} (hμ : IsUniformWithConstant m q μ)
    (hsupp : μ.support ⊆ Set.range L) :
    ∃ ν : Measure (Euclidean k), IsUniformWithConstant m q ν ∧ ν.map L = μ ∧
      L '' ν.support = μ.support ∧
      ∀ (x : Euclidean k) (r : ℝ), 0 < r →
        (dimensionalBlowup m ν x r).map L = dimensionalBlowup m μ (L x) r := by
  letI : μ.Regular := hμ.1
  have hL := L.isometry.isClosedEmbedding
  have hme := hL.measurableEmbedding
  let ν := μ.comap L
  letI : IsFiniteMeasureOnCompacts ν :=
    IsFiniteMeasureOnCompacts.comap' μ L.continuous hme
  have hνreg : ν.Regular := inferInstance
  have hmap : ν.map L = μ := by
    change (μ.comap L).map L = μ
    rw [hme.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hsupp)
      (Measure.measure_compl_support_of_regular (μ := μ))
  have hs : L '' ν.support = μ.support := by
    rw [← hmap, measure_support_map_of_continuous_of_isClosedMap L L.continuous
      hL.isClosedMap ν hνreg]
  have hν : IsUniformWithConstant m q ν := by
    refine ⟨hνreg, ?_, hμ.2.2.1, ?_⟩
    · obtain ⟨y, hy⟩ := hμ.2.1
      rw [← hs] at hy
      obtain ⟨x, hx, _⟩ := hy
      exact ⟨x, hx⟩
    · intro x hx r hr
      have hx' : L x ∈ μ.support := hs ▸ mem_image_of_mem L hx
      have hb := hμ.2.2.2 (L x) hx' r hr
      rw [← hmap, Measure.map_apply L.continuous.measurable measurableSet_closedBall,
        L.isometry.preimage_closedBall] at hb
      exact hb
  refine ⟨ν, hν, hmap, hs, ?_⟩
  intro x r hr
  rw [← dimensionalBlowup_map_linearIsometry L ν x r hr, hmap]
end Preiss
end
section
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
theorem exists_support_sequence_of_vague
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν) (x : Euclidean n) (hx : x ∈ ν.support) :
    ∃ y : ℕ → Euclidean n, (∀ᶠ i in atTop, y i ∈ (μ i).support) ∧
      Tendsto y atTop (𝓝 x) := by
  classical
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds μ ν hμ hν).mp hlim
  have hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ z ∈ (μ i).support, dist z x < ε := by
    intro ε hε
    have hpos : 0 < ν (ball x ε) :=
      (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hε)
    have hevent : ∀ᶠ i in atTop, 0 < μ i (ball x ε) :=
      eventually_lt_of_lt_liminf (hpos.trans_le (hb.2 _ isOpen_ball))
    filter_upwards [hevent] with i hi
    obtain ⟨z, hzball, hzsupp⟩ := Measure.nonempty_inter_support_of_pos hi
    exact ⟨z, hzsupp, hzball⟩
  have hchoice (i : ℕ) : ∃ y : Euclidean n, (μ i).support.Nonempty →
      y ∈ (μ i).support ∧ infDist x (μ i).support = dist x y := by
    by_cases hne : (μ i).support.Nonempty
    · obtain ⟨y, hy, hdist⟩ :=
        (Measure.isClosed_support (μ := μ i)).exists_infDist_eq_dist hne x
      exact ⟨y, fun _ => ⟨hy, hdist⟩⟩
    · exact ⟨x, fun h => (hne h).elim⟩
  choose y hy using hchoice
  refine ⟨y, ?_, ?_⟩
  · filter_upwards [hnear 1 zero_lt_one] with i hi
    obtain ⟨z, hz, _⟩ := hi
    exact (hy i ⟨z, hz⟩).1
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hnear ε hε] with i hi
    obtain ⟨z, hz, hzx⟩ := hi
    have hchosen := hy i ⟨z, hz⟩
    calc dist (y i) x = infDist x (μ i).support := by rw [dist_comm, ← hchosen.2]
      _ ≤ dist x z := infDist_le_dist_of_mem hz
      _ < ε := by rwa [dist_comm]
end Preiss
end
section
open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
end Preiss
end
section
open MeasureTheory Filter Set Topology
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem uniformWithConstant_eq_of_fullDimension (hm : 0 < m)
    (μ ν : Measure (Euclidean m)) {q : ℝ}
    (hμ : IsUniformWithConstant m q μ) (hν : IsUniformWithConstant m q ν) : μ = ν := by
  have huniform (ρ : Measure (Euclidean m)) (hρ : IsUniformWithConstant m q ρ) :
      IsSUniform (m : ℝ) ρ := by
    refine ⟨by exact_mod_cast hm, hρ.1, ?_, q, hρ.2.2.1, ?_⟩
    · intro hzero
      obtain ⟨x, hx⟩ := hρ.2.1
      simpa [hzero] using hx
    · intro x hx r hr
      simpa only [Real.rpow_natCast] using hρ.2.2.2 x hx r hr
  obtain ⟨K, hK, hKtop, hμeq⟩ := mattila_14_11 μ (huniform μ hμ)
  obtain ⟨L, hL, hLtop, hνeq⟩ := mattila_14_11 ν (huniform ν hν)
  have hμ0 : (0 : Euclidean m) ∈ μ.support := by
    rw [hμeq, measure_support_smul _ hK.ne', Measure.support_eq_univ]
    exact mem_univ _
  have hν0 : (0 : Euclidean m) ∈ ν.support := by
    rw [hνeq, measure_support_smul _ hL.ne', Measure.support_eq_univ]
    exact mem_univ _
  have hKm : K * volume (closedBall (0 : Euclidean m) 1) = ENNReal.ofReal q := by
    simpa only [hμeq, Measure.smul_apply, smul_eq_mul, one_pow, mul_one] using
      hμ.2.2.2 0 hμ0 1 zero_lt_one
  have hLm : L * volume (closedBall (0 : Euclidean m) 1) = ENNReal.ofReal q := by
    simpa only [hνeq, Measure.smul_apply, smul_eq_mul, one_pow, mul_one] using
      hν.2.2.2 0 hν0 1 zero_lt_one
  have hB0 : volume (closedBall (0 : Euclidean m) 1) ≠ 0 :=
    (measure_closedBall_pos volume (0 : Euclidean m) zero_lt_one).ne'
  have hBtop : volume (closedBall (0 : Euclidean m) 1) ≠ ∞ :=
    (isCompact_closedBall (0 : Euclidean m) 1).measure_lt_top.ne
  have hKL : K = L := (ENNReal.mul_left_inj hB0 hBtop).mp (hKm.trans hLm.symm)
  rw [hμeq, hνeq, hKL]
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def flatOn (V : Plane m n) (c : ℝ≥0∞) : Measure (Euclidean n) :=
  c • ((Measure.hausdorffMeasure (m : ℝ))).restrict (V.1 : Set (Euclidean n))
def unitFlat (V : Plane m n) : Measure (Euclidean n) :=
  (flatOn V 1 (closedBall 0 1))⁻¹ • flatOn V 1
theorem map_hausdorffMeasure_subtype_eq_restrict (V : Plane m n) :
    (Measure.hausdorffMeasure (m : ℝ) : Measure V.1).map
      (fun v : V.1 ↦ (v : Euclidean n)) =
      (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n)) := by
  have hi : Isometry (fun v : V.1 ↦ (v : Euclidean n)) := isometry_subtype_coe
  have hr : Set.range (fun v : V.1 ↦ (v : Euclidean n)) = (V.1 : Set (Euclidean n)) := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  simpa only [hr] using hi.map_hausdorffMeasure (Or.inl (Nat.cast_nonneg m))
theorem unitFlat_closedBall (V : Plane m n) (x : Euclidean n) (hx : x ∈ V.1)
    {r : ℝ} (hr : 0 < r) : unitFlat V (closedBall x r) = ENNReal.ofReal (r ^ m) := by
  let μV : Measure V.1 := Measure.hausdorffMeasure (m : ℝ)
  haveI : Measure.IsAddHaarMeasure μV := by
    dsimp [μV]
    simpa only [V.property] using
      (inferInstance : Measure.IsAddHaarMeasure
        (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1))
  have hval : Measurable (fun v : V.1 ↦ (v : Euclidean n)) := continuous_subtype_val.measurable
  have hCB (v : V.1) (s : ℝ) :
      flatOn V 1 (closedBall (v : Euclidean n) s) = μV (closedBall v s) := by
    simp only [flatOn, one_smul]
    rw [← map_hausdorffMeasure_subtype_eq_restrict V,
      Measure.map_apply hval measurableSet_closedBall]
    rfl
  have hzero := hCB (0 : V.1) 1
  change flatOn V 1 (closedBall (0 : Euclidean n) 1) = μV (closedBall 0 1) at hzero
  have hn : flatOn V 1 (closedBall (0 : Euclidean n) 1) ≠ 0 := by
    rw [hzero]
    exact (measure_closedBall_pos μV (0 : V.1) zero_lt_one).ne'
  have hfin : flatOn V 1 (closedBall (0 : Euclidean n) 1) ≠ ∞ := by
    rw [hzero]
    exact (isCompact_closedBall (0 : V.1) 1).measure_lt_top.ne
  have hb : flatOn V 1 (closedBall x r) =
      ENNReal.ofReal (r ^ m) * flatOn V 1 (closedBall (0 : Euclidean n) 1) := by
    calc
      flatOn V 1 (closedBall x r) = μV (closedBall (⟨x, hx⟩ : V.1) r) := hCB ⟨x, hx⟩ r
      _ = ENNReal.ofReal (r ^ m) * μV (closedBall 0 1) := by
        simpa only [V.property] using Measure.addHaar_closedBall' μV (⟨x, hx⟩ : V.1) hr.le
      _ = _ := by rw [← hzero]
  rw [unitFlat, Measure.smul_apply, smul_eq_mul, hb, mul_left_comm,
    ENNReal.inv_mul_cancel hn hfin, mul_one]
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem regular_flatOn (V : Plane m n) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (flatOn V c).Regular := by
  let μV : Measure V.1 := Measure.hausdorffMeasure (m : ℝ)
  haveI : Measure.IsAddHaarMeasure μV := by
    dsimp [μV]
    simpa only [V.property] using
      (inferInstance : Measure.IsAddHaarMeasure
        (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1))
  haveI : IsFiniteMeasureOnCompacts (μV.map (fun v : V.1 => (v : Euclidean n))) := by
    constructor
    intro K hK
    rw [Measure.map_apply continuous_subtype_val.measurable hK.measurableSet]
    exact (V.1.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK).measure_lt_top
  haveI : IsFiniteMeasureOnCompacts
      ((Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))) := by
    rw [← map_hausdorffMeasure_subtype_eq_restrict V]
    exact inferInstanceAs (IsFiniteMeasureOnCompacts
      (μV.map (fun v : V.1 => (v : Euclidean n))))
  haveI : IsFiniteMeasureOnCompacts (flatOn V c) :=
    IsFiniteMeasureOnCompacts.smul _ hc
  infer_instance
theorem flatOn_ball_pos (V : Plane m n) {c : ℝ≥0∞} (hc : 0 < c)
    {z : Euclidean n} (hz : z ∈ V.1) {r : ℝ} (hr : 0 < r) :
    0 < flatOn V c (ball z r) := by
  let μV : Measure V.1 := Measure.hausdorffMeasure (m : ℝ)
  haveI : Measure.IsAddHaarMeasure μV := by
    dsimp [μV]
    simpa only [V.property] using
      (inferInstance : Measure.IsAddHaarMeasure
        (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1))
  have hball : (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))
      (ball z r) = μV (ball (⟨z, hz⟩ : V.1) r) := by
    rw [← map_hausdorffMeasure_subtype_eq_restrict V,
      Measure.map_apply continuous_subtype_val.measurable measurableSet_ball]
    rfl
  rw [flatOn, Measure.smul_apply, smul_eq_mul, hball]
  exact ENNReal.mul_pos hc.ne' (measure_ball_pos μV _ hr).ne'
end Preiss
end
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem flatOn_support (V : Plane m n) {c : ℝ≥0∞} (hc : 0 < c) :
    (flatOn V c).support = (V.1 : Set (Euclidean n)) := by
  rw [flatOn, measure_support_smul _ hc.ne']
  apply Set.Subset.antisymm
  · intro x hx
    have h := (Measure.support_restrict_subset hx).1
    rwa [V.1.closed_of_finiteDimensional.closure_eq] at h
  · intro x hx
    apply Metric.nhds_basis_ball.mem_measureSupport.mpr
    intro r hr
    simpa only [flatOn, one_smul] using
      (flatOn_ball_pos V (c := 1) zero_lt_one hx hr)
theorem regular_unitFlat (V : Plane m n) : (unitFlat V).Regular := by
  letI : (flatOn V 1).Regular := regular_flatOn V ENNReal.one_ne_top
  have hB : flatOn V 1 (closedBall 0 1) ≠ 0 :=
    ((flatOn_ball_pos V (c := 1) zero_lt_one V.1.zero_mem zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)).ne'
  exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr hB)
theorem unitFlat_support (V : Plane m n) : (unitFlat V).support = (V.1 : Set (Euclidean n)) := by
  letI : (flatOn V 1).Regular := regular_flatOn V ENNReal.one_ne_top
  have hB : flatOn V 1 (closedBall 0 1) ≠ ∞ :=
    (isCompact_closedBall (0 : Euclidean n) 1).measure_lt_top.ne
  rw [unitFlat, measure_support_smul _ (ENNReal.inv_ne_zero.mpr hB), flatOn_support V zero_lt_one]
theorem isFlat_unitFlat (V : Plane m n) : IsFlat m (unitFlat V) := by
  letI : (flatOn V 1).Regular := regular_flatOn V ENNReal.one_ne_top
  have hBpos : 0 < flatOn V 1 (closedBall 0 1) :=
    (flatOn_ball_pos V (c := 1) zero_lt_one V.1.zero_mem zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)
  have hBfin : flatOn V 1 (closedBall 0 1) ≠ ∞ :=
    (isCompact_closedBall (0 : Euclidean n) 1).measure_lt_top.ne
  refine ⟨V, (flatOn V 1 (closedBall 0 1))⁻¹, ENNReal.inv_pos.mpr hBfin,
    lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hBpos.ne'), ?_⟩
  simp only [unitFlat, flatOn, one_smul]
theorem unitFlat_ne_zero (V : Plane m n) : unitFlat V ≠ 0 := by
  intro hz
  have hx : (0 : Euclidean n) ∈ (unitFlat V).support := by
    rw [unitFlat_support]
    exact V.1.zero_mem
  simpa [hz] using hx
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem isUnitUniform_unitFlat (V : Plane m n) : IsUnitUniform m (unitFlat V) := by
  refine ⟨regular_unitFlat V, ?_, ?_⟩
  · rw [unitFlat_support]
    exact V.1.zero_mem
  · intro x hx r hr
    rw [unitFlat_support] at hx
    exact unitFlat_closedBall V x hx hr
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem uniformWithConstant_eq_flat_of_support_subset_plane (hm : 0 < m)
    (ν : Measure (Euclidean n)) {q : ℝ} (hν : IsUniformWithConstant m q ν)
    (V : Plane m n) (hsupp : ν.support ⊆ (V.1 : Set (Euclidean n))) :
    ν = ENNReal.ofReal q • unitFlat V := by
  obtain ⟨L, hLV⟩ := exists_linearIsometry_range_plane V
  obtain ⟨μ, hμ, hmap, _, _⟩ := uniformWithConstant_transport L ν hν (by rwa [hLV])
  have href : IsUniformWithConstant m q (ENNReal.ofReal q • unitFlat V) := by
    simpa only [mul_one] using uniformWithConstant_smul (unitFlat V)
      ((isUnitUniform_iff_constant_one _).mp (isUnitUniform_unitFlat V)).1 hν.2.2.1
  have hrefsupp : (ENNReal.ofReal q • unitFlat V).support ⊆ Set.range L := by
    rw [measure_support_smul _ (ENNReal.ofReal_pos.mpr hν.2.2.1).ne', unitFlat_support, hLV]
  obtain ⟨κ, hκ, hκmap, _, _⟩ :=
    uniformWithConstant_transport L (ENNReal.ofReal q • unitFlat V) href hrefsupp
  have heq := uniformWithConstant_eq_of_fullDimension hm μ κ hμ hκ
  calc ν = μ.map L := hmap.symm
    _ = κ.map L := congrArg (fun ρ : Measure (Euclidean m) => ρ.map L) heq
    _ = ENNReal.ofReal q • unitFlat V := hκmap
theorem unitUniform_eq_flat_of_support_subset_plane (hm : 0 < m)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν)
    (V : Plane m n) (hsupp : ν.support ⊆ (V.1 : Set (Euclidean n))) :
    ν = unitFlat V := by
  simpa using uniformWithConstant_eq_flat_of_support_subset_plane hm ν
    ((isUnitUniform_iff_constant_one ν).mp hν).1 V hsupp
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def proj (V : Plane m n) (x : Euclidean n) : Euclidean n :=
  V.1.orthogonalProjectionOnto x
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end
section
open MeasureTheory Metric Set
namespace Preiss
variable {m n : ℕ}
end Preiss
end
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal MeasureTheory
namespace Preiss
variable {n m : ℕ}
end Preiss
/-
Local research adaptation of tdwag123/PreissFormalization
https://github.com/tdwag123/PreissFormalization
Sources preserved in refs/pr.  Not cleared for redistribution.
-/
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
theorem bilinear_diagonal_eq_sum_orthonormalBasis
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] F) (v : E) :
    A v v = ∑ i, ∑ j, (inner ℝ (e i) v * inner ℝ (e j) v) • A (e i) (e j) := by
  classical
  conv_lhs => rw [← e.sum_repr v]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
    ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul, OrthonormalBasis.repr_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
theorem tendsto_weighted_integral_finite_linear_combination
    {X I J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : Measure X) (l : Filter I) (weight : I → X → ℝ) (scale : I → ℝ)
    (f : J → X → ℝ) (a L : J → ℝ)
    (hint : ∀ j, ∀ᶠ i in l, Integrable (fun x => weight i x * f j x) μ)
    (hlim : ∀ j, Tendsto (fun i => scale i * ∫ x, weight i x * f j x ∂μ) l (𝓝 (L j))) :
    (∀ᶠ i in l, Integrable (fun x => weight i x * ∑ j, a j * f j x) μ) ∧
    Tendsto (fun i => scale i * ∫ x, weight i x * ∑ j, a j * f j x ∂μ)
      l (𝓝 (∑ j, a j * L j)) := by
  classical
  have heq (i : I) : (fun x => weight i x * ∑ j, a j * f j x) =
      (fun x => ∑ j, a j * (weight i x * f j x)) := by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hall : ∀ᶠ i in l, ∀ j, Integrable (fun x => weight i x * f j x) μ :=
    eventually_all.mpr hint
  constructor
  · filter_upwards [hall] with i hi
    rw [heq]
    exact integrable_finsetSum _ (fun j _ => (hi j).const_mul (a j))
  · have ht := tendsto_finsetSum Finset.univ (fun j _ => (hlim j).const_mul (a j))
    apply ht.congr'
    filter_upwards [hall] with i hi
    rw [heq, integral_finsetSum _ (fun j _ => (hi j).const_mul (a j))]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def bilinearTrace (A : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ E (InnerProductSpace.continuousLinearMapOfBilin A).toLinearMap
noncomputable def restrictBilinear (A : E →L[ℝ] E →L[ℝ] ℝ) (V : Submodule ℝ E) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V E ℝ).flip V.subtypeL).comp (A.comp V.subtypeL)
theorem bilinearTrace_eq_sum_diagonal {ι : Type*} [Fintype ι]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (e : OrthonormalBasis ι ℝ E) :
    bilinearTrace A = ∑ i, A (e i) (e i) := by
  classical
  rw [bilinearTrace, LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (e i) (InnerProductSpace.continuousLinearMapOfBilin A (e i)) = _
  rw [real_inner_comm, InnerProductSpace.continuousLinearMapOfBilin_apply]
end Preiss
end
section
open scoped BigOperators
namespace Preiss
theorem iteratedDeriv_id_mul_zero {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun t => t * f t) 0 = n * iteratedDeriv (n - 1) f 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf]
  simp only [iteratedDeriv_fun_id_zero]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b hb hb1
    simp [hb1]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim
theorem iteratedDeriv_exp_quadratic_even (a : ℝ) (j : ℕ) :
    iteratedDeriv (2 * j) (fun t : ℝ => Real.exp (a * t ^ 2 / 2)) 0 =
      ((2 * j).factorial : ℝ) / (2 ^ j * (j.factorial : ℝ)) * a ^ j := by
  let f : ℝ → ℝ := fun t => Real.exp (a * t ^ 2 / 2)
  have hd : deriv f = fun t => a * (t * f t) := by
    funext t
    have h := (((hasDerivAt_id t).pow 2).const_mul a).div_const 2
    have h' := h.exp
    convert h'.deriv using 1 <;> dsimp [f] <;> ring
  have hsmooth (k : ℕ) : ContDiffAt ℝ k f 0 := by dsimp [f]; fun_prop
  change iteratedDeriv (2 * j) f 0 = _
  induction j with
  | zero => simp [f]
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iteratedDeriv_succ', hd,
      iteratedDeriv_const_mul_field,
      iteratedDeriv_id_mul_zero (by omega) f (hsmooth _)]
    simp only [Nat.add_sub_cancel, ih]
    rw [show (2 * j + 1 + 1).factorial =
      (2 * j + 2) * (2 * j + 1) * (2 * j).factorial by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring]
    rw [Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
    have hpow : (2 : ℝ) ^ j ≠ 0 := by positivity
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    <;> ring
end Preiss
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Preiss
theorem integral_gaussianReal_zero_pow_even (v : ℝ≥0) (j : ℕ) :
    (∫ x : ℝ, x ^ (2 * j) ∂gaussianReal 0 v) =
      ((2 * j).factorial : ℝ) / (2 ^ j * (j.factorial : ℝ)) * (v : ℝ) ^ j := by
  have hzero : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp
  calc
    _ = iteratedDeriv (2 * j) (mgf id (gaussianReal 0 v)) 0 := by
      simpa only [Pi.pow_apply, id_eq] using (iteratedDeriv_mgf_zero hzero (2 * j)).symm
    _ = _ := by
      rw [mgf_id_gaussianReal]
      simpa only [zero_mul, zero_add] using iteratedDeriv_exp_quadratic_even (v : ℝ) j
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem gaussian_integral_inner_pow_even (y : E) (j : ℕ) :
    (∫ v, (inner ℝ y v) ^ (2 * j) ∂stdGaussian E) =
      ((2 * j).factorial : ℝ) / (2 ^ j * (j.factorial : ℝ)) * ‖y‖ ^ (2 * j) := by
  let L : E →L[ℝ] ℝ := innerSL ℝ y
  have hmean : (∫ v, L v ∂stdGaussian E) = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]
  have hmap : (stdGaussian E).map L = gaussianReal 0 (‖y‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, hmean, variance_dual_stdGaussian]
    simp only [L, innerSL_apply_norm]
  calc
    (∫ v, (inner ℝ y v) ^ (2 * j) ∂stdGaussian E) =
        ∫ t : ℝ, t ^ (2 * j) ∂(stdGaussian E).map L := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [hmap, integral_gaussianReal_zero_pow_even]
      simp only [Real.coe_toNNReal _ (sq_nonneg _), ← pow_mul]
theorem integrable_gaussian_inner_pow (y : E) (k : ℕ) :
    Integrable (fun v => (inner ℝ y v) ^ k) (stdGaussian E) := by
  have hLp : MemLp (fun v => inner ℝ y v) (k : ℝ≥0∞) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) (k : ℝ≥0∞) (by simp)).const_inner y
  apply hLp.integrable_norm_pow'.mono' (by fun_prop)
  filter_upwards [] with v
  simp only [norm_pow, le_refl]
theorem gaussian_integral_inner_sq_mul_inner_sq (y z : E) :
    (∫ v, (inner ℝ y v) ^ 2 * (inner ℝ z v) ^ 2 ∂stdGaussian E) =
      ‖y‖ ^ 2 * ‖z‖ ^ 2 + 2 * (inner ℝ y z) ^ 2 := by
  have hi (u : E) : Integrable (fun v => (inner ℝ u v) ^ 4) (stdGaussian E) :=
    integrable_gaussian_inner_pow u 4
  have hfour (u : E) : (∫ v, (inner ℝ u v) ^ 4 ∂stdGaussian E) = 3 * ‖u‖ ^ 4 := by
    convert gaussian_integral_inner_pow_even u 2 using 1 <;> norm_num
  calc
    _ = ∫ v, (((inner ℝ (y + z) v) ^ 4 + (inner ℝ (y - z) v) ^ 4 -
      2 * (inner ℝ y v) ^ 4 - 2 * (inner ℝ z v) ^ 4) / 12) ∂stdGaussian E := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [inner_add_left, inner_sub_left]
      ring
    _ = (3 * ‖y + z‖ ^ 4 + 3 * ‖y - z‖ ^ 4 - 2 * (3 * ‖y‖ ^ 4) -
        2 * (3 * ‖z‖ ^ 4)) / 12 := by
      have hs : Integrable (fun v => (inner ℝ (y+z) v)^4 + (inner ℝ (y-z) v)^4)
          (stdGaussian E) := (hi (y+z)).fun_add (hi (y-z))
      have hd : Integrable (fun v => (inner ℝ (y+z) v)^4 + (inner ℝ (y-z) v)^4 -
          2 * (inner ℝ y v)^4) (stdGaussian E) := hs.sub' ((hi y).const_mul 2)
      rw [integral_div, integral_sub hd ((hi z).const_mul 2),
        integral_sub hs ((hi y).const_mul 2),
        integral_add (hi (y + z)) (hi (y - z)), integral_const_mul, integral_const_mul]
      rw [hfour, hfour, hfour, hfour]
    _ = _ := by
      simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm_add_sq_real, norm_sub_sq_real]
      ring
theorem integrable_gaussian_inner_prod {ι : Type*} [Fintype ι] (u : ι → E) :
    Integrable (fun v => ∏ i, inner ℝ (u i) v) (stdGaussian E) := by
  have hn : Integrable (fun v : E => ‖v‖ ^ Fintype.card ι) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) (Fintype.card ι) (by simp)).integrable_norm_pow'
  apply (hn.const_mul (∏ i, ‖u i‖)).mono' (by fun_prop)
  filter_upwards [] with v
  calc
    ‖∏ i, inner ℝ (u i) v‖ = ∏ i, ‖inner ℝ (u i) v‖ := norm_prod _ _
    _ ≤ ∏ i, (‖u i‖ * ‖v‖) := Finset.prod_le_prod
      (fun i _ => norm_nonneg _) (fun i _ => norm_inner_le_norm _ _)
    _ = (∏ i, ‖u i‖) * ‖v‖ ^ Fintype.card ι := by simp [Finset.prod_mul_distrib]
theorem integrable_gaussian_four_inner (a b c d : E) :
    Integrable (fun v => inner ℝ a v * inner ℝ b v * inner ℝ c v * inner ℝ d v)
      (stdGaussian E) := by
  simpa [Fin.prod_univ_four] using integrable_gaussian_inner_prod ![a,b,c,d]
theorem gaussian_integral_four_inner (a b c d : E) :
    (∫ v, inner ℝ a v * inner ℝ b v * inner ℝ c v * inner ℝ d v ∂stdGaussian E) =
      inner ℝ a b * inner ℝ c d + inner ℝ a c * inner ℝ b d +
        inner ℝ a d * inner ℝ b c := by
  have hi (u w : E) : Integrable (fun v => (inner ℝ u v)^2 * (inner ℝ w v)^2)
      (stdGaussian E) := by
    convert integrable_gaussian_four_inner u u w w using 1
    funext v
    ring
  calc
    _ = ∫ v, (((inner ℝ (a+b) v)^2 * (inner ℝ (c+d) v)^2 -
      (inner ℝ (a+b) v)^2 * (inner ℝ (c-d) v)^2 -
      (inner ℝ (a-b) v)^2 * (inner ℝ (c+d) v)^2 +
      (inner ℝ (a-b) v)^2 * (inner ℝ (c-d) v)^2) / 16) ∂stdGaussian E := by
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [inner_add_left, inner_sub_left]
      ring
    _ = ((‖a+b‖^2 * ‖c+d‖^2 + 2 * (inner ℝ (a+b) (c+d))^2) -
      (‖a+b‖^2 * ‖c-d‖^2 + 2 * (inner ℝ (a+b) (c-d))^2) -
      (‖a-b‖^2 * ‖c+d‖^2 + 2 * (inner ℝ (a-b) (c+d))^2) +
      (‖a-b‖^2 * ‖c-d‖^2 + 2 * (inner ℝ (a-b) (c-d))^2)) / 16 := by
      have hd : Integrable (fun v => (inner ℝ (a+b) v)^2 * (inner ℝ (c+d) v)^2 -
          (inner ℝ (a+b) v)^2 * (inner ℝ (c-d) v)^2) (stdGaussian E) := (hi (a+b) (c+d)).sub' (hi (a+b) (c-d))
      have hdd : Integrable (fun v => (inner ℝ (a+b) v)^2 * (inner ℝ (c+d) v)^2 -
          (inner ℝ (a+b) v)^2 * (inner ℝ (c-d) v)^2 -
          (inner ℝ (a-b) v)^2 * (inner ℝ (c+d) v)^2) (stdGaussian E) := hd.sub' (hi (a-b) (c+d))
      rw [integral_div, integral_add hdd (hi (a-b) (c-d)),
        integral_sub hd (hi (a-b) (c+d)),
        integral_sub (hi (a+b) (c+d)) (hi (a+b) (c-d))]
      rw [gaussian_integral_inner_sq_mul_inner_sq,
        gaussian_integral_inner_sq_mul_inner_sq,
        gaussian_integral_inner_sq_mul_inner_sq,
        gaussian_integral_inner_sq_mul_inner_sq]
    _ = _ := by
      simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_left,
        inner_add_right, inner_sub_right]
      ring
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem gaussian_integral_bilinear_eq_trace (A : E →L[ℝ] E →L[ℝ] ℝ) :
    (∫ v, A v v ∂stdGaussian E) = bilinearTrace A := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let T := InnerProductSpace.continuousLinearMapOfBilin A
  have hLp : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have hcov (u v : E) :
      (∫ z, inner ℝ u z * inner ℝ v z ∂stdGaussian E) = inner ℝ u v := by
    calc
      _ = covarianceBilin (stdGaussian E) u v := by
        simpa only [id_eq, integral_id_stdGaussian, sub_zero] using
          (covarianceBilin_apply hLp u v).symm
      _ = inner ℝ u v := by rw [covarianceBilin_stdGaussian]; rfl
  have hdecomp (x : E) :
      A x x = ∑ i, inner ℝ (e i) x * inner ℝ (T (e i)) x := by
    calc
      A x x = A (∑ i, e.repr x i • e i) x := by rw [e.sum_repr]
      _ = ∑ i, e.repr x i * A (e i) x := by simp
      _ = _ := by
        dsimp [T]
        simp only [OrthonormalBasis.repr_apply_apply,
          InnerProductSpace.continuousLinearMapOfBilin_apply]
  simp_rw [hdecomp]
  rw [integral_finsetSum]
  · rw [bilinearTrace_eq_sum_diagonal A e]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcov]
    dsimp [T]
    rw [real_inner_comm, InnerProductSpace.continuousLinearMapOfBilin_apply]
  · intro i _
    exact (hLp.const_inner (e i)).integrable_mul (hLp.const_inner (T (e i)))
theorem gaussian_integral_bilinear_sq {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ u v, A u v = A v u) :
    (∫ v, (A v v) ^ 2 ∂stdGaussian E) =
      (bilinearTrace A) ^ 2 + 2 * ∑ i, ∑ j, (A (e i) (e j)) ^ 2 := by
  classical
  let T := InnerProductSpace.continuousLinearMapOfBilin A
  have hT (u v : E) : inner ℝ (T u) v = A u v :=
    InnerProductSpace.continuousLinearMapOfBilin_apply A u v
  have hdecomp (v : E) : A v v = ∑ i, inner ℝ (e i) v * inner ℝ (T (e i)) v := by
    calc
      _ = A (∑ i, e.repr v i • e i) v := by rw [e.sum_repr]
      _ = ∑ i, e.repr v i * A (e i) v := by simp
      _ = _ := by simp only [OrthonormalBasis.repr_apply_apply, hT]
  have hsq (v : E) : (A v v)^2 = ∑ i, ∑ j,
      inner ℝ (e i) v * inner ℝ (T (e i)) v * inner ℝ (e j) v * inner ℝ (T (e j)) v := by
    rw [hdecomp, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfirst : (∑ i, ∑ j, inner ℝ (e i) (T (e i)) * inner ℝ (e j) (T (e j))) =
      (bilinearTrace A)^2 := by
    simp_rw [real_inner_comm (T _) (e _), hT]
    rw [bilinearTrace_eq_sum_diagonal A e, pow_two, Finset.sum_mul_sum]
  have hsecond : (∑ i, ∑ j, inner ℝ (e i) (e j) * inner ℝ (T (e i)) (T (e j))) =
      ∑ i, ∑ j, (A (e i) (e j))^2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [orthonormal_iff_ite.mp e.orthonormal, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, real_inner_self_eq_norm_sq, ← e.sum_sq_inner_left (T (e i))]
    simp only [Finset.mem_univ, if_true, hT]
  have hthird : (∑ i, ∑ j, inner ℝ (e i) (T (e j)) * inner ℝ (T (e i)) (e j)) =
      ∑ i, ∑ j, (A (e i) (e j))^2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (T (e j)) (e i), hT, hT, hA (e j) (e i), pow_two]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => integrable_gaussian_four_inner (e i) (T (e i)) (e j) (T (e j))))]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_gaussian_four_inner _ _ _ _),
    gaussian_integral_four_inner, Finset.sum_add_distrib]
  rw [hfirst, hsecond, hthird]
  ring
theorem gaussian_integral_bilinear_sq_ge_trace_sq
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : ∀ u v, A u v = A v u)
    (hdim : 0 < Module.finrank ℝ E) :
    (1 + 2 / (Module.finrank ℝ E : ℝ)) * (bilinearTrace A) ^ 2 ≤
      ∫ v, (A v v) ^ 2 ∂stdGaussian E := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let S : ℝ := ∑ i, ∑ j, (A (e i) (e j)) ^ 2
  have hd : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hdiag : (∑ i, (A (e i) (e i)) ^ 2) ≤ S := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => sq_nonneg (A (e i) (e j))) (Finset.mem_univ i)
  have htrace : (bilinearTrace A) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ i, (A (e i) (e i)) ^ 2 := by
    rw [bilinearTrace_eq_sum_diagonal A e]
    simpa using sq_sum_le_card_mul_sum_sq
      (s := Finset.univ) (f := fun i => A (e i) (e i))
  have htraceS : (bilinearTrace A) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * S :=
    htrace.trans (mul_le_mul_of_nonneg_left hdiag hd.le)
  calc
    (1 + 2 / (Module.finrank ℝ E : ℝ)) * (bilinearTrace A) ^ 2 =
        (bilinearTrace A) ^ 2 + 2 * (bilinearTrace A) ^ 2 /
          (Module.finrank ℝ E : ℝ) := by ring
    _ ≤ (bilinearTrace A) ^ 2 + 2 * S := by
      apply add_le_add le_rfl
      apply (div_le_iff₀ hd).mpr
      nlinarith
    _ = ∫ v, (A v v) ^ 2 ∂stdGaussian E :=
      (gaussian_integral_bilinear_sq e A hA).symm
theorem integrable_gaussian_bilinear_diagonal
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E →L[ℝ] F) :
    Integrable (fun v => A v v) (stdGaussian E) := by
  classical
  let e := stdOrthonormalBasis ℝ E
  have hdecomp (v : E) : A v v = ∑ i, ∑ j,
      (inner ℝ (e i) v * inner ℝ (e j) v) • A (e i) (e j) := by
    conv_lhs => rw [← e.sum_repr v]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
      ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul, OrthonormalBasis.repr_apply_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  simp_rw [hdecomp]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hLp : MemLp (id : E → E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  exact ((hLp.const_inner (e i)).integrable_mul (hLp.const_inner (e j))).smul_const _
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Preiss
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
theorem integrable_gaussian_norm_sq_bilinear (A : E →L[ℝ] E →L[ℝ] F) :
    Integrable (fun v => ‖A v v‖ ^ 2) (stdGaussian E) := by
  have h4 : Integrable (fun v : E => ‖v‖ ^ 4) (stdGaussian E) :=
    (IsGaussian.memLp_id (stdGaussian E) (4 : ℝ≥0∞) (by norm_num)).integrable_norm_pow'
  apply (h4.const_mul (‖A‖ ^ 2)).mono' (by fun_prop)
  filter_upwards [] with v
  have hA : ‖A v v‖ ≤ ‖A‖ * ‖v‖ ^ 2 := by
    calc
      ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
      _ ≤ (‖A‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
      _ = _ := by ring
  change ‖‖A v v‖ ^ 2‖ ≤ ‖A‖ ^ 2 * ‖v‖ ^ 4
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖A v v‖ ^ 2 ≤ (‖A‖ * ‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
    _ = ‖A‖ ^ 2 * ‖v‖ ^ 4 := by ring
theorem gaussian_integral_norm_sq_bilinear_of_mean_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F)
    (A : E →L[ℝ] E →L[ℝ] F) (hsymm : ∀ u v, A u v = A v u)
    (hmean : (∫ v, A v v ∂stdGaussian E) = 0) :
    (∫ v, ‖A v v‖ ^ 2 ∂stdGaussian E) = 2 * ∑ i, ∑ j, ‖A (e i) (e j)‖ ^ 2 := by
  classical
  let Q (l : κ) : E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E F ℝ) (innerSL ℝ (f l))).comp A
  have hQ (l : κ) (u v : E) : Q l u v = inner ℝ (f l) (A u v) := rfl
  have htrace (l : κ) : bilinearTrace (Q l) = 0 := by
    rw [← gaussian_integral_bilinear_eq_trace]
    change (∫ v, (innerSL ℝ (f l)) (A v v) ∂stdGaussian E) = 0
    rw [(innerSL ℝ (f l)).integral_comp_comm (integrable_gaussian_bilinear_diagonal A),
      hmean, map_zero]
  have hQint (l : κ) : Integrable (fun v => (Q l v v)^2) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_gaussian_norm_sq_bilinear (Q l)
  have hformula (l : κ) :
      (∫ v, (Q l v v)^2 ∂stdGaussian E) = 2 * ∑ i, ∑ j, (Q l (e i) (e j))^2 := by
    rw [gaussian_integral_bilinear_sq e (Q l) (fun u v => by rw [hQ, hQ, hsymm]),
      htrace, zero_pow (by decide : 2 ≠ 0), zero_add]
  have hdecomp (v : E) : ‖A v v‖^2 = ∑ l, (Q l v v)^2 := by
    simpa only [hQ] using (f.sum_sq_inner_right (A v v)).symm
  simp_rw [hdecomp]
  rw [integral_finsetSum _ (fun l _ => hQint l)]
  simp_rw [hformula]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [hQ] using f.sum_sq_inner_right (A (e i) (e j))
end Preiss
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
namespace Preiss
theorem gaussian_bilinear_contraction_of_weighted_moment_limits
    {X I E F ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F)
    (μ : Measure X) (l : Filter I) [l.NeBot]
    (weight : I → X → ℝ) (scale : I → ℝ) (p : X → E) (q : X → F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] E →L[ℝ] F)
    (hsymm : ∀ u v, ω u v = ω v u)
    (hmean : (∫ v, ω v v ∂stdGaussian E) = 0)
    (hint₂ : ∀ i j, ∀ᶠ t in l,
      Integrable (fun x => weight t x * (inner ℝ (e i) (p x) * inner ℝ (e j) (p x))) μ)
    (hlim₂ : ∀ i j, Tendsto (fun t => scale t * ∫ x,
      weight t x * (inner ℝ (e i) (p x) * inner ℝ (e j) (p x)) ∂μ)
      l (𝓝 (inner ℝ (e i) (e j) / 2)))
    (hint₃ : ∀ i j, ∀ᶠ t in l,
      Integrable (fun x => weight t x * (inner ℝ (e i) (p x) * inner ℝ (e j) (p x) *
        inner ℝ (ω (e i) (e j)) (q x))) μ)
    (hlim₃ : ∀ i j, Tendsto (fun t => scale t * ∫ x,
      weight t x * (inner ℝ (e i) (p x) * inner ℝ (e j) (p x) *
        inner ℝ (ω (e i) (e j)) (q x)) ∂μ) l (𝓝 (‖ω (e i) (e j)‖^2 / 8)))
    (hzero : Tendsto (fun t => scale t * ∫ x, weight t x *
      (A (p x) (p x) + inner ℝ (ω (p x) (p x)) (q x)) ∂μ) l (𝓝 0)) :
    (∫ v, ‖ω v v‖^2 ∂stdGaussian E) = -8 * ∫ v, A v v ∂stdGaussian E := by
  classical
  let Q (ij : ι × ι) (x : X) := inner ℝ (e ij.1) (p x) * inner ℝ (e ij.2) (p x)
  let a (ij : ι × ι) := A (e ij.1) (e ij.2)
  let L (ij : ι × ι) := inner ℝ (e ij.1) (e ij.2) / 2
  have hquad := tendsto_weighted_integral_finite_linear_combination μ l weight scale Q a L
    (fun ij => hint₂ ij.1 ij.2) (fun ij => hlim₂ ij.1 ij.2)
  have hQ (x : X) : (∑ ij : ι × ι, a ij * Q ij x) = A (p x) (p x) := by
    dsimp only [a, Q]
    rw [Fintype.sum_prod_type, bilinear_diagonal_eq_sum_orthonormalBasis e A (p x)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [smul_eq_mul]
    ring
  simp_rw [hQ] at hquad
  have hL : (∑ ij : ι × ι, a ij * L ij) = bilinearTrace A / 2 := by
    rw [bilinearTrace_eq_sum_diagonal A e]
    simp [a, L, Fintype.sum_prod_type, e.inner_eq_ite, Finset.sum_div, ite_div, mul_ite, div_eq_mul_inv, Finset.sum_mul]
  rw [hL] at hquad
  let T (ij : ι × ι) (x : X) := Q ij x * inner ℝ (ω (e ij.1) (e ij.2)) (q x)
  let N (ij : ι × ι) := ‖ω (e ij.1) (e ij.2)‖^2 / 8
  have hmixed := tendsto_weighted_integral_finite_linear_combination μ l weight scale T
    (fun _ => 1) N (fun ij => hint₃ ij.1 ij.2) (fun ij => hlim₃ ij.1 ij.2)
  have hT (x : X) : (∑ ij : ι × ι, (1 : ℝ) * T ij x) =
      inner ℝ (ω (p x) (p x)) (q x) := by
    dsimp only [T, Q]
    rw [Fintype.sum_prod_type, bilinear_diagonal_eq_sum_orthonormalBasis e ω (p x)]
    simp only [one_mul, sum_inner, real_inner_smul_left]
  simp_rw [hT] at hmixed
  have hN : (∑ ij : ι × ι, (1 : ℝ) * N ij) =
      (∑ i, ∑ j, ‖ω (e i) (e j)‖^2) / 8 := by
    simp only [N, one_mul, Fintype.sum_prod_type, Finset.sum_div]
  rw [hN] at hmixed
  have htotal : Tendsto (fun t => scale t * ∫ x, weight t x *
      (A (p x) (p x) + inner ℝ (ω (p x) (p x)) (q x)) ∂μ)
      l (𝓝 (bilinearTrace A / 2 + (∑ i, ∑ j, ‖ω (e i) (e j)‖^2) / 8)) := by
    apply (hquad.2.add hmixed.2).congr'
    filter_upwards [hquad.1, hmixed.1] with t htA htω
    have hsum : (fun x => weight t x * (A (p x) (p x) + inner ℝ (ω (p x) (p x)) (q x))) =
        (fun x => weight t x * A (p x) (p x) + weight t x * inner ℝ (ω (p x) (p x)) (q x)) := by
      funext x
      ring
    rw [hsum, integral_add htA htω]
    ring
  have heq := tendsto_nhds_unique hzero htotal
  rw [gaussian_integral_norm_sq_bilinear_of_mean_zero e f ω hsymm hmean,
    gaussian_integral_bilinear_eq_trace]
  nlinarith
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology
namespace Preiss
theorem tendsto_weighted_integral_mul_of_square_limits
    {X I : Type*} [MeasurableSpace X] (μ : Measure X) (l : Filter I)
    (weight : I → X → ℝ) (scale : I → ℝ) (f g h : X → ℝ)
    (hints : ∀ᶠ i in l,
      Integrable (fun x => weight i x * (f x + g x)^2 * h x) μ ∧
      Integrable (fun x => weight i x * (f x)^2 * h x) μ ∧
      Integrable (fun x => weight i x * (g x)^2 * h x) μ)
    (a b c : ℝ)
    (ha : Tendsto (fun i => scale i * ∫ x, weight i x * (f x + g x)^2 * h x ∂μ) l (𝓝 a))
    (hb : Tendsto (fun i => scale i * ∫ x, weight i x * (f x)^2 * h x ∂μ) l (𝓝 b))
    (hc : Tendsto (fun i => scale i * ∫ x, weight i x * (g x)^2 * h x ∂μ) l (𝓝 c)) :
    Tendsto (fun i => scale i * ∫ x, weight i x * f x * g x * h x ∂μ)
      l (𝓝 ((a-b-c)/2)) := by
  have ht := ((ha.sub hb).sub hc).div_const 2
  apply ht.congr'
  filter_upwards [hints] with i hi
  have hfun : (fun x => weight i x * f x * g x * h x) =
      (fun x => (1/2 : ℝ) * ((weight i x * (f x+g x)^2 * h x -
        weight i x * (f x)^2 * h x) - weight i x * (g x)^2 * h x)) := by
    funext x
    ring
  have hsub : Integrable (fun x => weight i x * (f x+g x)^2 * h x -
      weight i x * (f x)^2 * h x) μ := hi.1.sub hi.2.1
  rw [hfun, integral_const_mul, integral_sub hsub hi.2.2,
    integral_sub hi.1 hi.2.1]
  ring
theorem integrable_weighted_mul_of_squares
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (weight f g h : X → ℝ)
    (hsum : Integrable (fun x => weight x * (f x+g x)^2 * h x) μ)
    (hf : Integrable (fun x => weight x * (f x)^2 * h x) μ)
    (hg : Integrable (fun x => weight x * (g x)^2 * h x) μ) :
    Integrable (fun x => weight x * f x * g x * h x) μ := by
  have hh := ((hsum.sub hf).sub hg).const_mul (1/2 : ℝ)
  convert hh using 1
  funext x
  dsimp only [Pi.sub_apply]
  ring
theorem tendsto_weighted_bilinear_mixed_of_diagonal_limits
    {X I E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure X) (l : Filter I) (weight : I → X → ℝ) (scale : I → ℝ)
    (p : X → E) (q : X → F) (A : E →L[ℝ] E →L[ℝ] F)
    (hsymm : ∀ u v, A u v = A v u)
    (hint : ∀ u w, ∀ᶠ i in l,
      Integrable (fun x => weight i x * (inner ℝ (p x) u)^2 * inner ℝ (q x) w) μ)
    (hlim : ∀ u w, Tendsto (fun i => scale i *
      ∫ x, weight i x * (inner ℝ (p x) u)^2 * inner ℝ (q x) w ∂μ)
      l (𝓝 (inner ℝ (A u u) w / 8)))
    (u v : E) (w : F) :
    Tendsto (fun i => scale i *
      ∫ x, weight i x * inner ℝ (p x) u * inner ℝ (p x) v * inner ℝ (q x) w ∂μ)
      l (𝓝 (inner ℝ (A u v) w / 8)) := by
  have hs : ∀ᶠ i in l,
      Integrable (fun x => weight i x * (inner ℝ (p x) u + inner ℝ (p x) v)^2 *
        inner ℝ (q x) w) μ ∧
      Integrable (fun x => weight i x * (inner ℝ (p x) u)^2 * inner ℝ (q x) w) μ ∧
      Integrable (fun x => weight i x * (inner ℝ (p x) v)^2 * inner ℝ (q x) w) μ := by
    filter_upwards [hint (u+v) w, hint u w, hint v w] with i hi hu hv
    exact ⟨by simpa only [inner_add_right] using hi, hu, hv⟩
  have hsum := hlim (u+v) w
  simp only [inner_add_right] at hsum
  have ht := tendsto_weighted_integral_mul_of_square_limits μ l weight scale
    (fun x => inner ℝ (p x) u) (fun x => inner ℝ (p x) v) (fun x => inner ℝ (q x) w)
    hs _ _ _ hsum (hlim u w) (hlim v w)
  convert ht using 1
  congr 1
  simp only [map_add, ContinuousLinearMap.add_apply, inner_add_left, hsymm v u]
  ring
end Preiss
end
section
open MeasureTheory
open scoped BigOperators
namespace Preiss
variable {n : ℕ}
noncomputable def gaussianMoment (μ : Measure (Euclidean n)) (k : ℕ)
    (s : ℝ) (u : Fin k → Euclidean n) : ℝ :=
  (2 * s) ^ k / (Nat.factorial k : ℝ) *
    (∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ)⁻¹ *
    ∫ z, (∏ i, inner ℝ z (u i)) * Real.exp (-s * ‖z‖ ^ 2) ∂μ
end Preiss
end
section
open scoped BigOperators
namespace Preiss
section Symmetrization
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
def symmetricContinuousMultilinearSubmodule :
    Submodule ℝ (ContinuousMultilinearMap ℝ (fun _ : ι => E) F) where
  carrier := {A | ∀ (σ : Equiv.Perm ι) (u : ι → E), A (u ∘ σ) = A u}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB σ u
    simp only [ContinuousMultilinearMap.add_apply]
    rw [hA σ u,hB σ u]
  smul_mem' := by
    intro c A hA σ u
    simp only [ContinuousMultilinearMap.smul_apply]
    rw [hA σ u]
noncomputable def symmetrizeContinuousMultilinearMap
    (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : ι => E) F := by
  classical
  exact (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm ι, A.domDomCongr σ
theorem symmetrizeContinuousMultilinearMap_apply_perm
    (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) F)
    (τ : Equiv.Perm ι) (u : ι → E) :
    symmetrizeContinuousMultilinearMap A (u ∘ τ) = symmetrizeContinuousMultilinearMap A u := by
  classical
  simp only [symmetrizeContinuousMultilinearMap, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => rfl)
theorem symmetrizeContinuousMultilinearMap_eq_self
    (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) F)
    (hA : ∀ (σ : Equiv.Perm ι) (u : ι → E), A (u ∘ σ) = A u) :
    symmetrizeContinuousMultilinearMap A = A := by
  classical
  ext u
  have hcard : (Fintype.card (Equiv.Perm ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hA' (σ : Equiv.Perm ι) : A (fun i => u (σ i)) = A u := hA σ u
  simp only [symmetrizeContinuousMultilinearMap, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.domDomCongr_apply,
    hA', Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
theorem comp_symmetrizeContinuousMultilinearMap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : F →L[ℝ] G) (A : ContinuousMultilinearMap ℝ (fun _ : ι => E) F) :
    T.compContinuousMultilinearMap (symmetrizeContinuousMultilinearMap A) =
      symmetrizeContinuousMultilinearMap (T.compContinuousMultilinearMap A) := by
  classical
  ext u
  simp only [symmetrizeContinuousMultilinearMap,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,map_smul,map_sum]
end Symmetrization
end Preiss
end
section
open MeasureTheory
open scoped BigOperators
namespace Preiss
variable {n : ℕ}
abbrev MomentForm (n k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Euclidean n) ℝ
noncomputable def momentBilinear (A : MomentForm n 2) :
    Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ :=
  ((continuousMultilinearCurryFin1 ℝ (Euclidean n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    A.curryLeft
theorem momentBilinear_apply (A : MomentForm n 2) (u v : Euclidean n) :
    momentBilinear A u v = A (Fin.cons u (fun _ => v)) := by
  rfl
noncomputable def momentKernel (k : ℕ) (z : Euclidean n) : MomentForm n k :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun _ => innerSL ℝ z)
theorem momentKernel_apply (k : ℕ) (z : Euclidean n) (u : Fin k → Euclidean n) :
    momentKernel k z u = ∏ i, inner ℝ z (u i) := by
  rfl
theorem continuous_momentKernel (k : ℕ) : Continuous (momentKernel (n := n) k) := by
  let g : ContinuousMultilinearMap ℝ
      (fun _ : Fin k => Euclidean n →L[ℝ] ℝ) (MomentForm n k) :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMapLRight
  exact g.cont.comp (continuous_pi fun _ => (innerSL ℝ).continuous)
theorem momentKernel_smul (k : ℕ) (z : Euclidean n) (a : ℝ) :
    momentKernel k (a • z) = (a ^ k) • momentKernel k z := by
  ext u
  simp [momentKernel_apply, inner_smul_left, Finset.prod_mul_distrib]
theorem norm_momentKernel_le (k : ℕ) (z : Euclidean n) :
    ‖momentKernel k z‖ ≤ ‖z‖ ^ k := by
  simpa [momentKernel] using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ) (fun _ => innerSL ℝ z)
theorem norm_momentKernel {n : ℕ} (k : ℕ) (z : Euclidean n) :
    ‖momentKernel k z‖ = ‖z‖ ^ k := by
  apply le_antisymm (norm_momentKernel_le k z)
  by_cases hz : ‖z‖ ^ k = 0
  · simpa only [hz] using norm_nonneg (momentKernel k z)
  · have hpos : 0 < ‖z‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have h := (momentKernel k z).le_opNorm (fun _ => z)
    have hdiag : ‖z‖ ^ k * ‖z‖ ^ k ≤ ‖momentKernel k z‖ * ‖z‖ ^ k := by
      simpa [momentKernel_apply, real_inner_self_eq_norm_sq, pow_two, mul_pow] using h
    exact (mul_le_mul_iff_left₀ hpos).mp (by simpa only [mul_comm] using hdiag)
noncomputable def gaussianMass (μ : Measure (Euclidean n)) (s : ℝ) : ℝ :=
  ∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ
noncomputable def gaussianMomentForm (μ : Measure (Euclidean n)) (k : ℕ)
    (s : ℝ) : MomentForm n k :=
  ((2 * s) ^ k / (Nat.factorial k : ℝ) * (gaussianMass μ s)⁻¹) •
    ∫ z, Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z ∂μ
theorem gaussianMomentForm_apply (μ : Measure (Euclidean n)) (k : ℕ) (s : ℝ)
    (hint : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z) μ)
    (u : Fin k → Euclidean n) :
    gaussianMomentForm μ k s u = gaussianMoment μ k s u := by
  rw [gaussianMomentForm, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.integral_apply hint]
  simp only [ContinuousMultilinearMap.smul_apply, momentKernel_apply, smul_eq_mul]
  unfold gaussianMoment gaussianMass
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => mul_comm _ _
theorem gaussianMomentForm_permute (μ : Measure (Euclidean n)) (k : ℕ) (s : ℝ)
    (σ : Equiv.Perm (Fin k)) (u : Fin k → Euclidean n) :
    gaussianMomentForm μ k s (u ∘ σ) = gaussianMomentForm μ k s u := by
  by_cases hint : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z) μ
  · rw [gaussianMomentForm_apply μ k s hint, gaussianMomentForm_apply μ k s hint]
    unfold gaussianMoment
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [Function.comp_apply]
    rw [Equiv.prod_comp σ (fun i => inner ℝ z (u i))]
  · simp only [gaussianMomentForm, integral_undef hint, smul_zero,
      ContinuousMultilinearMap.zero_apply]
noncomputable abbrev SymmetricMomentForm (n k : ℕ) :=
  symmetricContinuousMultilinearSubmodule (ι := Fin k) (E := Euclidean n) (F := ℝ)
noncomputable def symmetricGaussianMomentForm (μ : Measure (Euclidean n)) (k : ℕ)
    (s : ℝ) : SymmetricMomentForm n k :=
  ⟨gaussianMomentForm μ k s,gaussianMomentForm_permute μ k s⟩
end Preiss
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Preiss
abbrev MomentCoefficientFamily (n : ℕ) := (k j : ℕ) → MomentForm n k
noncomputable def momentTaylorPolynomial {n : ℕ} (B : MomentCoefficientFamily n)
    (k q : ℕ) (s : ℝ) : MomentForm n k :=
  ∑ j ∈ Finset.range q, (s ^ (j + 1) / ((j + 1).factorial : ℝ)) • B k (j + 1)
def IsMomentExpansion {n : ℕ} (μ : Measure (Euclidean n))
    (B : MomentCoefficientFamily n) : Prop :=
  (∀ k j : ℕ, ∀ σ : Equiv.Perm (Fin k), ∀ u : Fin k → Euclidean n,
    B k j (u ∘ σ) = B k j u) ∧
  ∀ k : ℕ, 0 < k → ∀ q : ℕ, 0 < q →
    Asymptotics.IsLittleO (nhdsWithin 0 (Ioi 0))
      (fun s : ℝ => gaussianMomentForm μ k s - momentTaylorPolynomial B k q s)
      (fun s : ℝ => s ^ q)
end Preiss
end
section
open Filter Set Asymptotics
open scoped Topology
namespace Preiss
theorem tendsto_scaled_of_isLittleO_sub
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (a : F) (k : ℕ)
    (h : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => f s - s ^ k • a) (fun s : ℝ => s ^ k)) :
    Tendsto (fun s => (s ^ k)⁻¹ • f s) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have ht := h.tendsto_inv_smul_nhds_zero.add_const a
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero k (ne_of_gt hs)), one_smul,
    sub_add_cancel]
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem gaussianMoment_first_scaled_limit
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n)
    (hB : IsMomentExpansion μ B) (k : ℕ) (hk : 0 < k) (u : Fin k → Euclidean n) :
    Tendsto (fun s => gaussianMomentForm μ k s u / s) (𝓝[>] (0 : ℝ))
      (𝓝 (B k 1 u)) := by
  have h : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => gaussianMomentForm μ k s - s ^ 1 • B k 1) (fun s : ℝ => s ^ 1) := by
    simpa [momentTaylorPolynomial, Finset.sum_range_succ] using hB.2 k hk 1 (by decide)
  have ht := tendsto_scaled_of_isLittleO_sub _ _ 1 h
  have he := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euclidean n) ℝ u).continuous.tendsto
    (B k 1)).comp ht
  simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul, pow_one, div_eq_mul_inv, mul_comm] using he
theorem gaussianMoment_second_scaled_limit
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n)
    (hB : IsMomentExpansion μ B) (k : ℕ) (hk : 0 < k) (hzero : B k 1 = 0)
    (u : Fin k → Euclidean n) :
    Tendsto (fun s => gaussianMomentForm μ k s u / s ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (B k 2 u / 2)) := by
  have h : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => gaussianMomentForm μ k s - s ^ 2 • ((1 / 2 : ℝ) • B k 2))
      (fun s : ℝ => s ^ 2) := by
    simpa [momentTaylorPolynomial, Finset.sum_range_succ, hzero, smul_smul, div_eq_mul_inv]
      using hB.2 k hk 2 (by decide)
  have ht := tendsto_scaled_of_isLittleO_sub _ _ 2 h
  have he := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euclidean n) ℝ u).continuous.tendsto
    ((1 / 2 : ℝ) • B k 2)).comp ht
  simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply,
    smul_eq_mul, one_mul, one_div, div_eq_mul_inv, mul_comm] using he
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
theorem integrable_of_summable_annulus_bounds {E F : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (μ : Measure E)
    (hfinite : ∀ R > 0, μ (closedBall 0 R) < ∞)
    (f : E → F) (hf : Continuous f)
    (M : ℕ → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hbound : ∀ (j : ℕ) (x : E), (j : ℝ) ≤ ‖x‖ →
      ‖x‖ ≤ (j : ℝ) + 1 → ‖f x‖ ≤ M j)
    (hsum : Summable (fun j : ℕ => M j * μ.real (closedBall 0 ((j : ℝ) + 1)))) :
    Integrable f μ := by
  let S : ℕ → Set (E) := fun j => {x | (j : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ (j : ℝ) + 1}
  have hsub (j : ℕ) : S j ⊆ closedBall 0 ((j : ℝ) + 1) := by
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using hx.2
  have hclosed (j : ℕ) : IsClosed (S j) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hcompact (j : ℕ) : IsCompact (S j) :=
    (isCompact_closedBall (0 : E) ((j : ℝ) + 1)).of_isClosed_subset
      (hclosed j) (hsub j)
  have hfiniteS (j : ℕ) : μ (S j) < ∞ :=
    (measure_mono (hsub j)).trans_lt (hfinite _ (by positivity))
  have hi (j : ℕ) : IntegrableOn f (S j) μ :=
    hf.continuousOn.integrableOn_of_subset_isCompact (hcompact j)
      (hclosed j).measurableSet Subset.rfl (hfiniteS j).ne
  have hcover : (⋃ j : ℕ, S j) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg x), (Nat.lt_floor_add_one ‖x‖).le⟩
  have hb (j : ℕ) : (∫ x in S j, ‖f x‖ ∂μ) ≤
      M j * μ.real (closedBall 0 ((j : ℝ) + 1)) := by
    have hlocal : (∫ x in S j, ‖f x‖ ∂μ) ≤ M j * μ.real (S j) := by
      have := norm_setIntegral_le_of_norm_le_const (hfiniteS j)
        (fun x hx => (norm_norm (f x)).symm ▸ hbound j x hx.1 hx.2)
      simpa only [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (f x))]
        using this
    exact hlocal.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hfinite _ (by positivity)).ne (measure_mono (hsub j))) (hM j))
  have hint := integrableOn_iUnion_of_summable_integral_norm hi
    (hsum.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg (f x)) hb)
  simpa only [hcover, integrableOn_univ] using hint
theorem integral_iUnion_le_tsum_bounds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ) (hpos : ∀ x, 0 ≤ f x)
    (S : ℕ → Set X) (hS : ∀ j, MeasurableSet (S j))
    (B : ℕ → ℝ) (hB : Summable B) (hb : ∀ j, (∫ x in S j, f x ∂μ) ≤ B j) :
    (∫ x in ⋃ j, S j, f x ∂μ) ≤ ∑' j, B j := by
  have hdisjbound (j : ℕ) : (∫ x in disjointed S j, f x ∂μ) ≤ B j := by
    apply le_trans _ (hb j)
    exact setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hpos)
      (Filter.Eventually.of_forall (disjointed_subset S j))
  have hsum : Summable (fun j => ∫ x in disjointed S j, f x ∂μ) :=
    hB.of_nonneg_of_le (fun j => integral_nonneg hpos) hdisjbound
  rw [← iUnion_disjointed (f := S),
    integral_iUnion (fun j => MeasurableSet.disjointed hS j) (disjoint_disjointed S) hf.integrableOn]
  exact hsum.tsum_le_tsum hdisjbound hB
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
def HasPolynomialGrowthBound (μ : Measure (Euclidean n)) (C p : ℝ) : Prop :=
  0 ≤ C ∧ 0 ≤ p ∧ ∀ R > 0,
    μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p)
theorem summable_gaussian_annulus_majorant (C p : ℝ) (hC : 0 ≤ C)
    (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Summable (fun j : ℕ =>
      (((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2)) *
        (C * ((j : ℝ) + 2) ^ p)) := by
  let r := Real.exp (-s)
  let K := d + ⌈p⌉₊
  have hrpos : 0 < r := Real.exp_pos _
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hrpos.le]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ K * r ^ j) := by
    have hbase : Summable (fun j : ℕ => (j : ℝ) ^ K * r ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) K (r := r) hr
    have hshift : Summable (fun j : ℕ => ((j + 2 : ℕ) : ℝ) ^ K * r ^ (j + 2)) :=
      (summable_nat_add_iff 2).mpr hbase
    have hscaled := hshift.mul_right ((r ^ 2)⁻¹)
    simpa [Nat.cast_add, Nat.cast_ofNat, pow_add, mul_assoc, ne_of_gt hrpos] using hscaled
  apply (hsum.mul_left C).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    have hpow : ((j : ℝ) + 1) ^ d * ((j : ℝ) + 2) ^ p ≤ ((j : ℝ) + 2) ^ K := by
      dsimp [K]
      rw [pow_add]
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by linarith) d
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (Nat.le_ceil p)
      · positivity
      · positivity
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      exact_mod_cast (show j ≤ j ^ 2 by simpa only [pow_two] using Nat.le_mul_self j)
    have hexp : Real.exp (-s * (j : ℝ) ^ 2) ≤ r ^ j := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      _ = C * (((j : ℝ) + 1) ^ d * ((j : ℝ) + 2) ^ p) *
          Real.exp (-s * (j : ℝ) ^ 2) := by ring
      _ ≤ C * ((j : ℝ) + 2) ^ K * r ^ j :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
theorem integrable_norm_pow_mul_gaussian_of_ball_bound {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2)) μ := by
  have hfinite : ∀ R > 0, μ (closedBall 0 R) < ∞ :=
    fun R hR => (hgrowth R hR).trans_lt ENNReal.ofReal_lt_top
  have hbound (j : ℕ) (z : Euclidean n) (hj : (j : ℝ) ≤ ‖z‖)
      (hj' : ‖z‖ ≤ (j : ℝ) + 1) :
      ‖‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2)‖ ≤
        ((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2) := by
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (norm_nonneg z) hj' d
    · apply Real.exp_le_exp.mpr
      have hsq : (j : ℝ) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
      nlinarith
    · positivity
    · positivity
  have hmass (j : ℕ) : μ.real (closedBall 0 ((j : ℝ) + 1)) ≤
      C * ((j : ℝ) + 2) ^ p := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgrowth ((j : ℝ) + 1) (by positivity))
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    convert h using 1 <;> congr 2 <;> ring
  apply integrable_of_summable_annulus_bounds μ hfinite _ (by fun_prop)
    (fun j => ((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2)) (by intro j; positivity) hbound
  apply (summable_gaussian_annulus_majorant C p hC d s hs).of_nonneg_of_le
  · intro j
    positivity
  · intro j
    exact mul_le_mul_of_nonneg_left (hmass j) (by positivity)
theorem gaussian_annulus_integral_bound {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (d : ℕ) (s : ℝ) (hs : 0 < s) (j : ℕ) :
    (∫ z in {z : Euclidean n | (j : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (j : ℝ) + 1},
      ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
      (((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2)) *
        (C * ((j : ℝ) + 2) ^ p) := by
  let S := {z : Euclidean n | (j : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ (j : ℝ) + 1}
  have hsub : S ⊆ closedBall 0 ((j : ℝ) + 1) := by
    intro z hz
    simpa only [mem_closedBall, dist_zero_right] using hz.2
  have hmass := hgrowth ((j : ℝ) + 1) (by positivity)
  have hfinite : μ (closedBall 0 ((j : ℝ) + 1)) < ∞ :=
    hmass.trans_lt ENNReal.ofReal_lt_top
  have hfiniteS : μ S < ∞ := (measure_mono hsub).trans_lt hfinite
  have hb : ∀ z ∈ S, ‖‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2)‖ ≤
      ((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2) := by
    intro z hz
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul
    · exact pow_le_pow_left₀ (norm_nonneg z) hz.2 d
    · apply Real.exp_le_exp.mpr
      have hsq := pow_le_pow_left₀ (show 0 ≤ (j : ℝ) by positivity) hz.1 2
      nlinarith
    · positivity
    · positivity
  have hlocal := norm_setIntegral_le_of_norm_le_const hfiniteS hb
  rw [Real.norm_of_nonneg (integral_nonneg (fun z => by positivity))] at hlocal
  apply hlocal.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hmass)
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  convert h using 1 <;> congr 2 <;> ring
theorem gaussian_tail_le_annulus_sum {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (d : ℕ) (s : ℝ) (hs : 0 < s) (N : ℕ) (R : ℝ) (hR : (N : ℝ) ≤ R) :
    (∫ z in (closedBall 0 R)ᶜ, ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
      ∑' j : ℕ, ((((j + N : ℕ) : ℝ) + 1) ^ d *
        Real.exp (-s * ((j + N : ℕ) : ℝ) ^ 2)) *
          (C * (((j + N : ℕ) : ℝ) + 2) ^ p) := by
  let f : Euclidean n → ℝ := fun z => ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2)
  let S : ℕ → Set (Euclidean n) := fun j =>
    {z | ((j + N : ℕ) : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ ((j + N : ℕ) : ℝ) + 1}
  have hf : Integrable f μ :=
    integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hC hgrowth d s hs
  have hpos : ∀ z, 0 ≤ f z := by intro z; dsimp [f]; positivity
  have hcover : (closedBall (0 : Euclidean n) R)ᶜ ⊆ ⋃ j, S j := by
    intro z hz
    have hzR : R < ‖z‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz
    have hfloor : N ≤ ⌊‖z‖⌋₊ := (Nat.le_floor_iff (norm_nonneg z)).mpr (hR.trans hzR.le)
    refine mem_iUnion.mpr ⟨⌊‖z‖⌋₊ - N, ?_⟩
    dsimp [S]
    rw [Nat.sub_add_cancel hfloor]
    exact ⟨Nat.floor_le (norm_nonneg z), (Nat.lt_floor_add_one ‖z‖).le⟩
  apply (setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hpos)
    (Filter.Eventually.of_forall hcover)).trans
  apply integral_iUnion_le_tsum_bounds μ f hf hpos S
  · intro j
    exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet
  · exact (summable_nat_add_iff N).mpr (summable_gaussian_annulus_majorant C p hC d s hs)
  · intro j
    exact gaussian_annulus_integral_bound μ C p hC hgrowth d s hs (j + N)
theorem exists_uniform_gaussian_tail_radius {n : ℕ}
    (C p : ℝ) (hC : 0 ≤ C) (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ (μ : Measure (Euclidean n)),
      (∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p)) →
      ∀ R ≥ R₀,
      (∫ z in (closedBall 0 R)ᶜ, ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2) ∂μ) < ε := by
  let B : ℕ → ℝ := fun j =>
    (((j : ℝ) + 1) ^ d * Real.exp (-s * (j : ℝ) ^ 2)) *
      (C * ((j : ℝ) + 2) ^ p)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_sum_nat_add B).eventually (gt_mem_nhds hε))
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  intro μ hμ R hR
  have hNR : (N : ℝ) ≤ R := by linarith
  exact (gaussian_tail_le_annulus_sum μ C p hC hμ d s hs N R hNR).trans_lt (hN N le_rfl)
theorem integrable_norm_pow_mul_gaussian_of_polynomial_growth
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) (C p : ℝ)
    (hgrowth : HasPolynomialGrowthBound μ C p) (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2)) μ := by
  exact integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2 d s hs
theorem gaussian_polynomial_uniform_tail (C p : ℝ) (d : ℕ) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ (μ : Measure (Euclidean n)), μ.Regular →
      HasPolynomialGrowthBound μ C p → ∀ R ≥ R₀,
      (∫ z in (closedBall 0 R)ᶜ, ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2) ∂μ) < ε := by
  by_cases hC : 0 ≤ C
  · obtain ⟨R₀, hR₀, htail⟩ := exists_uniform_gaussian_tail_radius (n := n) C p hC d s hs ε hε
    exact ⟨R₀, hR₀, fun μ _ hgrowth R hR => htail μ hgrowth.2.2 R hR⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro μ hμ hgrowth
    exact (hC hgrowth.1).elim
theorem integrable_norm_pow_mul_polynomial_mul_gaussian {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (P : MvPolynomial (Fin n) ℝ) (d : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => ‖z‖ ^ d * MvPolynomial.eval (fun j => z j) P *
      Real.exp (-s * ‖z‖ ^ 2)) μ := by
  revert d
  induction P using MvPolynomial.induction_on with
  | C a =>
      intro d
      convert (integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hC hgrowth d s hs).mul_const a using 1
      ext z
      simp only [MvPolynomial.eval_C]
      ring
  | add P Q hP hQ =>
      intro d
      convert! (hP d).add (hQ d) using 1
      ext z
      simp only [MvPolynomial.eval_add, Pi.add_apply]
      ring
  | mul_X P i hP =>
      intro d
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      apply (hP (d + 1)).norm.mono'
      · have hcont : Continuous (fun z : Euclidean n => MvPolynomial.eval (fun j => z j) P) :=
          P.continuous_eval.comp (by fun_prop)
        have hfull : Continuous (fun z : Euclidean n =>
            ‖z‖ ^ d * (MvPolynomial.eval (fun j => z j) P * z i) *
              Real.exp (-s * ‖z‖ ^ 2)) := by fun_prop
        exact hfull.aestronglyMeasurable
      · filter_upwards [] with z
        simp only [norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          _ = (‖z‖ ^ d * ‖MvPolynomial.eval (fun j => z j) P‖ *
              Real.exp (-s * ‖z‖ ^ 2)) * ‖z i‖ := by ring
          _ ≤ (‖z‖ ^ d * ‖MvPolynomial.eval (fun j => z j) P‖ *
              Real.exp (-s * ‖z‖ ^ 2)) * ‖z‖ :=
            mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (by positivity)
          _ = _ := by rw [pow_succ]; ring
theorem hasDerivAt_integral_polynomial_gaussian_of_ball_bound {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (P : MvPolynomial (Fin n) ℝ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => ∫ z, MvPolynomial.eval (fun j => z j) P *
      Real.exp (-t * ‖z‖ ^ 2) ∂μ)
      (-(∫ z, ‖z‖ ^ 2 * MvPolynomial.eval (fun j => z j) P *
        Real.exp (-s * ‖z‖ ^ 2) ∂μ)) s := by
  let F : ℝ → Euclidean n → ℝ := fun t z =>
    MvPolynomial.eval (fun j => z j) P * Real.exp (-t * ‖z‖ ^ 2)
  let F' : ℝ → Euclidean n → ℝ := fun t z =>
    -(‖z‖ ^ 2 * MvPolynomial.eval (fun j => z j) P * Real.exp (-t * ‖z‖ ^ 2))
  have hPeval : Continuous (fun z : Euclidean n => MvPolynomial.eval (fun j => z j) P) :=
    P.continuous_eval.comp (by fun_prop)
  have hcont (t : ℝ) : Continuous (F t) := by dsimp [F]; fun_prop
  have hcont' (t : ℝ) : Continuous (F' t) := by dsimp [F']; fun_prop
  have hint : Integrable (F s) μ := by
    simpa only [pow_zero, one_mul, F] using
      integrable_norm_pow_mul_polynomial_mul_gaussian μ C p hC hgrowth P 0 s hs
  have hboundint : Integrable (fun z : Euclidean n =>
      ‖‖z‖ ^ 2 * MvPolynomial.eval (fun j => z j) P * Real.exp (-(s / 2) * ‖z‖ ^ 2)‖) μ :=
    (integrable_norm_pow_mul_polynomial_mul_gaussian μ C p hC hgrowth P 2 (s / 2)
      (half_pos hs)).norm
  have hbound : ∀ᵐ z ∂μ, ∀ t ∈ Ioi (s / 2), ‖F' t z‖ ≤
      ‖‖z‖ ^ 2 * MvPolynomial.eval (fun j => z j) P * Real.exp (-(s / 2) * ‖z‖ ^ 2)‖ := by
    filter_upwards [] with z
    intro t ht
    simp only [F', norm_neg, norm_mul, norm_pow, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq := sq_nonneg ‖z‖
    change s / 2 < t at ht
    nlinarith
  have hdiff : ∀ᵐ z ∂μ, ∀ t ∈ Ioi (s / 2), HasDerivAt (F · z) (F' t z) t := by
    filter_upwards [] with z
    intro t ht
    dsimp [F, F']
    have hExp := (((hasDerivAt_id t).neg.mul_const (‖z‖ ^ 2)).exp).const_mul
      (MvPolynomial.eval (fun j => z j) P)
    simp only [Pi.neg_apply, id_eq] at hExp
    convert! hExp using 1 <;> ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Ioi (s / 2)) (x₀ := s)
    (isOpen_Ioi.mem_nhds (by change s / 2 < s; linarith))
    (Filter.Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
    hint (hcont' s).aestronglyMeasurable hbound hboundint hdiff
  simpa only [F, F', integral_neg] using H.2
theorem integral_gaussian_pos_of_ball_bound {n : ℕ}
    (μ : Measure (Euclidean n)) (hμne : μ ≠ 0) (C p : ℝ) (hC : 0 ≤ C)
    (hgrowth : ∀ R > 0, μ (closedBall 0 R) ≤ ENNReal.ofReal (C * (1 + R) ^ p))
    (s : ℝ) (hs : 0 < s) :
    0 < ∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ := by
  letI : NeZero μ := ⟨hμne⟩
  apply integral_exp_pos
  simpa only [pow_zero, one_mul] using
    integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hC hgrowth 0 s hs
end Preiss
end
section
open MeasureTheory Filter Set
open scoped ENNReal BigOperators
namespace Preiss
theorem isFiniteMeasure_withDensity_gaussian {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p) :
    IsFiniteMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))) := by
  have hint : Integrable (fun z : Euclidean n => Real.exp (-‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul, neg_one_mul] using
      integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2 0 1 zero_lt_one
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (Real.exp_pos (-‖z‖ ^ 2)).le)]
  exact ENNReal.ofReal_ne_top
theorem integrable_exp_inner_mul_gaussian {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (w : Euclidean n) (t : ℝ) :
    Integrable (fun z => Real.exp (-‖z‖ ^ 2) * Real.exp (t * inner ℝ z w)) μ := by
  have hint : Integrable (fun z : Euclidean n => Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul] using
      integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2
        0 (1 / 2) (by norm_num)
  apply (hint.const_mul (Real.exp ((|t| * ‖w‖) ^ 2 / 2))).mono'
  · exact (show Continuous (fun z : Euclidean n =>
        Real.exp (-‖z‖ ^ 2) * Real.exp (t * inner ℝ z w)) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hinner : t * inner ℝ z w ≤ |t| * ‖z‖ * ‖w‖ := by
      calc
        _ ≤ |t * inner ℝ z w| := le_abs_self _
        _ = |t| * |inner ℝ z w| := abs_mul _ _
        _ ≤ |t| * (‖z‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z w) (abs_nonneg t)
        _ = _ := by ring
    nlinarith [sq_nonneg (|t| * ‖w‖ - ‖z‖)]
theorem integrable_exp_inner_withDensity_gaussian {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (w : Euclidean n) (t : ℝ) :
    Integrable (fun z => Real.exp (t * inner ℝ z w))
      (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)))) := by
  rw [integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun z : Euclidean n => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))) by fun_prop)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] using
    integrable_exp_inner_mul_gaussian μ C p hgrowth w t
theorem integrable_exp_inner_mul_gaussian_parameter {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (w : Euclidean n) (t s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) * Real.exp (t * inner ℝ z w)) μ := by
  have hint : Integrable (fun z : Euclidean n => Real.exp (-(s / 2) * ‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul] using
      integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2
        0 (s / 2) (half_pos hs)
  apply (hint.const_mul (Real.exp ((|t| * ‖w‖) ^ 2 / (2*s)))).mono'
  · exact (show Continuous (fun z : Euclidean n =>
        Real.exp (-s * ‖z‖ ^ 2) * Real.exp (t * inner ℝ z w)) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hinner : t * inner ℝ z w ≤ |t| * ‖z‖ * ‖w‖ := by
      calc
        _ ≤ |t * inner ℝ z w| := le_abs_self _
        _ = |t| * |inner ℝ z w| := abs_mul _ _
        _ ≤ |t| * (‖z‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z w) (abs_nonneg t)
        _ = _ := by ring
    have hden : (|t| * ‖w‖)^2 / (2*s) * (2*s) = (|t| * ‖w‖)^2 :=
      div_mul_cancel₀ _ (ne_of_gt (mul_pos two_pos hs))
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs.le)
    nlinarith [sq_nonneg (|t| * ‖w‖ - s*‖z‖)]
theorem integrable_exp_abs_inner_mul_gaussian_parameter {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (w : Euclidean n) (t s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) * Real.exp |t * inner ℝ z w|) μ := by
  have hp := integrable_exp_inner_mul_gaussian_parameter μ C p hgrowth w t s hs
  have hn := integrable_exp_inner_mul_gaussian_parameter μ C p hgrowth w (-t) s hs
  apply (hp.fun_add hn).mono'
  · exact (show Continuous (fun z : Euclidean n =>
      Real.exp (-s * ‖z‖ ^ 2) * Real.exp |t * inner ℝ z w|) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with z
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h : 0 ≤ t * inner ℝ z w
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_neg (lt_of_not_ge h), ← neg_mul]
      exact le_add_of_nonneg_left (by positivity)
theorem hasSum_integral_gaussian_exp_inner {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (w : Euclidean n) (t s : ℝ) (hs : 0 < s) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) *
      ∫ z, (inner ℝ z w)^k * Real.exp (-s*‖z‖^2) ∂μ)
      (∫ z, Real.exp (-s*‖z‖^2) * Real.exp (t * inner ℝ z w) ∂μ) ∧
    Summable (fun k : ℕ => |t ^ k / (k.factorial : ℝ) *
      ∫ z, (inner ℝ z w)^k * Real.exp (-s*‖z‖^2) ∂μ|) := by
  let F (k : ℕ) (z : Euclidean n) :=
    (t*inner ℝ z w)^k / (k.factorial : ℝ) * Real.exp (-s*‖z‖^2)
  let B (k : ℕ) (z : Euclidean n) :=
    |t*inner ℝ z w|^k / (k.factorial : ℝ) * Real.exp (-s*‖z‖^2)
  have hseries (u : ℝ) : HasSum (fun k : ℕ => u^k/(k.factorial : ℝ)) (Real.exp u) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
  have hF (k : ℕ) : Continuous (F k) := by dsimp [F]; fun_prop
  have hB (k : ℕ) : Continuous (B k) := by dsimp [B]; fun_prop
  have hBn (k : ℕ) (z : Euclidean n) : 0 ≤ B k z := by dsimp [B]; positivity
  have hnorm (k : ℕ) (z : Euclidean n) : ‖F k z‖ = B k z := by
    simp only [F,B,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (k.factorial : ℝ) from Nat.cast_nonneg _),abs_of_pos (Real.exp_pos _)]
  have hBs (z : Euclidean n) : HasSum (fun k => B k z)
      (Real.exp |t*inner ℝ z w| * Real.exp (-s*‖z‖^2)) :=
    (hseries |t*inner ℝ z w|).mul_right _
  have hBi : Integrable (fun z => ∑' k, B k z) μ := by
    simp_rw [(hBs _).tsum_eq]
    simpa only [mul_comm] using
      integrable_exp_abs_inner_mul_gaussian_parameter μ C p hgrowth w t s hs
  have hFs (z : Euclidean n) : HasSum (fun k => F k z)
      (Real.exp (-s*‖z‖^2) * Real.exp (t*inner ℝ z w)) := by
    simpa only [mul_comm] using (hseries (t*inner ℝ z w)).mul_right (Real.exp (-s*‖z‖^2))
  have hFI := hasSum_integral_of_dominated_convergence B
    (fun k => (hF k).aestronglyMeasurable)
    (fun k => ae_of_all μ (fun z => (hnorm k z).le))
    (ae_of_all μ (fun z => (hBs z).summable)) hBi (ae_of_all μ hFs)
  have hBI := hasSum_integral_of_dominated_convergence B
    (fun k => (hB k).aestronglyMeasurable)
    (fun k => ae_of_all μ (fun z => (Real.norm_of_nonneg (hBn k z)).le))
    (ae_of_all μ (fun z => (hBs z).summable)) hBi (ae_of_all μ hBs)
  have habs : Summable (fun k => |∫ z, F k z ∂μ|) :=
    hBI.summable.of_norm_bounded (fun k => by
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |∫ z, F k z ∂μ| = ‖∫ z, F k z ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z, ‖F k z‖ ∂μ := norm_integral_le_integral_norm _
        _ = _ := integral_congr_ae (ae_of_all μ (hnorm k)))
  have heq (k : ℕ) : (∫ z, F k z ∂μ) = t^k/(k.factorial : ℝ) *
      ∫ z, (inner ℝ z w)^k * Real.exp (-s*‖z‖^2) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [F]
    rw [mul_pow]
    ring
  simp_rw [heq] at hFI habs
  exact ⟨hFI,habs⟩
end Preiss
end
section
open Filter Finset
open scoped BigOperators Topology
namespace Preiss
theorem summable_pow_mul_halfPower_div_factorial (a : ℝ) (ha : 0 ≤ a) :
    Summable (fun k : ℕ => a^k * (k : ℝ)^((k : ℝ)/2) / (k.factorial : ℝ)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((2*a*Real.exp 1)^2 + 1)
  apply (summable_geometric_of_norm_lt_one (x := (1/2 : ℝ)) (by norm_num)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with k hk
  have hkR : (2*a*Real.exp 1)^2 + 1 ≤ (k : ℝ) := hN.trans (by exact_mod_cast hk)
  have hkpos : 0 < (k : ℝ) := by nlinarith [sq_nonneg (2*a*Real.exp 1)]
  have hsqrt : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hlarge : 2*a*Real.exp 1 ≤ Real.sqrt (k : ℝ) := by
    apply (Real.le_sqrt (by positivity) hkpos.le).mpr
    linarith
  have hratio : a*Real.exp 1 / Real.sqrt (k : ℝ) ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ hsqrt).mpr
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_div_two_eq_sqrt _ hkpos.le,
    Real.rpow_natCast]
  have heq : a^k * Real.sqrt (k : ℝ)^k / (k.factorial : ℝ) =
      (a / Real.sqrt (k : ℝ))^k * ((k : ℝ)^k / (k.factorial : ℝ)) := by
    have hkpow : (k : ℝ)^k = Real.sqrt (k : ℝ)^k * Real.sqrt (k : ℝ)^k := by
      rw [← mul_pow, Real.mul_self_sqrt hkpos.le]
    rw [hkpow, div_pow]
    field_simp [hsqrt.ne']
  rw [heq]
  calc
    _ ≤ (a / Real.sqrt (k : ℝ))^k * Real.exp (k : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k) (by positivity)
    _ = (a*Real.exp 1 / Real.sqrt (k : ℝ))^k := by
      rw [show Real.exp (k : ℝ) = (Real.exp 1)^k by simpa using Real.exp_nat_mul 1 k,
        ← mul_pow]
      congr 1
      ring
    _ ≤ (1/2 : ℝ)^k := pow_le_pow_left₀ (by positivity) hratio k
theorem abs_power_series_tail_le {f c : ℕ → ℝ} {r A : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hc : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hf : HasSum f A) (hb : ∀ k, |f k| ≤ c k * r^k) (N : ℕ) :
    |A - ∑ k ∈ range N, f k| ≤ (∑' k, c k) * r^N := by
  have ht : HasSum (fun k => f (k+N)) (A - ∑ k ∈ range N, f k) :=
    (hasSum_nat_add_iff' N).mpr hf
  have hct : Summable (fun k => c (k+N)) := (summable_nat_add_iff N).mpr hcs
  have htail : |∑' k, f (k+N)| ≤ (∑' k, c (k+N)) * r^N := by
    rw [← Real.norm_eq_abs]
    apply tsum_of_norm_bounded (hct.hasSum.mul_right (r^N))
    intro k
    rw [Real.norm_eq_abs]
    exact (hb (k+N)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr hr1 (Nat.le_add_left N k)) (hc _))
  have htotal : (∑' k, c (k+N)) ≤ ∑' k, c k := by
    have heq := hcs.sum_add_tsum_nat_add N
    have hn : 0 ≤ ∑ k ∈ range N, c k := sum_nonneg (fun k _ => hc k)
    linarith
  rw [← ht.tsum_eq]
  exact htail.trans (mul_le_mul_of_nonneg_right htotal (pow_nonneg hr _))
theorem abs_sum_positive_powers_le {f c : ℕ → ℝ} {e : ℕ → ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hc : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hb : ∀ k, 0 < k → |f k| ≤ c k * r^(e k)) (q N : ℕ)
    (he : ∀ k ∈ range q, e (k+1) ≤ N) :
    |∑ k ∈ range q, f (k+1)| ≤ (∑' k, c k) * r^N := by
  have hcoeff : (∑ k ∈ range q, c (k+1)) ≤ ∑' k, c k := by
    have h := hcs.sum_le_tsum (range (q+1)) (fun k _ => hc k)
    rw [sum_range_succ'] at h
    linarith [hc 0]
  calc
    _ ≤ ∑ k ∈ range q, |f (k+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range q, c (k+1) * r^N := by
      apply sum_le_sum
      intro k hk
      exact (hb (k+1) (Nat.succ_pos k)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (he k hk)) (hc _))
    _ = (∑ k ∈ range q, c (k+1)) * r^N := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (zero_le_one.trans hr) _)
theorem power_series_gaussian_taylor_remainder {f c : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hc : ∀ k, 0 ≤ c k) (hcs : Summable c)
    (hf : HasSum f (Real.exp (r^2))) (hf0 : f 0 = 1)
    (hb : ∀ k, |f k| ≤ c k * r^k) (q : ℕ) :
    |(∑ k ∈ range (2*q), f (k+1)) -
      ∑ j ∈ range q, r^(2*(j+1)) / ((j+1).factorial : ℝ)| ≤
      ((∑' k, c k) + Real.exp 1) * r^(2*q+1) := by
  let d (j : ℕ) : ℝ := 1 / (j.factorial : ℝ)
  have hd (j : ℕ) : 0 ≤ d j := by dsimp [d]; positivity
  have hds : HasSum d (Real.exp 1) := by
    simpa only [d,one_pow,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have hg : HasSum (fun j : ℕ => (r^2)^j / (j.factorial : ℝ)) (Real.exp (r^2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (r^2)
  have hgBound (j : ℕ) : |(r^2)^j / (j.factorial : ℝ)| ≤ d j * (r^2)^j := by
    rw [abs_of_nonneg (by positivity)]
    dsimp [d]
    exact le_of_eq (by ring)
  by_cases hr1 : r ≤ 1
  · have hfTail := abs_power_series_tail_le hr hr1 hc hcs hf hb (2*q+1)
    have hgTail := abs_power_series_tail_le (sq_nonneg r)
      (by nlinarith : r^2 ≤ 1) hd hds.summable hg hgBound (q+1)
    rw [hds.tsum_eq] at hgTail
    rw [sum_range_succ',hf0] at hfTail
    rw [sum_range_succ'] at hgTail
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at hgTail
    have hp : (r^2)^(q+1) ≤ r^(2*q+1) := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hr hr1 (by omega)
    calc
      _ = |((∑ k ∈ range (2*q),f (k+1)) + 1 - Real.exp (r^2)) +
          (Real.exp (r^2) - (1 + ∑ j ∈ range q,(r^2)^(j+1)/((j+1).factorial : ℝ)))| := by
        simp only [pow_mul]
        congr 1
        ring
      _ ≤ |(∑ k ∈ range (2*q),f (k+1)) + 1 - Real.exp (r^2)| +
          |Real.exp (r^2) - (1 + ∑ j ∈ range q,(r^2)^(j+1)/((j+1).factorial : ℝ))| := abs_add_le _ _
      _ ≤ (∑' k,c k)*r^(2*q+1) + Real.exp 1*(r^2)^(q+1) := by
        apply add_le_add
        · simpa only [abs_sub_comm, add_comm] using hfTail
        · simpa only [add_comm] using hgTail
      _ ≤ (∑' k,c k)*r^(2*q+1) + Real.exp 1*r^(2*q+1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (Real.exp_pos 1).le)
      _ = _ := by ring
  · have hrlarge : 1 ≤ r := (lt_of_not_ge hr1).le
    have hF := abs_sum_positive_powers_le (e := id) hrlarge hc hcs
      (fun k _ => hb k) (2*q) (2*q+1) (fun k hk => by simp only [id_eq]; have := mem_range.mp hk; omega)
    have hG := abs_sum_positive_powers_le (f := fun j => r^(2*j)/(j.factorial : ℝ))
      (e := fun j => 2*j) hrlarge hd hds.summable
      (fun j _ => by rw [abs_of_nonneg (by positivity)]; dsimp [d]; exact le_of_eq (by ring))
      q (2*q+1) (fun j hj => by have := mem_range.mp hj; omega)
    rw [hds.tsum_eq] at hG
    exact (abs_sub _ _).trans ((add_le_add hF hG).trans_eq (by ring))
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
theorem lintegral_exp_neg_Ici (a : ℝ) :
    (∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-t))) = ENNReal.ofReal (Real.exp (-a)) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi a) := by
    simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi a (b := 1) zero_lt_one
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-t)) t := by
    convert! (hasDerivAt_id t).neg.exp.neg using 1 <;> simp
  have ht : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hval : (∫ t in Ioi a, Real.exp (-t)) = Real.exp (-a) := by
    simpa only [zero_sub, neg_neg] using
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hint ht
  rw [← restrict_Ioi_eq_restrict_Ici,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun t => (Real.exp_pos _).le)), hval]
theorem lintegral_gaussian_of_closedBall_power
    (ρ : Measure (E)) [SFinite ρ] (C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (hball : ∀ r : ℝ, 0 < r → ρ (closedBall 0 r) = ENNReal.ofReal (C * r ^ d)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)) ∂ρ) =
      ENNReal.ofReal (Real.Gamma (d / 2 + 1) * C) := by
  classical
  let H (z : E) (t : ℝ) : ℝ≥0∞ :=
    if ‖z‖ ^ 2 ≤ t then ENNReal.ofReal (Real.exp (-t)) else 0
  have hH : Measurable (Function.uncurry H) := by
    apply Measurable.ite
    · exact measurableSet_le (measurable_fst.norm.pow_const 2) measurable_snd
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_snd.neg)
    · exact measurable_const
  have htail (z : E) :
      (∫⁻ t in Ici (0 : ℝ), H z t) = ENNReal.ofReal (Real.exp (-‖z‖ ^ 2)) := by
    change (∫⁻ t in Ici (0 : ℝ),
      (Ici (‖z‖ ^ 2)).indicator (fun t => ENNReal.ofReal (Real.exp (-t))) t) = _
    rw [lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr (sq_nonneg ‖z‖)), lintegral_exp_neg_Ici]
  have hsection (t : ℝ) :
      (∫⁻ z, H z t ∂ρ) = ENNReal.ofReal (Real.exp (-t)) * ρ {z | ‖z‖ ^ 2 ≤ t} := by
    change (∫⁻ z, ({z : E | ‖z‖ ^ 2 ≤ t}).indicator
      (fun _ => ENNReal.ofReal (Real.exp (-t))) z ∂ρ) = _
    exact lintegral_indicator_const (measurableSet_le (measurable_norm.pow_const 2) measurable_const) _
  have hsection_pos (t : ℝ) (ht : 0 < t) :
      (∫⁻ z, H z t ∂ρ) = ENNReal.ofReal (C * (Real.exp (-t) * t ^ (d / 2))) := by
    have hset : {z : E | ‖z‖ ^ 2 ≤ t} = closedBall 0 (Real.sqrt t) := by
      ext z
      simp only [mem_setOf_eq, mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt (norm_nonneg z) ht.le).symm
    rw [hsection, hset, hball (Real.sqrt t) (Real.sqrt_pos.mpr ht),
      ← Real.rpow_div_two_eq_sqrt d ht.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← mul_assoc, mul_comm (Real.exp (-t)) C, mul_assoc]
  have hexponent : 0 < d / 2 + 1 :=
    add_pos (div_pos hd zero_lt_two) zero_lt_one
  have hGamma : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (d / 2)) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent hexponent
  have hGammaVal : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (d / 2)) =
      Real.Gamma (d / 2 + 1) := by
    simpa only [add_sub_cancel_right] using (Real.Gamma_eq_integral hexponent).symm
  calc
    _ = ∫⁻ z, (∫⁻ t in Ici (0 : ℝ), H z t) ∂ρ := lintegral_congr (fun z => (htail z).symm)
    _ = ∫⁻ t in Ici (0 : ℝ), ∫⁻ z, H z t ∂ρ := lintegral_lintegral_swap hH.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, H z t ∂ρ := by rw [restrict_Ioi_eq_restrict_Ici]
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * (Real.exp (-t) * t ^ (d / 2))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hsection_pos t ht
    _ = ENNReal.ofReal (C * ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (d / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hGamma.const_mul C), integral_const_mul]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
    _ = _ := by rw [hGammaVal, mul_comm C]
theorem integral_gaussian_of_closedBall_power
    (ρ : Measure (E)) [SFinite ρ] (C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (hball : ∀ r : ℝ, 0 < r → ρ (closedBall 0 r) = ENNReal.ofReal (C * r ^ d)) :
    Integrable (fun z => Real.exp (-‖z‖ ^ 2)) ρ ∧
      (∫ z, Real.exp (-‖z‖ ^ 2) ∂ρ) = Real.Gamma (d / 2 + 1) * C := by
  have hn : 0 ≤ᵐ[ρ] (fun z => Real.exp (-‖z‖ ^ 2)) :=
    ae_of_all _ (fun z => (Real.exp_pos _).le)
  have hval := lintegral_gaussian_of_closedBall_power ρ C d hC hd hball
  have hint : Integrable (fun z => Real.exp (-‖z‖ ^ 2)) ρ := by
    refine ⟨(Real.continuous_exp.comp (continuous_norm.pow 2).neg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
    rw [hval]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hnonneg : 0 ≤ Real.Gamma (d / 2 + 1) * C :=
    mul_nonneg (Real.Gamma_pos_of_pos (add_pos (div_pos hd zero_lt_two) zero_lt_one)).le hC
  have heq := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hint hn).trans hval)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun z => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal hnonneg] using heq
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace Preiss
theorem integral_gaussian_parameter_of_closedBall_power
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] (C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (hball : ∀ r : ℝ, 0 < r → μ (closedBall 0 r) = ENNReal.ofReal (C * r ^ d))
    (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2)) μ ∧
      (∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ) =
        Real.Gamma (d / 2 + 1) * C * s ^ (-(d / 2)) := by
  let a := Real.sqrt s
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  let φ : E → E := fun z => a • z
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hC' : 0 ≤ C * s ^ (-(d / 2)) := mul_nonneg hC (Real.rpow_nonneg hs.le _)
  have hball' (r : ℝ) (hr : 0 < r) :
      μ.map φ (closedBall 0 r) = ENNReal.ofReal ((C * s ^ (-(d / 2))) * r ^ d) := by
    rw [Measure.map_apply hφ measurableSet_closedBall]
    have hset : φ ⁻¹' closedBall 0 r = closedBall 0 (r / a) := by
      ext z
      simp only [Set.mem_preimage, mem_closedBall, dist_zero_right, φ, norm_smul,
        Real.norm_of_nonneg ha.le]
      rw [le_div_iff₀ ha, mul_comm ‖z‖ a]
    rw [hset, hball (r/a) (div_pos hr ha)]
    congr 1
    have hpow : a ^ d = s ^ (d / 2) := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [Real.div_rpow hr.le ha.le, hpow, Real.rpow_neg hs.le]
    ring
  obtain ⟨hint,hval⟩ := integral_gaussian_of_closedBall_power (μ.map φ)
    (C * s ^ (-(d/2))) d hC' hd hball'
  have hnorm (z : E) : ‖φ z‖ ^ 2 = s * ‖z‖ ^ 2 := by
    simp only [φ, norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
    rw [show a ^ 2 = s from Real.sq_sqrt hs.le]
  have heq (z : E) : Real.exp (-‖φ z‖ ^ 2) = Real.exp (-s * ‖z‖ ^ 2) := by
    rw [hnorm, neg_mul]
  have hf : Continuous (fun z : E => Real.exp (-‖z‖ ^ 2)) := by fun_prop
  have hint' := (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mp hint
  have hint'' : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2)) μ := by
    simpa only [Function.comp_def, heq] using hint'
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable] at hval
  simp_rw [heq] at hval
  exact ⟨hint'',hval.trans (by ring)⟩
theorem pow_mul_gaussian_half_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (k : ℕ) (hk : 0 < k) :
    r ^ k * Real.exp (-(s / 2) * r ^ 2) ≤ ((k : ℝ) / s) ^ ((k : ℝ) / 2) := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let t := s * r ^ 2 / (k : ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hsmall : t * Real.exp (-t) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one t).trans (by simpa using Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have hbase : r ^ 2 * Real.exp (-t) ≤ (k : ℝ) / s := by
    apply (le_div_iff₀ hs).mpr
    have h := (mul_le_mul_of_nonneg_right hsmall hk'.le)
    dsimp [t] at h ⊢
    field_simp at h ⊢
    nlinarith
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ r ^ 2 * Real.exp (-t)) hbase
    (div_nonneg hk'.le (by norm_num : (0 : ℝ) ≤ 2))
  have heq : (r ^ 2 * Real.exp (-t)) ^ ((k : ℝ) / 2) =
      r ^ k * Real.exp (-(s / 2) * r ^ 2) := by
    have hR : (r^2)^((k : ℝ)/2) = r^k := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
      norm_num only [Nat.cast_ofNat]
      have hcast : (2 : ℝ) * ((k : ℝ) / 2) = k := by ring
      rw [hcast, Real.rpow_natCast]
    rw [Real.mul_rpow (sq_nonneg r) (Real.exp_pos _).le, hR, ← Real.exp_mul]
    congr 2
    dsimp [t]
    field_simp
  rwa [heq] at hpow
theorem integral_gaussian_center_parameter_of_closedBall_power
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SFinite μ] (x : E) (C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (hball : ∀ r : ℝ, 0 < r → μ (closedBall x r) = ENNReal.ofReal (C * r ^ d))
    (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z - x‖ ^ 2)) μ ∧
      (∫ z, Real.exp (-s * ‖z - x‖ ^ 2) ∂μ) =
        Real.Gamma (d / 2 + 1) * C * s ^ (-(d / 2)) := by
  let φ : E → E := fun z => z - x
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hball' (r : ℝ) (hr : 0 < r) :
      μ.map φ (closedBall 0 r) = ENNReal.ofReal (C * r ^ d) := by
    rw [Measure.map_apply hφ measurableSet_closedBall]
    have hset : φ ⁻¹' closedBall 0 r = closedBall x r := by
      ext z
      simp only [mem_preimage, mem_closedBall, dist_zero_right, dist_eq_norm, φ, sub_zero]
    rw [hset, hball r hr]
  obtain ⟨hint,hval⟩ := integral_gaussian_parameter_of_closedBall_power (μ.map φ) C d hC hd hball' s hs
  have hf : Continuous (fun z : E => Real.exp (-s * ‖z‖ ^ 2)) := by fun_prop
  have hint' := (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mp hint
  rw [integral_map hφ.aemeasurable hf.aestronglyMeasurable] at hval
  exact ⟨hint',hval⟩
end Preiss
end
section
open MeasureTheory Metric
open scoped BigOperators
namespace Preiss
variable {n m : ℕ}
theorem IsUnitUniform.hasPolynomialGrowthBound (μ : Measure (Euclidean n))
    (hμ : IsUnitUniform m μ) : HasPolynomialGrowthBound μ 1 (m : ℝ) := by
  refine ⟨by positivity, by positivity, ?_⟩
  intro R hR
  rw [hμ.2.2 0 hμ.2.1 R hR]
  apply ENNReal.ofReal_le_ofReal
  rw [one_mul, Real.rpow_natCast]
  exact pow_le_pow_left₀ hR.le (by linarith) m
theorem integrable_gaussianMomentKernel_of_integrable_norm
    (μ : Measure (Euclidean n)) (k : ℕ) (s : ℝ)
    (hint : Integrable (fun z => ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2)) μ) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z) μ := by
  apply hint.mono'
  · have hweight : Continuous (fun z : Euclidean n => Real.exp (-s * ‖z‖ ^ 2)) := by
      fun_prop
    exact (hweight.smul (continuous_momentKernel k)).aestronglyMeasurable
  · filter_upwards [] with z
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (norm_momentKernel_le k z)
      (Real.exp_pos _).le).trans_eq (mul_comm _ _)
theorem integrable_gaussianMomentKernel (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (k : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z) μ := by
  exact integrable_gaussianMomentKernel_of_integrable_norm μ k s
    (integrable_norm_pow_mul_gaussian_of_polynomial_growth μ hμ.1 1 (m : ℝ)
      (IsUnitUniform.hasPolynomialGrowthBound μ hμ) k s hs)
theorem gaussianMass_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (s : ℝ) (hs : 0 < s) :
    gaussianMass μ s = Real.Gamma ((m : ℝ) / 2 + 1) * s ^ (-((m : ℝ) / 2)) := by
  letI : μ.Regular := hμ.1
  have hball (r : ℝ) (hr : 0 < r) :
      μ (closedBall 0 r) = ENNReal.ofReal ((1 : ℝ) * r ^ (m : ℝ)) := by
    simpa only [one_mul, Real.rpow_natCast] using hμ.2.2 0 hμ.2.1 r hr
  simpa only [gaussianMass, mul_one] using
    (integral_gaussian_parameter_of_closedBall_power μ 1 (m : ℝ) zero_le_one
      (Nat.cast_pos.mpr hm) hball s hs).2
theorem norm_gaussianMomentForm_le (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (Euclidean n)), IsUnitUniform m μ →
      ∀ k : ℕ, 0 < k → ∀ s : ℝ, 0 < s →
      ‖gaussianMomentForm μ k s‖ ≤ C * 2 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) *
        s ^ ((k : ℝ) / 2) / (k.factorial : ℝ) := by
  refine ⟨(2 : ℝ) ^ ((m : ℝ) / 2), by positivity, ?_⟩
  intro μ hμ k hk s hs
  have hs2 : 0 < s / 2 := half_pos hs
  have hgrowth := IsUnitUniform.hasPolynomialGrowthBound μ hμ
  have hint (a : ℝ) (ha : 0 < a) (l : ℕ) :
      Integrable (fun z : Euclidean n => ‖z‖ ^ l * Real.exp (-a * ‖z‖ ^ 2)) μ :=
    integrable_norm_pow_mul_gaussian_of_ball_bound μ 1 (m : ℝ) hgrowth.1 hgrowth.2.2 l a ha
  have hmass : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  have hhalf : gaussianMass μ (s/2) = (2 : ℝ)^((m : ℝ)/2) * gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ (s/2) hs2,
      gaussianMass_unitUniform μ hm hμ s hs,
      Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    ring
  have hmoment : (∫ z, ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
      ((k : ℝ)/s)^((k : ℝ)/2) * gaussianMass μ (s/2) := by
    have hgauss : Integrable (fun z : Euclidean n => Real.exp (-(s/2)*‖z‖^2)) μ := by
      simpa only [pow_zero, one_mul] using hint (s/2) hs2 0
    rw [gaussianMass, ← integral_const_mul]
    apply integral_mono (hint s hs k) (hgauss.const_mul _)
    intro z
    have he : Real.exp (-s * ‖z‖^2) =
        Real.exp (-(s/2)*‖z‖^2) * Real.exp (-(s/2)*‖z‖^2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only
    rw [he, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_mul_gaussian_half_le (norm_nonneg z) hs k hk)
      (Real.exp_pos _).le
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoef : 0 ≤ (2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹ := by positivity
  have hn : ‖gaussianMomentForm μ k s‖ ≤
      ((2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹) *
        (∫ z, ‖z‖^k * Real.exp (-s*‖z‖^2) ∂μ) := by
    rw [gaussianMomentForm, norm_smul, Real.norm_of_nonneg hcoef]
    apply mul_le_mul_of_nonneg_left _ hcoef
    calc
      _ ≤ ∫ z, ‖Real.exp (-s*‖z‖^2) • momentKernel k z‖ ∂μ := norm_integral_le_integral_norm _
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_momentKernel, mul_comm]
  apply hn.trans
  apply (mul_le_mul_of_nonneg_left hmoment hcoef).trans_eq
  rw [hhalf, Real.div_rpow (Nat.cast_nonneg k) hs.le, mul_pow]
  have hsval : s ^ k = s ^ ((k : ℝ)/2) * s ^ ((k : ℝ)/2) := by
    rw [← Real.rpow_add hs]
    have h : (k : ℝ)/2 + (k : ℝ)/2 = k := by ring
    rw [h, Real.rpow_natCast]
  rw [hsval]
  have hsp : s ^ ((k : ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  field_simp [hsp, hmass.ne', hfac.ne']
  <;> ring
theorem integral_gaussian_center_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (x : Euclidean n) (hx : x ∈ μ.support)
    (s : ℝ) (hs : 0 < s) :
    (∫ z, Real.exp (-s*‖z-x‖^2) ∂μ) = gaussianMass μ s := by
  letI : μ.Regular := hμ.1
  have hball (r : ℝ) (hr : 0 < r) :
      μ (closedBall x r) = ENNReal.ofReal ((1 : ℝ)*r^(m : ℝ)) := by
    simpa only [one_mul, Real.rpow_natCast] using hμ.2.2 x hx r hr
  have H := (integral_gaussian_center_parameter_of_closedBall_power μ x 1 (m : ℝ)
    zero_le_one (Nat.cast_pos.mpr hm) hball s hs).2
  rw [gaussianMass_unitUniform μ hm hμ s hs]
  simpa only [mul_one] using H
theorem integral_gaussian_exp_inner_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (x : Euclidean n) (hx : x ∈ μ.support)
    (s : ℝ) (hs : 0 < s) :
    (∫ z, Real.exp (-s*‖z‖^2) * Real.exp ((2*s)*inner ℝ z x) ∂μ) =
      Real.exp (s*‖x‖^2) * gaussianMass μ s := by
  rw [← integral_gaussian_center_unitUniform μ hm hμ x hx s hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
  congr 1
  ring
theorem hasSum_gaussianMoment_diagonal (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (x : Euclidean n) (hx : x ∈ μ.support)
    (s : ℝ) (hs : 0 < s) :
    HasSum (fun k : ℕ => gaussianMomentForm μ k s (fun _ => x))
      (Real.exp (s * ‖x‖ ^ 2)) ∧
    Summable (fun k : ℕ => |gaussianMomentForm μ k s (fun _ => x)|) := by
  obtain ⟨hser,habs⟩ := hasSum_integral_gaussian_exp_inner μ 1 (m : ℝ)
    (IsUnitUniform.hasPolynomialGrowthBound μ hμ) x (2*s) s hs
  have hmass : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  have hident (k : ℕ) : gaussianMomentForm μ k s (fun _ => x) =
      (gaussianMass μ s)⁻¹ * ((2*s)^k/(k.factorial : ℝ) *
        ∫ z, (inner ℝ z x)^k * Real.exp (-s*‖z‖^2) ∂μ) := by
    rw [gaussianMomentForm_apply μ k s (integrable_gaussianMomentKernel μ hm hμ k s hs)]
    simp only [gaussianMoment, gaussianMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hident]
  constructor
  · convert! hser.mul_left (gaussianMass μ s)⁻¹ using 1
    rw [integral_gaussian_exp_inner_unitUniform μ hm hμ x hx s hs]
    field_simp [hmass.ne']
  · simpa only [abs_mul] using habs.mul_left |(gaussianMass μ s)⁻¹|
theorem gaussianMoment_taylor_remainder
    (hm : 0 < m) (q : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure (Euclidean n)), IsUnitUniform m μ →
      ∀ x ∈ μ.support, ∀ s : ℝ, 0 < s →
      |(∑ k ∈ Finset.range (2*q),gaussianMomentForm μ (k+1) s (fun _ => x)) -
        ∑ j ∈ Finset.range q,s^(j+1)*‖x‖^(2*(j+1))/((j+1).factorial : ℝ)| ≤
          C*(s*‖x‖^2)^((q : ℝ)+1/2) := by
  obtain ⟨C,hC,hbound⟩ := norm_gaussianMomentForm_le (n := n) hm
  let A (k : ℕ) : ℝ := 2^k*(k : ℝ)^((k : ℝ)/2)/(k.factorial : ℝ)
  let c (k : ℕ) : ℝ := C*A k + 1/(k.factorial : ℝ)
  have hAn (k : ℕ) : 0 ≤ A k := by dsimp [A]; positivity
  have hc (k : ℕ) : 0 ≤ c k := add_nonneg (mul_nonneg hC (hAn k)) (by positivity)
  have hAs : Summable A := summable_pow_mul_halfPower_div_factorial 2 (by norm_num)
  have hds : Summable (fun k : ℕ => 1/(k.factorial : ℝ)) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  have hcs : Summable c := (hAs.mul_left C).add hds
  refine ⟨(∑' k,c k)+Real.exp 1,add_nonneg (tsum_nonneg hc) (Real.exp_pos _).le,?_⟩
  intro μ hμ x hx s hs
  let r : ℝ := Real.sqrt s * ‖x‖
  let f (k : ℕ) := gaussianMomentForm μ k s (fun _ => x)
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hrsq : r^2 = s*‖x‖^2 := by
    dsimp [r]
    rw [mul_pow,Real.sq_sqrt hs.le]
  have hmass : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [gaussianMomentForm_apply μ 0 s (integrable_gaussianMomentKernel μ hm hμ 0 s hs)]
    have hmassint : (∫ z,Real.exp (-s*‖z‖^2) ∂μ) ≠ 0 := hmass.ne'
    have hmassint' : (∫ z,Real.exp (-(s*‖z‖^2)) ∂μ) ≠ 0 := by
      simpa only [neg_mul] using hmassint
    simp [gaussianMoment,hmassint']
  have hf : HasSum f (Real.exp (r^2)) := by
    rw [hrsq]
    exact (hasSum_gaussianMoment_diagonal μ hm hμ x hx s hs).1
  have hb (k : ℕ) : |f k| ≤ c k*r^k := by
    by_cases hk : k = 0
    · subst k
      rw [hf0]
      simp only [abs_one,pow_zero,mul_one]
      simpa [c,A] using (show (1 : ℝ) ≤ C+1 by linarith)
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hop : |f k| ≤ ‖gaussianMomentForm μ k s‖ * ‖x‖^k := by
        simpa only [f,Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
          (gaussianMomentForm μ k s).le_opNorm (fun _ => x)
      have hp : s^((k : ℝ)/2)*‖x‖^k = r^k := by
        rw [Real.rpow_div_two_eq_sqrt _ hs.le,Real.rpow_natCast]
        exact (mul_pow _ _ _).symm
      calc
        _ ≤ ‖gaussianMomentForm μ k s‖*‖x‖^k := hop
        _ ≤ (C*2^k*(k : ℝ)^((k : ℝ)/2)*s^((k : ℝ)/2)/(k.factorial : ℝ))*‖x‖^k :=
          mul_le_mul_of_nonneg_right (hbound μ hμ k hkpos s hs) (pow_nonneg (norm_nonneg x) _)
        _ = (C*A k)*r^k := by rw [← hp]; dsimp [A]; ring
        _ ≤ c k*r^k := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
          dsimp [c]
          exact le_add_of_nonneg_right (by positivity)
  have H := power_series_gaussian_taylor_remainder hr hc hcs hf hf0 hb q
  have hpoly : (∑ j ∈ Finset.range q,r^(2*(j+1))/((j+1).factorial : ℝ)) =
      ∑ j ∈ Finset.range q,s^(j+1)*‖x‖^(2*(j+1))/((j+1).factorial : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul,hrsq,mul_pow,pow_mul]
  have hpower : r^(2*q+1) = (s*‖x‖^2)^((q : ℝ)+1/2) := by
    rw [← hrsq]
    have hcast : (2 : ℝ)*((q : ℝ)+1/2) = (2*q+1 : ℕ) := by push_cast; ring
    calc
      _ = r^((2*q+1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = r^((2 : ℝ)*((q : ℝ)+1/2)) := by rw [hcast]
      _ = (r^(2 : ℝ))^((q : ℝ)+1/2) := Real.rpow_mul hr _ _
      _ = _ := by rw [Real.rpow_two]
  rw [hpoly,hpower] at H
  exact H
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem integrable_gaussian_inner_sq_unitUniform
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (s : ℝ) (hs : 0 < s) (u : Euclidean n) :
    Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2) μ := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euclidean n) ℝ
    ![u,u]).integrable_comp (integrable_gaussianMomentKernel μ hm hμ 2 s hs)
  simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
    Fin.prod_univ_two, pow_two, mul_assoc] using h
theorem integrable_gaussian_inner_sq_centered_unitUniform
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (s : ℝ) (hs : 0 < s) (b u w : Euclidean n) :
    Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 * inner ℝ (z-b) w) μ := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => Euclidean n) ℝ
    ![u,u,w]).integrable_comp (integrable_gaussianMomentKernel μ hm hμ 3 s hs)
  have h₃ : Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 * inner ℝ z w) μ := by
    simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
      Fin.prod_univ_three, pow_two, mul_assoc] using h
  have h₂ := integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs u
  have hsub : Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 * inner ℝ z w -
      Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 * inner ℝ b w) μ :=
    h₃.sub (h₂.mul_const (inner ℝ b w))
  simpa only [inner_sub_left, mul_sub] using hsub
theorem normalized_gaussian_inner_sq_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B) (u : Euclidean n) :
    Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (B 2 1 ![u,u] / 2)) := by
  have ht := (gaussianMoment_first_scaled_limit μ B hB 2 (by decide) ![u,u]).div_const 2
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  rw [gaussianMomentForm_apply μ 2 s (integrable_gaussianMomentKernel μ hm hμ 2 s hs')]
  simp only [gaussianMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  have hi : (∫ z, (inner ℝ z u * inner ℝ z u) * Real.exp (-s*‖z‖^2) ∂μ) =
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z u)^2 ∂μ := by
    congr 1
    funext z
    ring
  rw [hi]
  norm_num
  have hmass : gaussianMass μ s ≠ 0 := by
    rw [gaussianMass_unitUniform μ hm hμ s hs']
    exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs' _)).ne'
  unfold gaussianMass at hmass ⊢
  simp only [neg_mul] at hmass ⊢
  field_simp [hmass, hs'.ne']
  <;> ring
end Preiss
end
section
open Filter Set Asymptotics
open scoped Topology
namespace Preiss
theorem isLittleO_rpow_nhdsGT_zero {a b : ℝ} (h : b < a) :
    IsLittleO (𝓝[>] (0 : ℝ)) (fun s : ℝ => s ^ a) (fun s : ℝ => s ^ b) := by
  apply isLittleO_of_tendsto'
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun hz => ((Real.rpow_pos_of_pos hs b).ne' hz).elim
  · have ht : Tendsto (fun s : ℝ => s ^ (a - b)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (sub_pos.mpr h).ne'] using
        ((Real.continuous_rpow_const (sub_pos.mpr h).le).tendsto 0).mono_left nhdsWithin_le_nhds
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.rpow_sub hs a b
theorem eq_zero_of_isLittleO_pow_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (q : ℕ) (a : F)
    (h : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s : ℝ => (s ^ q) • a) (fun s : ℝ => s ^ q)) : a = 0 := by
  have heq : (fun s : ℝ => (s ^ q)⁻¹ • ((s ^ q) • a)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ => a) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero q (ne_of_gt (show 0 < s from hs))), one_smul]
  exact tendsto_nhds_unique tendsto_const_nhds
    (h.tendsto_inv_smul_nhds_zero.congr' heq)
theorem taylorCoefficient_eq_zero_of_lt_growth {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : ℝ → F) (A : ℕ → F) {a : ℝ}
    (hbound : IsBigO (𝓝[>] (0 : ℝ)) f (fun s : ℝ => s ^ a))
    (hexp : ∀ q : ℕ, 0 < q → IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => f s - ∑ i ∈ Finset.range q, s ^ (i + 1) • A (i + 1))
      (fun s : ℝ => s ^ q)) :
    ∀ j : ℕ, 0 < j → (j : ℝ) < a → A j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hja
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hpoly (s : ℝ) : (∑ i ∈ Finset.range (q + 1), s ^ (i + 1) • A (i + 1)) =
        s ^ (q + 1) • A (q + 1) := by
      rw [Finset.sum_range_succ]
      have hz : (∑ i ∈ Finset.range q, s ^ (i + 1) • A (i + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hiq : i + 1 < q + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        rw [ih (i + 1) hiq (Nat.succ_pos _) ((Nat.cast_lt.mpr hiq).trans hja), smul_zero]
      rw [hz, zero_add]
    have hf : IsLittleO (𝓝[>] (0 : ℝ)) f (fun s : ℝ => s ^ (q + 1)) := by
      simpa only [Real.rpow_natCast] using hbound.trans_isLittleO (isLittleO_rpow_nhdsGT_zero hja)
    have hdiff := hf.sub (hexp (q + 1) (Nat.succ_pos _))
    apply eq_zero_of_isLittleO_pow_smul (q + 1) (A (q + 1))
    convert! hdiff using 1
    funext s
    rw [hpoly]
    abel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_coherent_taylor_coefficients_of_finite_jets (f : ℝ → F)
    (h : ∀ q : ℕ, 0 < q → ∃ A : ℕ → F, ∀ j : ℕ, 0 < j → j ≤ q →
      IsLittleO (𝓝[>] (0 : ℝ))
        (fun s => f s - ∑ i ∈ Finset.range j, s ^ (i + 1) • A (i + 1))
        (fun s : ℝ => s ^ j)) :
    ∃ A : ℕ → F, ∀ q : ℕ, 0 < q →
      IsLittleO (𝓝[>] (0 : ℝ))
        (fun s => f s - ∑ i ∈ Finset.range q, s ^ (i + 1) • A (i + 1))
        (fun s : ℝ => s ^ q) := by
  classical
  choose A hA using fun q : ℕ => h (q + 1) (Nat.succ_pos _)
  have agree : ∀ j : ℕ, 0 < j → ∀ p q : ℕ, j ≤ p + 1 → j ≤ q + 1 → A p j = A q j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj p q hjp hjq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have hprev (s : ℝ) : (∑ i ∈ Finset.range k, s ^ (i + 1) • A p (i + 1)) =
          ∑ i ∈ Finset.range k, s ^ (i + 1) • A q (i + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hik : i + 1 < k + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hi)
        rw [ih (i + 1) hik (Nat.succ_pos _) p q (by omega) (by omega)]
      have hdiff := (hA q (k + 1) (Nat.succ_pos _) hjq).sub
        (hA p (k + 1) (Nat.succ_pos _) hjp)
      have hz : A p (k + 1) - A q (k + 1) = 0 := by
        apply eq_zero_of_isLittleO_pow_smul (k + 1)
        convert! hdiff using 1
        funext s
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev, smul_sub]
        abel
      exact sub_eq_zero.mp hz
  refine ⟨fun j => A j j, ?_⟩
  intro q hq
  have heq (s : ℝ) : (∑ i ∈ Finset.range q, s ^ (i + 1) • A (i + 1) (i + 1)) =
      ∑ i ∈ Finset.range q, s ^ (i + 1) • A q (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [agree (i + 1) (Nat.succ_pos _) (i + 1) q (by omega) (by have := Finset.mem_range.mp hi; omega)]
  simpa only [heq] using hA q q hq (Nat.le_succ q)
theorem taylorCoefficient_eq_of_exact_monomial
    (f : ℝ → F) (A : ℕ → F) (a : F) (d : ℕ) (hd : 0 < d)
    (hf : ∀ s : ℝ, 0 < s → f s = s ^ d • a)
    (hA : ∀ q : ℕ, 0 < q → IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => f s - ∑ i ∈ Finset.range q, s ^ (i+1) • A (i+1))
      (fun s : ℝ => s ^ q)) :
    ∀ j : ℕ, 0 < j → A j = if j = d then a else 0 := by
  classical
  let C : ℕ → F := fun j => if j = d then a else 0
  have hpoly (q : ℕ) (s : ℝ) :
      (∑ i ∈ Finset.range q, s ^ (i+1) • C (i+1)) =
        if d ≤ q then s ^ d • a else 0 := by
    by_cases hq : d ≤ q
    · rw [if_pos hq, Finset.sum_eq_single (d-1)]
      · simp only [show d-1+1=d by omega, C, if_pos rfl]
      · intro i hi hne
        have hne' : i+1 ≠ d := by omega
        simp only [C, if_neg hne', smul_zero]
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hq]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i+1 ≠ d := by have := Finset.mem_range.mp hi; omega
      simp only [C, if_neg hne, smul_zero]
  have hC (q : ℕ) (hq : 0 < q) : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => f s - ∑ i ∈ Finset.range q, s ^ (i+1) • C (i+1))
      (fun s : ℝ => s ^ q) := by
    have hm : IsLittleO (𝓝[>] (0 : ℝ))
        (fun s => s ^ d • a - (if d ≤ q then s ^ d • a else 0))
        (fun s : ℝ => s ^ q) := by
      by_cases hle : d ≤ q
      · simp only [hle, if_true, sub_self]
        exact isLittleO_zero _ _
      · simp only [hle, if_false, sub_zero]
        have hb : IsBigO (𝓝[>] (0 : ℝ)) (fun s : ℝ => s ^ d • a)
            (fun s : ℝ => s ^ d) := by
          apply IsBigO.of_bound ‖a‖
          exact Filter.Eventually.of_forall (fun s => by simp only [norm_smul]; rw [mul_comm])
        apply hb.trans_isLittleO
        simpa only [Real.rpow_natCast] using
          isLittleO_rpow_nhdsGT_zero (a := (d : ℝ)) (b := (q : ℝ))
            (Nat.cast_lt.mpr (by omega))
    apply hm.congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hf s hs, hpoly]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hprev (s : ℝ) : (∑ i ∈ Finset.range q, s ^ (i+1) • A (i+1)) =
        ∑ i ∈ Finset.range q, s ^ (i+1) • C (i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (i+1) (by have := Finset.mem_range.mp hi; omega) (by omega)]
    have hdiff := (hC (q+1) (by omega)).sub (hA (q+1) (by omega))
    have hsmall : IsLittleO (𝓝[>] (0 : ℝ))
        (fun s : ℝ => s ^ (q+1) • (A (q+1) - C (q+1)))
        (fun s : ℝ => s ^ (q+1)) := by
      convert! hdiff using 1
      funext s
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev]
      simp only [smul_sub]
      abel
    exact sub_eq_zero.mp (eq_zero_of_isLittleO_pow_smul (q+1) (A (q+1)-C (q+1)) hsmall)
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
namespace Preiss
variable {n m : ℕ}
noncomputable def momentTraceCLM (n : ℕ) : MomentForm n 2 →L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euclidean n) ℝ
    (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i)
theorem momentTraceCLM_apply (A : MomentForm n 2) :
    momentTraceCLM n A = bilinearTrace (momentBilinear A) := by
  rw [bilinearTrace_eq_sum_diagonal _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [momentTraceCLM, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.apply_apply, momentBilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j <;> rfl
theorem momentTraceCLM_momentKernel (z : Euclidean n) :
    momentTraceCLM n (momentKernel 2 z) = ‖z‖ ^ 2 := by
  simp only [momentTraceCLM, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.apply_apply, momentKernel_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).sum_sq_inner_left z
theorem integral_norm_sq_gaussian_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (s : ℝ) (hs : 0 < s) :
    (∫ z, ‖z‖ ^ 2 * Real.exp (-s * ‖z‖ ^ 2) ∂μ) =
      ((m : ℝ) / (2 * s)) * gaussianMass μ s := by
  have hg := IsUnitUniform.hasPolynomialGrowthBound μ hμ
  have hd : HasDerivAt (gaussianMass μ)
      (-(∫ z, ‖z‖ ^ 2 * Real.exp (-s * ‖z‖ ^ 2) ∂μ)) s := by
    have h := hasDerivAt_integral_polynomial_gaussian_of_ball_bound μ 1 (m : ℝ)
      hg.1 hg.2.2 (1 : MvPolynomial (Fin n) ℝ) s hs
    simp only [map_one, mul_one, one_mul] at h
    exact h
  have hp := (Real.hasDerivAt_rpow_const (p := -((m : ℝ) / 2))
    (Or.inl hs.ne')).const_mul (Real.Gamma ((m : ℝ) / 2 + 1))
  have heq : gaussianMass μ =ᶠ[𝓝 s]
      (fun t => Real.Gamma ((m : ℝ) / 2 + 1) * t ^ (-((m : ℝ) / 2))) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact gaussianMass_unitUniform μ hm hμ t ht
  have hder := hd.unique (hp.congr_of_eventuallyEq heq)
  have hpow : s ^ (-((m : ℝ) / 2) - 1) = s ^ (-((m : ℝ) / 2)) / s := by
    rw [Real.rpow_sub hs, Real.rpow_one]
  rw [hpow] at hder
  rw [gaussianMass_unitUniform μ hm hμ s hs]
  linear_combination -hder
theorem trace_gaussianMomentForm_two (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (s : ℝ) (hs : 0 < s) :
    bilinearTrace (momentBilinear (gaussianMomentForm μ 2 s)) = (m : ℝ) * s := by
  have hint := integrable_gaussianMomentKernel μ hm hμ 2 s hs
  have hmass : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  rw [← momentTraceCLM_apply, gaussianMomentForm, map_smul]
  rw [← (momentTraceCLM n).integral_comp_comm hint]
  simp only [map_smul, momentTraceCLM_momentKernel, smul_eq_mul]
  have hswap : (∫ z, Real.exp (-s * ‖z‖ ^ 2) * ‖z‖ ^ 2 ∂μ) =
      ∫ z, ‖z‖ ^ 2 * Real.exp (-s * ‖z‖ ^ 2) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => mul_comm _ _)
  rw [hswap, integral_norm_sq_gaussian_unitUniform μ hm hμ s hs]
  norm_num
  field_simp [hmass.ne', hs.ne']
  <;> ring
theorem trace_secondMomentCoefficient_eq_zero
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B) :
    bilinearTrace (momentBilinear (B 2 2)) = 0 := by
  have herror (q : ℕ) (hq : 0 < q) : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => momentTraceCLM n (gaussianMomentForm μ 2 s - momentTaylorPolynomial B 2 q s))
      (fun s : ℝ => s ^ q) :=
    (ContinuousLinearMap.isBigO_comp (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (F := MomentForm n 2) (G := ℝ) (momentTraceCLM n)
      (fun s => gaussianMomentForm μ 2 s - momentTaylorPolynomial B 2 q s)
      (𝓝[>] (0 : ℝ))).trans_isLittleO (hB.2 2 (by decide) q hq)
  have hfirst : momentTraceCLM n (B 2 1) = (m : ℝ) := by
    have hsmall : IsLittleO (𝓝[>] (0 : ℝ))
        (fun s : ℝ => s ^ 1 • ((m : ℝ) - momentTraceCLM n (B 2 1)))
        (fun s : ℝ => s ^ 1) := by
      apply (herror 1 (by decide)).congr' ?_ (Filter.EventuallyEq.refl _ _)
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [map_sub, momentTraceCLM_apply (gaussianMomentForm μ 2 s),
        trace_gaussianMomentForm_two μ hm hμ s hs]
      simp only [momentTaylorPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, map_add, map_smul, map_zero, smul_eq_mul]
      norm_num
      <;> ring
    have hz := eq_zero_of_isLittleO_pow_smul 1
      ((m : ℝ) - momentTraceCLM n (B 2 1)) hsmall
    linarith
  have hsecond : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s : ℝ => s ^ 2 • (-(1 / 2 : ℝ) * momentTraceCLM n (B 2 2)))
      (fun s : ℝ => s ^ 2) := by
    apply (herror 2 (by decide)).congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [map_sub, momentTraceCLM_apply (gaussianMomentForm μ 2 s),
      trace_gaussianMomentForm_two μ hm hμ s hs]
    simp only [momentTaylorPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, map_add, map_smul, map_zero, smul_eq_mul]
    norm_num
    rw [hfirst]
    ring
  have hz := eq_zero_of_isLittleO_pow_smul 2
    (-(1 / 2 : ℝ) * momentTraceCLM n (B 2 2)) hsecond
  rw [← momentTraceCLM_apply]
  linarith
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem hasDerivAt_normalized_polynomial_gaussian_unitUniform
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (P : MvPolynomial (Fin n) ℝ) (s : ℝ) (hs : 0 < s) :
    HasDerivAt
      (fun t => (∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-t * ‖z‖^2) ∂μ) /
        gaussianMass μ t)
      (((m : ℝ) / (2*s)) *
          ((∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖^2) ∂μ) /
            gaussianMass μ s) -
        (∫ z, ‖z‖^2 * MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖^2) ∂μ) /
          gaussianMass μ s) s := by
  have hg := IsUnitUniform.hasPolynomialGrowthBound μ hμ
  have hN := hasDerivAt_integral_polynomial_gaussian_of_ball_bound μ 1 (m : ℝ)
    hg.1 hg.2.2 P s hs
  have hI : HasDerivAt (gaussianMass μ)
      (-((m : ℝ) / (2*s)) * gaussianMass μ s) s := by
    have h := hasDerivAt_integral_polynomial_gaussian_of_ball_bound μ 1 (m : ℝ)
      hg.1 hg.2.2 (1 : MvPolynomial (Fin n) ℝ) s hs
    simp only [map_one, mul_one, one_mul] at h
    rw [integral_norm_sq_gaussian_unitUniform μ hm hμ s hs] at h
    have heq : (fun t : ℝ => ∫ z, Real.exp (-t * ‖z‖^2) ∂μ) = gaussianMass μ := rfl
    rw [← heq]
    simpa only [gaussianMass, neg_mul] using h
  have hmass : gaussianMass μ s ≠ 0 := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)).ne'
  convert! hN.div hI hmass using 1
  field_simp [hmass, hs.ne']
  <;> ring
theorem hasDerivAt_normalized_centered_gaussian_unitUniform
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (b w : Euclidean n) (s : ℝ) (hs : 0 < s) :
    HasDerivAt
      (fun t => (∫ z, inner ℝ (z-b) w * Real.exp (-t * ‖z‖^2) ∂μ) / gaussianMass μ t)
      (((m : ℝ) / (2*s)) *
          ((∫ z, inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ) / gaussianMass μ s) -
        (∫ z, ‖z‖^2 * inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ) /
          gaussianMass μ s) s := by
  let P : MvPolynomial (Fin n) ℝ :=
    (∑ j : Fin n, MvPolynomial.C (w j) * MvPolynomial.X j) - MvPolynomial.C (inner ℝ b w)
  have heval (z : Euclidean n) : MvPolynomial.eval (fun j => z j) P = inner ℝ (z-b) w := by
    rw [inner_sub_left]
    change MvPolynomial.eval (fun j => z j) P = (∑ j : Fin n, w j * z j) - inner ℝ b w
    simp [P]
  simpa only [heval] using hasDerivAt_normalized_polynomial_gaussian_unitUniform μ hm hμ P s hs
end Preiss
end
section
open Filter Set
open scoped Topology
namespace Preiss
theorem scale_derivative_limit_eq_zero
    (f f' : ℝ → ℝ) (a L : ℝ)
    (hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt f (f' s) s)
    (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a))
    (hL : Tendsto (fun s => s * f' s) (𝓝[>] (0 : ℝ)) (𝓝 L)) : L = 0 := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun s => s * f s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul hf
  have hquot : Tendsto (fun s => (s * f s) / s) (𝓝[>] (0 : ℝ)) (𝓝 (a + L)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun s => f s + s * f' s)
      (g' := fun _ => (1 : ℝ)) ?_ ?_ ?_ hnum hid ?_
    · filter_upwards [hd] with s hs
      convert! (hasDerivAt_id s).mul hs using 1 <;> simp
    · exact Eventually.of_forall fun s => hasDerivAt_id s
    · exact Eventually.of_forall fun _ => one_ne_zero
    · simpa only [div_one] using hf.add hL
  have hquot' : Tendsto (fun s => (s * f s) / s) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    apply hf.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_div_cancel_left₀ (f s) (ne_of_gt hs)).symm
  have h := tendsto_nhds_unique hquot hquot'
  linarith
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
theorem tendsto_scale_normalized_integral_of_ae_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : ℝ → X → ℝ) (f : X → ℝ) (C : ℝ)
    (hw : ∀ s > 0, ∀ᵐ z ∂μ, 0 ≤ w s z)
    (hint : ∀ s > 0, Integrable (w s) μ)
    (hmass : ∀ s > 0, 0 < ∫ z, w s z ∂μ)
    (hbound : ∀ᵐ z ∂μ, ‖f z‖ ≤ C) :
    Tendsto (fun s => (s / (∫ z, w s z ∂μ)) * ∫ z, w s z * f z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun s : ℝ => s * C) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hi : ‖∫ z, w s z * f z ∂μ‖ ≤ C * ∫ z, w s z ∂μ := by
      calc
        _ ≤ ∫ z, C * w s z ∂μ := norm_integral_le_of_norm_le ((hint s hs').const_mul C) (by
          filter_upwards [hw s hs', hbound] with z hz hb
          rw [norm_mul, Real.norm_of_nonneg hz]
          exact (mul_le_mul_of_nonneg_left hb hz).trans_eq (mul_comm _ _))
        _ = _ := integral_const_mul _ _
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg hs'.le (hmass s hs').le)]
    calc
      _ ≤ (s / (∫ z, w s z ∂μ)) * (C * ∫ z, w s z ∂μ) :=
        mul_le_mul_of_nonneg_left hi (div_nonneg hs'.le (hmass s hs').le)
      _ = s * C := by field_simp [(hmass s hs').ne']
  · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hid.mul_const C
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
def IsOrthogonalGrading (P : Fin N → E →L[ℝ] E) : Prop :=
  (∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y)) ∧
  (∀ i, (P i).comp (P i) = P i) ∧
  (∀ i j, i ≠ j → (P i).comp (P j) = 0) ∧
  (∑ i, P i) = ContinuousLinearMap.id ℝ E
noncomputable def weightedGrading (P : Fin N → E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  ∑ i, (s ^ (i.val + 1)) • P i
noncomputable def weightedComplement (P : Fin N → E →L[ℝ] E) (V : Submodule ℝ E) (s : ℝ) :
    Submodule ℝ E := Vᗮ.comap (weightedGrading P s).toLinearMap
end Preiss
end
section
open scoped BigOperators
namespace Preiss
theorem starProjection_span_orthonormal {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ι → E) (hu : Orthonormal ℝ u) :
    (Submodule.span ℝ (Set.range u)).starProjection =
      ∑ i, InnerProductSpace.rankOne ℝ (u i) (u i) := by
  have hb : Orthonormal ℝ (Module.Basis.span hu.linearIndependent) := by
    have heq : (Module.Basis.span hu.linearIndependent : ι → Submodule.span ℝ (Set.range u)) =
        fun i => ⟨u i, Submodule.subset_span (Set.mem_range_self i)⟩ := by
      funext i
      exact Module.Basis.span_apply hu.linearIndependent i
    rw [heq]
    exact orthonormal_span hu
  let b := (Module.Basis.span hu.linearIndependent).toOrthonormalBasis hb
  have hcoe (i : ι) : (b i : E) = u i := by
    simp [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply]
  simpa only [hcoe] using b.starProjection_eq_sum_rankOne
theorem starProjection_span_orthonormal_apply {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : ι → E) (hu : Orthonormal ℝ u) (x : E) :
    (Submodule.span ℝ (Set.range u)).starProjection x =
      ∑ i, (inner ℝ (u i) x) • u i := by
  rw [starProjection_span_orthonormal u hu]
  simp
end Preiss
end
section
open scoped BigOperators
namespace Preiss
abbrev PolynomialFeatureIndex (n N : ℕ) := Σ k : Fin N, (Fin (k.val + 1) → Fin n)
abbrev PolynomialFeatureSpace (n N : ℕ) := EuclideanSpace ℝ (PolynomialFeatureIndex n N)
noncomputable def polynomialFeature {n : ℕ} (N : ℕ) (x : Euclidean n) :
    PolynomialFeatureSpace n N :=
  WithLp.toLp 2 (fun i =>
    Real.sqrt ((2 : ℝ) ^ (i.1.val + 1) / ((i.1.val + 1).factorial : ℝ)) *
      ∏ j, x (i.2 j))
noncomputable def polynomialFeatureBlock {n N : ℕ} (k : Fin N) :
    Submodule ℝ (PolynomialFeatureSpace n N) :=
  Submodule.span ℝ (Set.range (fun ι : Fin (k.val + 1) → Fin n =>
    EuclideanSpace.single (⟨k, ι⟩ : PolynomialFeatureIndex n N) (1 : ℝ)))
noncomputable def polynomialFeatureProjection {n N : ℕ} (k : Fin N) :
    PolynomialFeatureSpace n N →L[ℝ] PolynomialFeatureSpace n N :=
  (polynomialFeatureBlock (n := n) k).starProjection
theorem polynomialFeatureProjection_apply {n N : ℕ} (k : Fin N)
    (x : PolynomialFeatureSpace n N) (i : PolynomialFeatureIndex n N) :
    polynomialFeatureProjection k x i = if i.1 = k then x i else 0 := by
  classical
  let u : (Fin (k.val+1) → Fin n) → PolynomialFeatureSpace n N :=
    fun j => EuclideanSpace.single ⟨k,j⟩ 1
  have hu : Orthonormal ℝ u := by
    simpa only [u, Function.comp_def, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (PolynomialFeatureIndex n N) ℝ).orthonormal.comp
        (fun j : Fin (k.val+1) → Fin n => (⟨k,j⟩ : PolynomialFeatureIndex n N))
        (fun a b h => by simpa using h)
  change (Submodule.span ℝ (Set.range u)).starProjection x i = _
  rw [starProjection_span_orthonormal_apply u hu]
  obtain ⟨l,j⟩ := i
  by_cases hl : l = k
  · subst l
    simp [u, EuclideanSpace.inner_single_left, Pi.single_apply]
  · have hne (a : Fin (k.val+1) → Fin n) :
        (⟨k,a⟩ : PolynomialFeatureIndex n N) ≠ ⟨l,j⟩ := by
      intro h
      exact hl (congrArg Sigma.fst h).symm
    simp [u, hl, EuclideanSpace.inner_single_left, PiLp.single_apply, hne]
theorem polynomialFeatureProjection_isOrthogonalGrading (n N : ℕ) :
    IsOrthogonalGrading (polynomialFeatureProjection (n := n) (N := N)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x y
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  · intro i
    ext x j
    by_cases hji : j.1 = i <;>
      simp [ContinuousLinearMap.comp_apply, polynomialFeatureProjection_apply, hji]
  · intro i j hij
    ext x k
    by_cases hki : k.1 = i
    · simp [ContinuousLinearMap.comp_apply, polynomialFeatureProjection_apply, hki, hij]
    · simp [ContinuousLinearMap.comp_apply, polynomialFeatureProjection_apply, hki]
  · ext x i
    simp [ContinuousLinearMap.sum_apply, polynomialFeatureProjection_apply]
theorem polynomialFeatureProjection_inner {n N : ℕ} (k : Fin N)
    (x y : Euclidean n) :
    inner ℝ (polynomialFeatureProjection k (polynomialFeature N x))
      (polynomialFeature N y) =
      ((2 : ℝ) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) *
        (inner ℝ x y) ^ (k.val + 1) := by
  classical
  change (∑ i : PolynomialFeatureIndex n N,
    polynomialFeature N y i * polynomialFeatureProjection k (polynomialFeature N x) i) = _
  simp_rw [polynomialFeatureProjection_apply]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [if_pos rfl]
    change (∑ j : Fin (k.val + 1) → Fin n,
      (Real.sqrt ((2 : ℝ) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) * ∏ a, y (j a)) *
      (Real.sqrt ((2 : ℝ) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)) * ∏ a, x (j a))) = _
    rw [show inner ℝ x y = ∑ i : Fin n, y i * x i from rfl,
      Fintype.sum_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_mul_distrib]
    let c : ℝ := (2 : ℝ) ^ (k.val + 1) / ((k.val + 1).factorial : ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    change (Real.sqrt c * ∏ a, y (j a)) * (Real.sqrt c * ∏ a, x (j a)) =
      c * ((∏ a, y (j a)) * ∏ a, x (j a))
    calc
      _ = (Real.sqrt c * Real.sqrt c) * ((∏ a, y (j a)) * ∏ a, x (j a)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hc]
  · intro l hl hlk
    simp [hlk]
  · simp
theorem norm_pow_eq_sum_coordinate_monomials {n : ℕ} (x : Euclidean n) (d : ℕ) :
    ‖x‖ ^ (2 * d) = ∑ f : Fin d → Fin n, (∏ j, x (f j)) ^ 2 := by
  have hn : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (∑ i : Fin n, x i * x i) = _
    simp only [pow_two]
  rw [pow_mul, hn, Fintype.sum_pow]
  simp only [Finset.prod_pow]
theorem exists_normPolynomial_feature_functionals (n q : ℕ) :
    ∃ L : Fin q → PolynomialFeatureSpace n (2 * q) →L[ℝ] ℝ,
      ∀ j x, L j (polynomialFeature (2 * q) x) = ‖x‖ ^ (2 * (j.val + 1)) := by
  classical
  suffices ∀ j : Fin q, ∃ L : PolynomialFeatureSpace n (2 * q) →L[ℝ] ℝ,
      ∀ x, L (polynomialFeature (2 * q) x) = ‖x‖ ^ (2 * (j.val+1)) by
    choose L hL using this
    exact ⟨L,hL⟩
  intro j
  let d := j.val + 1
  let k : Fin (2*q) := ⟨d+d-1, by dsimp [d]; omega⟩
  have hkd : k.val+1 = d+d := by dsimp [k,d]; omega
  let e : Fin (k.val+1) ≃ Fin (d+d) := finCongr hkd
  let ζ : (Fin d → Fin n) → Fin (k.val+1) → Fin n :=
    fun f => (Fin.append f f) ∘ e
  let c : ℝ := Real.sqrt ((2 : ℝ)^(k.val+1) / ((k.val+1).factorial : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c⁻¹ • ∑ f : Fin d → Fin n,
    EuclideanSpace.proj (⟨k,ζ f⟩ : PolynomialFeatureIndex n (2*q)), ?_⟩
  intro x
  have hprod (f : Fin d → Fin n) :
      (∏ a, x (ζ f a)) = (∏ a, x (f a))^2 := by
    calc
      _ = ∏ a : Fin (d+d), x (Fin.append f f a) :=
        Fintype.prod_equiv e _ _ (fun a => rfl)
      _ = _ := by
        rw [Fin.prod_univ_add]
        simp only [Fin.append_left, Fin.append_right, pow_two]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  change c⁻¹ * (∑ f : Fin d → Fin n, c * ∏ a, x (ζ f a)) = _
  rw [← Finset.mul_sum]
  simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hprod]
  exact (norm_pow_eq_sum_coordinate_monomials x d).symm
theorem polynomialFeature_weighted_inner {n N : ℕ} (s : ℝ) (x z : Euclidean n) :
    inner ℝ (polynomialFeature N z)
      (weightedGrading polynomialFeatureProjection s (polynomialFeature N x)) =
      ∑ k : Fin N, (s ^ (k.val+1) *
        ((2 : ℝ) ^ (k.val+1) / ((k.val+1).factorial : ℝ))) *
          (inner ℝ z x) ^ (k.val+1) := by
  simp only [weightedGrading, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (polynomialFeatureProjection k (polynomialFeature N x))
      (polynomialFeature N z), polynomialFeatureProjection_inner,
    real_inner_comm z x]
  ring
noncomputable def polynomialFeatureMultilinearBlock {n N : ℕ} (k : Fin N) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k.val+1) => Euclidean n)
      (PolynomialFeatureSpace n N) :=
  ∑ ι : Fin (k.val+1) → Fin n,
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (k.val+1)) ℝ).compContinuousLinearMap
      (fun j => EuclideanSpace.proj (ι j))).smulRight
        (EuclideanSpace.single (⟨k,ι⟩ : PolynomialFeatureIndex n N)
          (Real.sqrt ((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ))))
theorem polynomialFeatureMultilinearBlock_apply {n N : ℕ} (k : Fin N)
    (u : Fin (k.val+1) → Euclidean n) :
    polynomialFeatureMultilinearBlock k u =
      ∑ ι : Fin (k.val+1) → Fin n, (∏ j, u j (ι j)) •
        EuclideanSpace.single (⟨k,ι⟩ : PolynomialFeatureIndex n N)
          (Real.sqrt ((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ))) := by
  simp [polynomialFeatureMultilinearBlock]
theorem inner_polynomialFeature_multilinearBlock {n N : ℕ} (k : Fin N)
    (z : Euclidean n) (u : Fin (k.val+1) → Euclidean n) :
    inner ℝ (polynomialFeature N z) (polynomialFeatureMultilinearBlock k u) =
      ((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ)) * ∏ j, inner ℝ z (u j) := by
  classical
  let c : ℝ := (2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hexp : (∏ j, inner ℝ z (u j)) =
      ∑ ι : Fin (k.val+1) → Fin n, ∏ j, u j (ι j) * z (ι j) := by
    change (∏ j, ∑ a : Fin n, u j a * z a) = _
    exact Fintype.prod_sum _
  rw [polynomialFeatureMultilinearBlock_apply, inner_sum, hexp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ι _
  simp only [inner_smul_right, EuclideanSpace.inner_single_right, RCLike.conj_to_real]
  change (∏ j, u j (ι j)) * (Real.sqrt c * (Real.sqrt c * ∏ j, z (ι j))) =
    c * ∏ j, u j (ι j) * z (ι j)
  rw [Finset.prod_mul_distrib]
  calc
    _ = (Real.sqrt c * Real.sqrt c) * ((∏ j, u j (ι j)) * ∏ j, z (ι j)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hc]
theorem polynomialFeatureMultilinearBlock_mem {n N : ℕ} (k : Fin N)
    (u : Fin (k.val+1) → Euclidean n) :
    polynomialFeatureMultilinearBlock k u ∈ polynomialFeatureBlock (n := n) k := by
  classical
  rw [polynomialFeatureMultilinearBlock_apply]
  apply Submodule.sum_mem
  intro ι _
  apply Submodule.smul_mem
  have hb : EuclideanSpace.single (⟨k,ι⟩ : PolynomialFeatureIndex n N) (1 : ℝ) ∈
      polynomialFeatureBlock (n := n) k := Submodule.subset_span ⟨ι,rfl⟩
  have hs := (polynomialFeatureBlock (n := n) k).smul_mem
    (Real.sqrt ((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ))) hb
  convert hs using 1
  ext a
  simp [PiLp.single_apply]
theorem weightedGrading_polynomialFeatureMultilinearBlock {n N : ℕ} (k : Fin N)
    (s : ℝ) (u : Fin (k.val+1) → Euclidean n) :
    weightedGrading polynomialFeatureProjection s (polynomialFeatureMultilinearBlock k u) =
      s ^ (k.val+1) • polynomialFeatureMultilinearBlock k u := by
  classical
  have hD := polynomialFeatureProjection_isOrthogonalGrading n N
  have hk : polynomialFeatureProjection k (polynomialFeatureMultilinearBlock k u) =
      polynomialFeatureMultilinearBlock k u :=
    Submodule.starProjection_eq_self_iff.mpr (polynomialFeatureMultilinearBlock_mem k u)
  simp only [weightedGrading,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rw [Finset.sum_eq_single k]
  · rw [hk]
  · intro j _ hj
    have hz := congrArg (fun T : PolynomialFeatureSpace n N →L[ℝ] PolynomialFeatureSpace n N =>
      T (polynomialFeatureMultilinearBlock k u)) (hD.2.2.1 j k hj)
    change polynomialFeatureProjection j
      (polynomialFeatureProjection k (polynomialFeatureMultilinearBlock k u)) = 0 at hz
    rw [hk] at hz
    rw [hz,smul_zero]
  · simp
noncomputable def symmetricPolynomialFeatureMultilinearBlock {n N : ℕ} (k : Fin N) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k.val+1) => Euclidean n)
      (PolynomialFeatureSpace n N) :=
  symmetrizeContinuousMultilinearMap (polynomialFeatureMultilinearBlock k)
noncomputable def polynomialFeatureMomentRecovery {n N : ℕ} (k : Fin N) :
    (PolynomialFeatureSpace n N →L[ℝ] ℝ) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin (k.val+1) => Euclidean n) ℝ :=
  (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin (k.val+1) => Euclidean n) (PolynomialFeatureSpace n N) ℝ).flip
      (symmetricPolynomialFeatureMultilinearBlock k)
theorem polynomialFeatureMomentRecovery_symmetric {n N : ℕ} (k : Fin N)
    (f : PolynomialFeatureSpace n N →L[ℝ] ℝ)
    (σ : Equiv.Perm (Fin (k.val+1))) (u : Fin (k.val+1) → Euclidean n) :
    polynomialFeatureMomentRecovery k f (u ∘ σ) = polynomialFeatureMomentRecovery k f u := by
  change f (symmetrizeContinuousMultilinearMap _ (u ∘ σ)) =
    f (symmetrizeContinuousMultilinearMap _ u)
  rw [symmetrizeContinuousMultilinearMap_apply_perm]
noncomputable def symmetricPolynomialFeatureMomentRecovery {n N : ℕ} (k : Fin N) :
    (PolynomialFeatureSpace n N →L[ℝ] ℝ) →L[ℝ]
      symmetricContinuousMultilinearSubmodule
        (ι := Fin (k.val+1)) (E := Euclidean n) (F := ℝ) :=
  (polynomialFeatureMomentRecovery k).codRestrict _
    (fun f => polynomialFeatureMomentRecovery_symmetric k f)
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
section Division
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {N : ℕ}
noncomputable def dividedGradingMap (D : Fin N → F →L[ℝ] F)
    (R : Fin N → E →L[ℝ] F) (s : ℝ) : E →L[ℝ] F :=
  ∑ i, ∑ j, if i.val ≤ j.val then
    s ^ (j.val - i.val) • (D i).comp (R j) else 0
theorem dividedGradingMap_row (D : Fin N → F →L[ℝ] F)
    (hD : IsOrthogonalGrading D) (R : Fin N → E →L[ℝ] F) (s : ℝ)
    (k : Fin N) (x : E) :
    D k (dividedGradingMap D R s x) =
      ∑ j, if k.val ≤ j.val then s ^ (j.val - k.val) • D k (R j x) else 0 := by
  classical
  simp only [dividedGradingMap, ContinuousLinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
      exact congrArg (fun T : F →L[ℝ] F => s ^ (j.val - k.val) • T (R j x)) (hD.2.1 k)
    · simp
  · intro i _ hik
    apply Finset.sum_eq_zero
    intro j _
    split_ifs
    · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
      have hz : D k (D i (R j x)) = 0 :=
        congrArg (fun T : F →L[ℝ] F => T (R j x)) (hD.2.2.1 k i (Ne.symm hik))
      rw [hz, smul_zero]
    · simp
  · simp
theorem weightedGrading_comp_dividedGradingMap (D : Fin N → F →L[ℝ] F)
    (hD : IsOrthogonalGrading D) (R : Fin N → E →L[ℝ] F)
    (hR : ∀ i j : Fin N, j.val < i.val → (D i).comp (R j) = 0) (s : ℝ) :
    (weightedGrading D s).comp (dividedGradingMap D R s) =
      ∑ j, s ^ (j.val+1) • R j := by
  classical
  ext x
  simp only [ContinuousLinearMap.comp_apply, weightedGrading,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    dividedGradingMap_row D hD, Finset.smul_sum]
  have hterm (i j : Fin N) :
      s ^ (i.val+1) • (if i.val ≤ j.val then
        s ^ (j.val-i.val) • D i (R j x) else 0) =
        s ^ (j.val+1) • D i (R j x) := by
    split_ifs with hij
    · rw [smul_smul, ← pow_add]
      congr 2
      omega
    · have hz : D i (R j x) = 0 :=
        congrArg (fun T : E →L[ℝ] F => T x) (hR i j (by omega))
      simp [hz]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.smul_sum]
  have hsum := congrArg (fun T : F →L[ℝ] F => T (R j x)) hD.2.2.2
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply] using
    congrArg (fun y : F => s ^ (j.val+1) • y) hsum
theorem dividedGradingMap_zero (D : Fin N → F →L[ℝ] F)
    (R : Fin N → E →L[ℝ] F) :
    dividedGradingMap D R 0 = ∑ i, (D i).comp (R i) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    by_cases hij : i.val ≤ j.val
    · have he : j.val - i.val ≠ 0 := by
        have hv : j.val ≠ i.val := Fin.val_ne_of_ne hji
        omega
      simp [hij, zero_pow he]
    · simp [hij]
  · simp
theorem analyticAt_dividedGradingMap (D : Fin N → F →L[ℝ] F)
    (R : Fin N → E →L[ℝ] F) (s : ℝ) :
    AnalyticAt ℝ (dividedGradingMap D R) s := by
  classical
  have hterm (i j : Fin N) : AnalyticAt ℝ
      (fun t : ℝ => if i.val ≤ j.val then
        t ^ (j.val-i.val) • (D i).comp (R j) else 0) s := by
    split_ifs
    · exact (analyticAt_id.pow _).smul analyticAt_const
    · exact analyticAt_const
  have hrow (i : Fin N) := Finset.analyticAt_sum Finset.univ (fun j _ => hterm i j)
  have h := Finset.analyticAt_sum Finset.univ (fun i _ => hrow i)
  convert h using 1
  ext t
  simp only [dividedGradingMap, Finset.sum_apply]
end Division
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem starProjection_comp_of_ge {U V : Submodule ℝ E} (h : U ≤ V) :
    V.starProjection.comp U.starProjection = U.starProjection := by
  ext x
  exact Submodule.starProjection_eq_self_iff.mpr
    (h (U.starProjection_apply_mem x))
noncomputable def nestedProjectionLayer (U : ℕ → Submodule ℝ E) (i : ℕ) : E →L[ℝ] E :=
  (U i).starProjection - (U (i+1)).starProjection
theorem nestedProjectionLayer_symmetric (U : ℕ → Submodule ℝ E) (i : ℕ) (x y : E) :
    inner ℝ (nestedProjectionLayer U i x) y = inner ℝ x (nestedProjectionLayer U i y) := by
  simp only [nestedProjectionLayer, ContinuousLinearMap.sub_apply, inner_sub_left,
    inner_sub_right, Submodule.inner_starProjection_left_eq_right]
theorem nestedProjectionLayer_mem (U : ℕ → Submodule ℝ E) (hU : Antitone U)
    (i : ℕ) (x : E) : nestedProjectionLayer U i x ∈ U i := by
  exact (U i).sub_mem ((U i).starProjection_apply_mem x)
    (hU (Nat.le_succ i) ((U (i+1)).starProjection_apply_mem x))
theorem nestedProjectionLayer_eq_zero_of_mem (U : ℕ → Submodule ℝ E) (hU : Antitone U)
    (i : ℕ) {x : E} (hx : x ∈ U (i+1)) : nestedProjectionLayer U i x = 0 := by
  simp only [nestedProjectionLayer, ContinuousLinearMap.sub_apply,
    Submodule.starProjection_eq_self_iff.mpr hx,
    Submodule.starProjection_eq_self_iff.mpr (hU (Nat.le_succ i) hx), sub_self]
theorem sub_nestedProjectionLayer_mem (U : ℕ → Submodule ℝ E) (i : ℕ)
    {x : E} (hx : x ∈ U i) : x - nestedProjectionLayer U i x ∈ U (i+1) := by
  simp only [nestedProjectionLayer, ContinuousLinearMap.sub_apply,
    Submodule.starProjection_eq_self_iff.mpr hx, sub_sub_cancel]
  exact (U (i+1)).starProjection_apply_mem x
theorem nestedProjectionLayer_idempotent (U : ℕ → Submodule ℝ E) (hU : Antitone U)
    (i : ℕ) : (nestedProjectionLayer U i).comp (nestedProjectionLayer U i) =
      nestedProjectionLayer U i := by
  have hsmall := Submodule.starProjection_comp_starProjection_of_le (hU (Nat.le_succ i))
  have hlarge := starProjection_comp_of_ge (hU (Nat.le_succ i))
  have hsmall' (x : E) : (U (i+1)).starProjection ((U i).starProjection x) =
      (U (i+1)).starProjection x := congrArg (fun T : E →L[ℝ] E => T x) hsmall
  have hlarge' (x : E) : (U i).starProjection ((U (i+1)).starProjection x) =
      (U (i+1)).starProjection x := congrArg (fun T : E →L[ℝ] E => T x) hlarge
  ext x
  simp only [nestedProjectionLayer, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, map_sub, hsmall', hlarge',
    Submodule.starProjection_eq_self_iff.mpr ((U i).starProjection_apply_mem x),
    Submodule.starProjection_eq_self_iff.mpr ((U (i+1)).starProjection_apply_mem x)]
  abel
theorem nestedProjectionLayer_comp_eq_zero (U : ℕ → Submodule ℝ E) (hU : Antitone U)
    {i j : ℕ} (hij : i ≠ j) :
    (nestedProjectionLayer U i).comp (nestedProjectionLayer U j) = 0 := by
  have hlt {a b : ℕ} (hab : a < b) :
      (nestedProjectionLayer U a).comp (nestedProjectionLayer U b) = 0 := by
    ext x
    apply nestedProjectionLayer_eq_zero_of_mem U hU a
    exact hU (Nat.succ_le_of_lt hab) (nestedProjectionLayer_mem U hU b x)
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hlt hij
  · ext x
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hz (z : E) : nestedProjectionLayer U j (nestedProjectionLayer U i z) = 0 :=
      congrArg (fun T : E →L[ℝ] E => T z) (hlt hji)
    change inner ℝ (nestedProjectionLayer U i (nestedProjectionLayer U j x))
      (nestedProjectionLayer U i (nestedProjectionLayer U j x)) = 0
    rw [nestedProjectionLayer_symmetric,
      nestedProjectionLayer_symmetric U j, hz, inner_zero_right]
theorem sum_nestedProjectionLayer (U : ℕ → Submodule ℝ E) (N : ℕ) :
    ∑ i ∈ Finset.range N, nestedProjectionLayer U i =
      (U 0).starProjection - (U N).starProjection := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, nestedProjectionLayer]
    abel
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def kernelGradingFlag {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (i : ℕ) : Submodule ℝ V where
  carrier := {x | ∀ j : Fin N, j.val < i → P j (x : E) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j hj
    simp only [Submodule.coe_add, map_add, hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro c x hx j hj
    simp only [Submodule.coe_smul, map_smul, hx j hj, smul_zero]
theorem mem_kernelGradingFlag {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (i : ℕ) (x : V) :
    x ∈ kernelGradingFlag P V i ↔ ∀ j : Fin N, j.val < i → P j (x : E) = 0 := Iff.rfl
theorem kernelGradingFlag_antitone {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) : Antitone (kernelGradingFlag P V) := by
  intro i j hij x hx k hk
  exact hx k (lt_of_lt_of_le hk hij)
theorem kernelGradingFlag_zero {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) : kernelGradingFlag P V 0 = ⊤ := by
  ext x
  simp [mem_kernelGradingFlag]
theorem kernelGradingFlag_end {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) : kernelGradingFlag P V N = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hz := congrArg (fun T : E →L[ℝ] E => T (x : E)) hP.2.2.2
  have hzero (i : Fin N) : P i (x : E) = 0 := hx i i.isLt
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply,
    hzero, Finset.sum_const_zero] at hz
  exact Subtype.ext hz.symm
noncomputable def flagProjectionLayer {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (i : Fin N) : V →L[ℝ] V :=
  nestedProjectionLayer (kernelGradingFlag P V) i.val
theorem flagProjectionLayer_isOrthogonalGrading {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) :
    IsOrthogonalGrading (flagProjectionLayer P V) := by
  refine ⟨fun i => nestedProjectionLayer_symmetric _ _,
    fun i => nestedProjectionLayer_idempotent _ (kernelGradingFlag_antitone P V) _,
    fun i j hij => nestedProjectionLayer_comp_eq_zero _
      (kernelGradingFlag_antitone P V) (Fin.val_ne_of_ne hij), ?_⟩
  change (∑ i : Fin N, nestedProjectionLayer (kernelGradingFlag P V) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (nestedProjectionLayer (kernelGradingFlag P V)) N,
    sum_nestedProjectionLayer, kernelGradingFlag_zero,
    kernelGradingFlag_end P hP V, Submodule.starProjection_top, Submodule.starProjection_bot,
    sub_zero]
noncomputable def compressedGradingPiece {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (i : Fin N) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp ((P i).comp V.subtypeL)
theorem flagProjectionLayer_compressed_inner {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) (i : Fin N) (x : V)
    (hx : x ∈ kernelGradingFlag P V i.val) :
    inner ℝ (flagProjectionLayer P V i (compressedGradingPiece P V i x)) x =
      ‖P i (x : E)‖ ^ 2 := by
  have hdiff := sub_nestedProjectionLayer_mem (kernelGradingFlag P V) i.val hx
  have hz : P i ((x - flagProjectionLayer P V i x : V) : E) = 0 :=
    hdiff i (Nat.lt_succ_self i.val)
  have hpi : P i ((flagProjectionLayer P V i x : V) : E) = P i (x : E) := by
    exact (sub_eq_zero.mp (by simpa only [Submodule.coe_sub, map_sub] using hz)).symm
  rw [flagProjectionLayer, nestedProjectionLayer_symmetric]
  change inner ℝ (V.orthogonalProjectionOnto (P i (x : E)))
    (flagProjectionLayer P V i x) = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hidem : P i (P i (x : E)) = P i (x : E) :=
    congrArg (fun T : E →L[ℝ] E => T (x : E)) (hP.2.1 i)
  calc
    _ = inner ℝ (P i (P i (x : E))) ((flagProjectionLayer P V i x : V) : E) := by rw [hidem]
    _ = inner ℝ (P i (x : E)) (P i ((flagProjectionLayer P V i x : V) : E)) := hP.1 _ _ _
    _ = _ := by rw [hpi, real_inner_self_eq_norm_sq]
noncomputable def dividedGradingConstant {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) : V →L[ℝ] V :=
  ∑ i, (flagProjectionLayer P V i).comp (compressedGradingPiece P V i)
theorem flagProjectionLayer_dividedGradingConstant {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) (i : Fin N) (x : V) :
    flagProjectionLayer P V i (dividedGradingConstant P V x) =
      flagProjectionLayer P V i (compressedGradingPiece P V i x) := by
  classical
  have hD := flagProjectionLayer_isOrthogonalGrading P hP V
  simp only [dividedGradingConstant, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · exact congrArg (fun T : V →L[ℝ] V => T (compressedGradingPiece P V i x)) (hD.2.1 i)
  · intro j _ hji
    exact congrArg (fun T : V →L[ℝ] V => T (compressedGradingPiece P V j x))
      (hD.2.2.1 i j (Ne.symm hji))
  · simp
theorem dividedGradingConstant_injective {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) :
    Function.Injective (dividedGradingConstant P V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hflag : ∀ i : ℕ, i ≤ N → x ∈ kernelGradingFlag P V i := by
    intro i
    induction i with
    | zero => intro _; rw [kernelGradingFlag_zero]; trivial
    | succ i ih =>
      intro hi
      have hxi := ih (by omega)
      let j : Fin N := ⟨i, by omega⟩
      have hz : flagProjectionLayer P V j (compressedGradingPiece P V j x) = 0 := by
        rw [← flagProjectionLayer_dividedGradingConstant P hP V j x, hx, map_zero]
      have hnorm := flagProjectionLayer_compressed_inner P hP V j x hxi
      rw [hz, inner_zero_left] at hnorm
      have hpj : P j (x : E) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (P j (x : E))])
      intro k hk
      by_cases hki : k.val < i
      · exact hxi k hki
      · have hkj : k = j := Fin.ext (by dsimp [j]; omega)
        simpa only [hkj] using hpj
  have hbottom := hflag N le_rfl
  rw [kernelGradingFlag_end P hP V] at hbottom
  exact hbottom
noncomputable def projectedGradingPiece {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (i : Fin N) : E →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp (P i)
theorem flagProjectionLayer_projectedGradingPiece_eq_zero {N : ℕ}
    (P : Fin N → E →L[ℝ] E) (hP : IsOrthogonalGrading P) (V : Submodule ℝ E)
    (i j : Fin N) (hji : j.val < i.val) :
    (flagProjectionLayer P V i).comp (projectedGradingPiece P V j) = 0 := by
  ext x
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change inner ℝ (flagProjectionLayer P V i (projectedGradingPiece P V j x))
    (flagProjectionLayer P V i (projectedGradingPiece P V j x)) = 0
  rw [flagProjectionLayer, nestedProjectionLayer_symmetric]
  change inner ℝ (V.orthogonalProjectionOnto (P j x))
    (flagProjectionLayer P V i (flagProjectionLayer P V i (projectedGradingPiece P V j x))) = 0
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hP.1]
  have hmem := nestedProjectionLayer_mem (kernelGradingFlag P V)
    (kernelGradingFlag_antitone P V) i.val
    (flagProjectionLayer P V i (projectedGradingPiece P V j x))
  have hz : P j ((flagProjectionLayer P V i (flagProjectionLayer P V i
      (projectedGradingPiece P V j x)) : V) : E) = 0 := hmem j hji
  rw [hz, inner_zero_right]
noncomputable def dividedFlagMap {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (s : ℝ) : E →L[ℝ] V :=
  dividedGradingMap (flagProjectionLayer P V) (projectedGradingPiece P V) s
noncomputable def dividedFlagOperator {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (s : ℝ) : V →L[ℝ] V :=
  (dividedFlagMap P V s).comp V.subtypeL
theorem dividedFlagOperator_zero {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) : dividedFlagOperator P V 0 = dividedGradingConstant P V := by
  ext x
  simp only [dividedFlagOperator, dividedFlagMap, dividedGradingMap_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, dividedGradingConstant]
  rfl
theorem weightedGrading_comp_dividedFlagMap {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) (s : ℝ) :
    (weightedGrading (flagProjectionLayer P V) s).comp (dividedFlagMap P V s) =
      V.orthogonalProjectionOnto.comp (weightedGrading P s) := by
  rw [dividedFlagMap, weightedGrading_comp_dividedGradingMap _
    (flagProjectionLayer_isOrthogonalGrading P hP V) _
    (flagProjectionLayer_projectedGradingPiece_eq_zero P hP V)]
  ext x
  simp only [weightedGrading, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, map_sum, map_smul, projectedGradingPiece]
theorem analyticAt_dividedFlagMap {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (s : ℝ) : AnalyticAt ℝ (dividedFlagMap P V) s :=
  analyticAt_dividedGradingMap _ _ _
theorem analyticAt_dividedFlagOperator {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (V : Submodule ℝ E) (s : ℝ) : AnalyticAt ℝ (dividedFlagOperator P V) s := by
  exact ((ContinuousLinearMap.compL ℝ V E V).analyticAt_bilinear _).comp₂
    (analyticAt_dividedFlagMap P V s) analyticAt_const
theorem isUnit_dividedFlagOperator_zero {N : ℕ} (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) :
    IsUnit (dividedFlagOperator P V 0) := by
  rw [dividedFlagOperator_zero, ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨dividedGradingConstant_injective P hP V,
    LinearMap.surjective_of_injective (f := (dividedGradingConstant P V).toLinearMap)
      (dividedGradingConstant_injective P hP V)⟩
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
theorem weightedGrading_inner_self (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (s : ℝ) (x : E) :
    inner ℝ (weightedGrading P s x) x =
      ∑ i, s ^ (i.val+1) * ‖P i x‖ ^ 2 := by
  simp only [weightedGrading, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  have hidem : P i (P i x) = P i x := congrArg (fun T : E →L[ℝ] E => T x) (hP.2.1 i)
  have hinner : inner ℝ (P i x) x = ‖P i x‖^2 := by
    calc
      _ = inner ℝ (P i (P i x)) x := by rw [hidem]
      _ = inner ℝ (P i x) (P i x) := hP.1 i (P i x) x
      _ = _ := real_inner_self_eq_norm_sq _
  rw [hinner]
theorem weightedGrading_inner_pos (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    0 < inner ℝ (weightedGrading P s x) x := by
  classical
  have hex : ∃ i, P i x ≠ 0 := by
    by_contra! h
    have hsum := congrArg (fun T : E →L[ℝ] E => T x) hP.2.2.2
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.id_apply, h,
      Finset.sum_const_zero] at hsum
    exact hx hsum.symm
  obtain ⟨i,hi⟩ := hex
  rw [weightedGrading_inner_self P hP]
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (pow_nonneg hs.le _) (sq_nonneg _)
  · exact ⟨i,Finset.mem_univ i,mul_pos (pow_pos hs _) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
theorem weightedGrading_injective (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) {s : ℝ} (hs : 0 < s) :
    Function.Injective (weightedGrading P s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  have h := weightedGrading_inner_pos P hP hs hne
  rw [hx, inner_zero_left] at h
  exact lt_irrefl _ h
theorem weightedGrading_inner_left_right (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (s : ℝ) (x y : E) :
    inner ℝ (weightedGrading P s x) y = inner ℝ x (weightedGrading P s y) := by
  simp only [weightedGrading, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hP.1]
theorem isCompl_weightedComplement (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) {s : ℝ} (hs : 0 < s) :
    IsCompl V (weightedComplement P V s) := by
  let B : LinearMap.BilinForm ℝ E := (innerₗ E).compl₂ (weightedGrading P s).toLinearMap
  have hB (x y : E) : B x y = inner ℝ x (weightedGrading P s y) := rfl
  have href : B.IsRefl := by
    intro x y hxy
    rw [hB] at hxy ⊢
    rw [← weightedGrading_inner_left_right P hP s x y, real_inner_comm] at hxy
    exact hxy
  have heq : B.orthogonal V = weightedComplement P V s := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    change (∀ y ∈ V, B y x = 0) ↔ weightedGrading P s x ∈ Vᗮ
    rw [Submodule.mem_orthogonal]
    simp only [hB]
  rw [← heq]
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint href).mpr
  rw [Submodule.disjoint_def]
  intro x hx horth
  by_contra hne
  have hz : B x x = 0 := horth x hx
  have hp := weightedGrading_inner_pos P hP hs hne
  rw [hB, ← weightedGrading_inner_left_right P hP s x x] at hz
  exact (ne_of_gt hp) hz
theorem isUnit_dividedFlagOperator_pos (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) {s : ℝ} (hs : 0 < s) :
    IsUnit (dividedFlagOperator P V s) := by
  have hinj : Function.Injective (dividedFlagOperator P V s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hfactor := congrArg (fun T : E →L[ℝ] V => T (x : E))
      (weightedGrading_comp_dividedFlagMap P hP V s)
    have hproj : V.orthogonalProjectionOnto (weightedGrading P s (x : E)) = 0 := by
      calc
        _ = weightedGrading (flagProjectionLayer P V) s (dividedFlagOperator P V s x) :=
          hfactor.symm
        _ = 0 := by rw [hx, map_zero]
    have hinner : inner ℝ (weightedGrading P s (x : E)) (x : E) = 0 := by
      rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x,
        hproj, inner_zero_left]
    have hx0 : (x : E) = 0 := by
      by_contra hne
      exact (ne_of_gt (weightedGrading_inner_pos P hP hs hne)) hinner
    exact Subtype.ext hx0
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.surjective_of_injective
      (f := (dividedFlagOperator P V s).toLinearMap) hinj⟩
theorem analyticAt_weightedProjection_zero (P : Fin N → E →L[ℝ] E)
    (hP : IsOrthogonalGrading P) (V : Submodule ℝ E) :
    ∃ Q : ℝ → E →L[ℝ] E, AnalyticAt ℝ Q 0 ∧
      ∀ s : ℝ, 0 < s → IsCompl V (weightedComplement P V s) ∧
        (∀ x, Q s x ∈ V) ∧ (∀ v ∈ V, Q s v = v) ∧
        (∀ w ∈ weightedComplement P V s, Q s w = 0) := by
  let Q : ℝ → E →L[ℝ] E := fun s => V.subtypeL.comp
    ((Ring.inverse (dividedFlagOperator P V s)).comp (dividedFlagMap P V s))
  have hInvAt : AnalyticAt ℝ (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V))
      (dividedFlagOperator P V 0) :=
    analyticOnNhd_inverse (𝕜 := ℝ) (A := V →L[ℝ] V) _
      (isUnit_dividedFlagOperator_zero P hP V)
  have hInv : AnalyticAt ℝ (fun s => Ring.inverse (dividedFlagOperator P V s)) 0 :=
    hInvAt.comp (analyticAt_dividedFlagOperator P V 0)
  have hQ : AnalyticAt ℝ Q 0 :=
    ((ContinuousLinearMap.compL ℝ E V E).analyticAt_bilinear _).comp₂ analyticAt_const
      (((ContinuousLinearMap.compL ℝ E V V).analyticAt_bilinear _).comp₂ hInv
        (analyticAt_dividedFlagMap P V 0))
  refine ⟨Q, hQ, ?_⟩
  intro s hs
  refine ⟨isCompl_weightedComplement P hP V hs, ?_, ?_, ?_⟩
  · intro x
    exact (Ring.inverse (dividedFlagOperator P V s) (dividedFlagMap P V s x)).property
  · intro v hv
    let v' : V := ⟨v,hv⟩
    have hinv := congrArg (fun T : V →L[ℝ] V => T v')
      (Ring.inverse_mul_cancel (dividedFlagOperator P V s)
        (isUnit_dividedFlagOperator_pos P hP V hs))
    exact congrArg (fun u : V => (u : E)) hinv
  · intro w hw
    have hproj : V.orthogonalProjectionOnto (weightedGrading P s w) = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hw
    have hfactor := congrArg (fun T : E →L[ℝ] V => T w)
      (weightedGrading_comp_dividedFlagMap P hP V s)
    have hmap : dividedFlagMap P V s w = 0 := by
      apply weightedGrading_injective (flagProjectionLayer P V)
        (flagProjectionLayer_isOrthogonalGrading P hP V) hs
      simpa only [ContinuousLinearMap.comp_apply, hproj, map_zero] using hfactor
    simp only [Q, ContinuousLinearMap.comp_apply, hmap, map_zero]
end Preiss
end
section
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
section Approximation
open Filter Set
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem functional_comp_projection_eq_self (V W : Submodule ℝ E) (hc : IsCompl V W)
    (Q : E →L[ℝ] E) (hfix : ∀ v ∈ V, Q v = v) (hkill : ∀ w ∈ W, Q w = 0)
    (f : E →L[ℝ] F) (hf : ∀ w ∈ W, f w = 0) : f.comp Q = f := by
  ext x
  obtain ⟨v,w,hvw,_⟩ := Submodule.existsUnique_add_of_isCompl hc x
  change f (Q x) = f x
  rw [← hvw, map_add Q, hfix v v.property, hkill w w.property, add_zero,
    map_add f, hf w w.property, add_zero]
theorem exists_analyticApproximation_of_weightedComplement
    (P : Fin N → E →L[ℝ] E) (hP : IsOrthogonalGrading P) (V : Submodule ℝ E)
    (f g : ℝ → E →L[ℝ] F) (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (r : ℝ → ℝ)
    (hvanish : ∀ s : ℝ, 0 < s → ∀ w ∈ weightedComplement P V s, f s w = 0)
    (herr : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
      (fun s => (f s - g s).comp V.subtypeL) r) :
    ∃ a : ℝ → E →L[ℝ] F, AnalyticAt ℝ a 0 ∧ a 0 = 0 ∧
      Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0)) (fun s => f s - a s) r := by
  obtain ⟨Q,hQa,hQ⟩ := analyticAt_weightedProjection_zero P hP V
  let S : ℝ → E →L[ℝ] V := fun s => V.orthogonalProjectionOnto.comp (Q s)
  let a : ℝ → E →L[ℝ] F := fun s => (g s).comp (Q s)
  have ha : AnalyticAt ℝ a 0 :=
    ((ContinuousLinearMap.compL ℝ E E F).analyticAt_bilinear _).comp₂ hg hQa
  have hSa : AnalyticAt ℝ S 0 :=
    ((ContinuousLinearMap.compL ℝ E E V).analyticAt_bilinear _).comp₂ analyticAt_const hQa
  have hSb : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0)) S (fun _ => (1 : ℝ)) :=
    (hSa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  let A : ℝ → V →L[ℝ] F := fun s => (f s - g s).comp V.subtypeL
  have hnormcomp : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
      (fun s => (A s).comp (S s)) (fun s => ‖A s‖ * ‖S s‖) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with s
    calc
      ‖(A s).comp (S s)‖ ≤ ‖A s‖ * ‖S s‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = 1 * ‖‖A s‖ * ‖S s‖‖ := by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg (A s)) (norm_nonneg (S s)))]
  have hprod : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
      (fun s => ‖A s‖ * ‖S s‖) r := by
    have hAn : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0)) (fun s => ‖A s‖) r :=
      Asymptotics.IsBigO.norm_left (f' := A) (g := r) herr
    have hSn : Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0)) (fun s => ‖S s‖)
        (fun _ => (1 : ℝ)) := Asymptotics.IsBigO.norm_left (f' := S) hSb
    simpa only [mul_one] using hAn.mul hSn
  have herror := hnormcomp.trans hprod
  have heq : (fun s => (A s).comp (S s)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun s => f s - a s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hc,hm,hfix,hkill⟩ := hQ s hs
    have hcomp := functional_comp_projection_eq_self V (weightedComplement P V s)
      hc (Q s) hfix hkill (f s) (hvanish s hs)
    ext x
    have hSx : ((S s x : V) : E) = Q s x :=
      Submodule.starProjection_eq_self_iff.mpr (hm x)
    change (f s - g s) ((S s x : V) : E) = (f s - (g s).comp (Q s)) x
    rw [hSx]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    have hfQ : f s (Q s x) = f s x := congrArg (fun T : E →L[ℝ] F => T x) hcomp
    rw [hfQ]
  refine ⟨a,ha,?_,herror.congr' heq (Filter.EventuallyEq.refl _ _)⟩
  ext x
  simp only [a,hg0,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply]
end Approximation
end Preiss
end
section
open Filter Asymptotics
namespace Preiss
variable {α E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G]
theorem isBigO_continuousLinearMap_iff_forall_apply (l : Filter α)
    (T : α → E →L[ℝ] F) (g : α → G) :
    IsBigO l T g ↔ ∀ v : E, IsBigO l (fun t => T t v) g := by
  classical
  constructor
  · intro h v
    simpa only [ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℝ F v).isBigO_comp T l).trans h
  · intro h
    let b := Module.finBasis ℝ E
    let U : α → Fin (Module.finrank ℝ E) → F := fun t i => T t (b i)
    have hU : IsBigO l U g := isBigO_pi.mpr (fun i => h (b i))
    have hT : IsBigO l T U := by
      apply IsBigO.of_bound (Fintype.card (Fin (Module.finrank ℝ E)) •
        ‖b.equivFunL.toContinuousLinearMap‖)
      apply Filter.Eventually.of_forall
      intro t
      exact b.opNorm_le (norm_nonneg (U t)) (fun i => norm_le_pi_norm (U t) i)
    exact hT.trans hU
theorem isBigO_restrict_span_of_forall_mem (l : Filter α)
    (T : α → E →L[ℝ] F) (g : α → G) (S : Set E)
    (h : ∀ v ∈ S, IsBigO l (fun t => T t v) g) :
    IsBigO l (fun t => (T t).comp (Submodule.span ℝ S).subtypeL) g := by
  apply (isBigO_continuousLinearMap_iff_forall_apply _ _ _).mpr
  intro v
  change IsBigO l (fun t => T t (v : E)) g
  refine Submodule.span_induction (p := fun x _ => IsBigO l (fun t => T t x) g)
    (fun x hx => h x hx) ?_ ?_ ?_ v.property
  · simpa only [map_zero] using (isBigO_zero g l : IsBigO l (fun _ : α => (0 : F)) g)
  · intro x y hx hy hX hY
    simpa only [map_add] using hX.add hY
  · intro a x hx hX
    have H := ((a • ContinuousLinearMap.id ℝ F).isBigO_comp (fun t => T t x) l).trans hX
    simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul] using H
end Preiss
end
section
open MeasureTheory
namespace Preiss
theorem integral_apply_eq_zero_of_ae {Ω H F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Ω) (A : Ω → H →L[ℝ] F) (u : H)
    (hz : ∀ᵐ z ∂μ, A z u = 0) : (∫ z, A z ∂μ) u = 0 := by
  by_cases hi : Integrable A μ
  · rw [ContinuousLinearMap.integral_apply hi]
    exact integral_eq_zero_of_ae hz
  · rw [integral_undef hi]
    simp
end Preiss
end
section
open MeasureTheory
open scoped BigOperators
namespace Preiss
theorem integrable_gaussian_polynomialFeature {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (N : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • polynomialFeature N z) μ := by
  apply integrable_piLp_iff.mpr
  intro i
  let P : MvPolynomial (Fin n) ℝ := ∏ a : Fin (i.1.val+1), MvPolynomial.X (i.2 a)
  have hP (z : Euclidean n) : MvPolynomial.eval (fun j => z j) P = ∏ a, z (i.2 a) := by
    simp [P]
  have hint : Integrable (fun z : Euclidean n => (∏ a, z (i.2 a)) *
      Real.exp (-s * ‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul, hP] using
      integrable_norm_pow_mul_polynomial_mul_gaussian μ C p hgrowth.1 hgrowth.2.2 P 0 s hs
  change Integrable (fun z : Euclidean n => Real.exp (-s * ‖z‖ ^ 2) *
    (Real.sqrt ((2 : ℝ) ^ (i.1.val+1) / ((i.1.val+1).factorial : ℝ)) *
      ∏ a, z (i.2 a))) μ
  convert hint.const_mul (Real.sqrt ((2 : ℝ) ^ (i.1.val+1) / ((i.1.val+1).factorial : ℝ))) using 1
  funext z
  ring
theorem integrable_featureMomentKernel_of_growth {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (N : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) •
      (innerSL ℝ (polynomialFeature N z)).comp
        (weightedGrading polynomialFeatureProjection s)) μ := by
  let A := weightedGrading (polynomialFeatureProjection (n := n) (N := N)) s
  let T : (PolynomialFeatureSpace n N →L[ℝ] ℝ) →L[ℝ]
      (PolynomialFeatureSpace n N →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (PolynomialFeatureSpace n N) (PolynomialFeatureSpace n N) ℝ).flip A
  have h := T.integrable_comp ((innerSL ℝ).integrable_comp
    (integrable_gaussian_polynomialFeature μ C p hgrowth N s hs))
  convert! h using 1
  funext z
  ext u
  simp [T, A, inner_smul_left]
end Preiss
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Preiss
variable {n m q : ℕ}
noncomputable def supportFeatureSpan (μ : Measure (Euclidean n)) (N : ℕ) :
    Submodule ℝ (PolynomialFeatureSpace n N) :=
  Submodule.span ℝ (polynomialFeature N '' μ.support)
noncomputable def featureMoment (μ : Measure (Euclidean n)) (N : ℕ) (s : ℝ) :
    PolynomialFeatureSpace n N →L[ℝ] ℝ :=
  (gaussianMass μ s)⁻¹ • ∫ z,
    Real.exp (-s * ‖z‖ ^ 2) •
      (innerSL ℝ (polynomialFeature N z)).comp
        (weightedGrading polynomialFeatureProjection s) ∂μ
theorem featureMoment_apply_feature_of_growth {n : ℕ}
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (N : ℕ) (s : ℝ) (hs : 0 < s) (x : Euclidean n) :
    featureMoment μ N s (polynomialFeature N x) =
      ∑ k ∈ Finset.range N, gaussianMomentForm μ (k + 1) s (fun _ => x) := by
  have hK (k : ℕ) : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z) μ :=
    integrable_gaussianMomentKernel_of_integrable_norm μ k s
      (integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2 k s hs)
  have hI (k : Fin N) : Integrable (fun z => (inner ℝ z x) ^ (k.val+1) *
      Real.exp (-s * ‖z‖ ^ 2)) μ := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k.val+1) => Euclidean n) ℝ
      (fun _ => x)).integrable_comp (hK (k.val+1))
    simpa only [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply,
      momentKernel_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_comm] using h
  have hJ (k : Fin N) : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) *
      ((s ^ (k.val+1) * ((2 : ℝ) ^ (k.val+1) / ((k.val+1).factorial : ℝ))) *
        (inner ℝ z x) ^ (k.val+1))) μ := by
    convert (hI k).const_mul (s ^ (k.val+1) *
      ((2 : ℝ) ^ (k.val+1) / ((k.val+1).factorial : ℝ))) using 1
    funext z
    ring
  rw [featureMoment, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.integral_apply (integrable_featureMomentKernel_of_growth μ C p hgrowth N s hs)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]
  simp_rw [polynomialFeature_weighted_inner, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => hJ k), Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [gaussianMomentForm_apply μ (k.val+1) s (hK (k.val+1))]
  have heq : (∫ z, Real.exp (-s * ‖z‖ ^ 2) *
      ((s ^ (k.val+1) * ((2 : ℝ) ^ (k.val+1) / ((k.val+1).factorial : ℝ))) *
        (inner ℝ z x) ^ (k.val+1)) ∂μ) =
      (s ^ (k.val+1) * ((2 : ℝ) ^ (k.val+1) / ((k.val+1).factorial : ℝ))) *
        ∫ z, (inner ℝ z x) ^ (k.val+1) * Real.exp (-s * ‖z‖ ^ 2) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [heq]
  simp only [gaussianMoment, gaussianMass, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow]
  ring
theorem featureMoment_apply_feature (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (N : ℕ)
    (s : ℝ) (hs : 0 < s) (x : Euclidean n) :
    featureMoment μ N s (polynomialFeature N x) =
      ∑ k ∈ Finset.range N, gaussianMomentForm μ (k + 1) s (fun _ => x) := by
  exact featureMoment_apply_feature_of_growth μ 1 (m : ℝ)
    (IsUnitUniform.hasPolynomialGrowthBound μ hμ) N s hs x
theorem featureMoment_eq_zero_of_mem_weightedComplement {n : ℕ}
    (μ : Measure (Euclidean n)) (N : ℕ) (s : ℝ)
    (u : PolynomialFeatureSpace n N)
    (hu : u ∈ weightedComplement polynomialFeatureProjection (supportFeatureSpan μ N) s) :
    featureMoment μ N s u = 0 := by
  let F := fun z : Euclidean n => Real.exp (-s * ‖z‖ ^ 2) •
    (innerSL ℝ (polynomialFeature N z)).comp (weightedGrading polynomialFeatureProjection s)
  have hz : (∫ z, F z ∂μ) u = 0 := by
    apply integral_apply_eq_zero_of_ae
    filter_upwards [μ.support_mem_ae] with z hz
    have hmem : polynomialFeature N z ∈ supportFeatureSpan μ N :=
      Submodule.subset_span ⟨z,hz,rfl⟩
    have horth : weightedGrading polynomialFeatureProjection s u ∈
        (supportFeatureSpan μ N)ᗮ := hu
    have hinner := Submodule.inner_right_of_mem_orthogonal hmem horth
    simp only [F, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, hinner, smul_zero]
  change ((gaussianMass μ s)⁻¹ • ∫ z, F z ∂μ) u = 0
  rw [ContinuousLinearMap.smul_apply, hz, smul_zero]
theorem featureMoment_operator_remainder
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (q : ℕ) (hq : 0 < q)
    (L : Fin q → PolynomialFeatureSpace n (2*q) →L[ℝ] ℝ)
    (hL : ∀ j x, L j (polynomialFeature (2*q) x) = ‖x‖^(2*(j.val+1))) :
    Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
      (fun s : ℝ => (featureMoment μ (2*q) s -
        ∑ j : Fin q,(s^(j.val+1)/((j.val+1).factorial : ℝ)) • L j).comp
          (supportFeatureSpan μ (2*q)).subtypeL)
      (fun s : ℝ => s^((q : ℝ)+1/2)) := by
  let T (s : ℝ) : PolynomialFeatureSpace n (2*q) →L[ℝ] ℝ :=
    featureMoment μ (2*q) s - ∑ j : Fin q,(s^(j.val+1)/((j.val+1).factorial : ℝ)) • L j
  change Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
    (fun s => (T s).comp (Submodule.span ℝ (polynomialFeature (2*q) '' μ.support)).subtypeL)
    (fun s : ℝ => s^((q : ℝ)+1/2))
  apply isBigO_restrict_span_of_forall_mem
  rintro v ⟨x,hx,rfl⟩
  obtain ⟨C,hC,hbound⟩ := gaussianMoment_taylor_remainder (n := n) hm q hq
  apply Asymptotics.IsBigO.of_bound (C*(‖x‖^2)^((q : ℝ)+1/2))
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpoly : (∑ j : Fin q,(s^(j.val+1)/((j.val+1).factorial : ℝ))*‖x‖^(2*(j.val+1))) =
      ∑ j ∈ Finset.range q,s^(j+1)*‖x‖^(2*(j+1))/((j+1).factorial : ℝ) := by
    calc
      _ = ∑ j : Fin q,s^(j.val+1)*‖x‖^(2*(j.val+1))/((j.val+1).factorial : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := Fin.sum_univ_eq_sum_range
        (fun j : ℕ => s^(j+1)*‖x‖^(2*(j+1))/((j+1).factorial : ℝ)) q
  have heval : T s (polynomialFeature (2*q) x) =
      (∑ k ∈ Finset.range (2*q),gaussianMomentForm μ (k+1) s (fun _ => x)) -
        ∑ j ∈ Finset.range q,s^(j+1)*‖x‖^(2*(j+1))/((j+1).factorial : ℝ) := by
    simp only [T,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul,hL]
    rw [hpoly,featureMoment_apply_feature μ hm hμ (2*q) s hs]
  rw [heval]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  have H := hbound μ hμ x hx s hs
  rw [Real.mul_rpow hs.le (sq_nonneg ‖x‖)] at H
  exact H.trans_eq (by ring)
theorem exists_featureMoment_analytic_approximation
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (q : ℕ) (hq : 0 < q) :
    ∃ a : ℝ → PolynomialFeatureSpace n (2*q) →L[ℝ] ℝ,
      AnalyticAt ℝ a 0 ∧ a 0 = 0 ∧
      Asymptotics.IsBigO (nhdsWithin 0 (Ioi 0))
        (fun s => featureMoment μ (2*q) s - a s)
        (fun s : ℝ => s^((q : ℝ)+1/2)) := by
  obtain ⟨L,hL⟩ := exists_normPolynomial_feature_functionals n q
  let g : ℝ → PolynomialFeatureSpace n (2*q) →L[ℝ] ℝ :=
    fun s => ∑ j : Fin q,(s^(j.val+1)/((j.val+1).factorial : ℝ)) • L j
  have hg : AnalyticAt ℝ g 0 := by
    have hj (j : Fin q) : AnalyticAt ℝ
        (fun s : ℝ => (s^(j.val+1)/((j.val+1).factorial : ℝ)) • L j) 0 :=
      ((analyticAt_id.pow _).div_const).smul analyticAt_const
    have h := Finset.analyticAt_sum Finset.univ (fun j _ => hj j)
    convert h using 1
    ext s
    simp only [g,Finset.sum_apply]
  have hg0 : g 0 = 0 := by simp [g]
  exact exists_analyticApproximation_of_weightedComplement
    polynomialFeatureProjection (polynomialFeatureProjection_isOrthogonalGrading n (2*q))
    (supportFeatureSpan μ (2*q)) (featureMoment μ (2*q)) g hg hg0
    (fun s : ℝ => s^((q : ℝ)+1/2))
    (fun s _ w hw => featureMoment_eq_zero_of_mem_weightedComplement μ (2*q) s w hw)
    (featureMoment_operator_remainder μ hm hμ q hq L hL)
variable {N : ℕ}
theorem featureMoment_comp_multilinearBlock_of_growth
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (k : Fin N) (s : ℝ) (hs : 0 < s) :
    (featureMoment μ N s).compContinuousMultilinearMap (polynomialFeatureMultilinearBlock k) =
      gaussianMomentForm μ (k.val+1) s := by
  have hK : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel (k.val+1) z) μ :=
    integrable_gaussianMomentKernel_of_integrable_norm μ (k.val+1) s
      (integrable_norm_pow_mul_gaussian_of_ball_bound μ C p hgrowth.1 hgrowth.2.2
        (k.val+1) s hs)
  ext u
  change featureMoment μ N s (polynomialFeatureMultilinearBlock k u) =
    gaussianMomentForm μ (k.val+1) s u
  rw [featureMoment,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.integral_apply (integrable_featureMomentKernel_of_growth μ C p hgrowth N s hs),
    gaussianMomentForm,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.integral_apply hK]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,weightedGrading_polynomialFeatureMultilinearBlock,
    inner_smul_right,inner_polynomialFeature_multilinearBlock,
    ContinuousMultilinearMap.smul_apply,momentKernel_apply,smul_eq_mul]
  have hi : (∫ z, Real.exp (-s * ‖z‖^2) *
      (s^(k.val+1) * (((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ)) *
        ∏ j,inner ℝ z (u j))) ∂μ) =
      (s^(k.val+1) * ((2 : ℝ)^(k.val+1)/((k.val+1).factorial : ℝ))) *
        ∫ z,Real.exp (-s * ‖z‖^2) * ∏ j,inner ℝ z (u j) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  rw [hi,mul_pow]
  ring
theorem polynomialFeatureMomentRecovery_featureMoment_of_growth
    (μ : Measure (Euclidean n)) (C p : ℝ) (hgrowth : HasPolynomialGrowthBound μ C p)
    (k : Fin N) (s : ℝ) (hs : 0 < s) :
    polynomialFeatureMomentRecovery k (featureMoment μ N s) =
      gaussianMomentForm μ (k.val+1) s := by
  change (featureMoment μ N s).compContinuousMultilinearMap
    (symmetrizeContinuousMultilinearMap (polynomialFeatureMultilinearBlock k)) = _
  rw [comp_symmetrizeContinuousMultilinearMap,
    featureMoment_comp_multilinearBlock_of_growth μ C p hgrowth k s hs]
  exact symmetrizeContinuousMultilinearMap_eq_self _
    (gaussianMomentForm_permute μ (k.val+1) s)
end Preiss
end
section
open Filter Asymptotics
open scoped Topology
namespace Preiss
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_taylor_jets_of_analyticAt_zero (f : ℝ → F) (hf : AnalyticAt ℝ f 0) :
    ∃ A : ℕ → F, A 0 = f 0 ∧ ∀ q : ℕ,
      IsLittleO (𝓝 (0 : ℝ))
        (fun s => f s - ∑ i ∈ Finset.range (q + 1), s ^ i • A i)
        (fun s : ℝ => s ^ q) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨fun i => p i (fun _ => 1), hp.coeff_zero _, ?_⟩
  intro q
  have heval (i : ℕ) (s : ℝ) : p i (fun _ => s) = s ^ i • p i (fun _ => 1) := by
    simpa using (p i).map_smul_univ (fun _ => s) (fun _ => (1 : ℝ))
  have hsum (s : ℝ) : p.partialSum (q + 1) s =
      ∑ i ∈ Finset.range (q + 1), s ^ i • p i (fun _ => 1) := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_congr rfl
    intro i _
    exact heval i s
  have ht := (hp.isBigO_sub_partialSum_pow (q + 1)).trans_isLittleO
    (isLittleO_norm_pow_norm_pow (E' := ℝ) (Nat.lt_succ_self q))
  have ht' : IsLittleO (𝓝 (0 : ℝ))
      (fun s => f s - ∑ i ∈ Finset.range (q + 1), s ^ i • p i (fun _ => 1))
      (fun s : ℝ => ‖s ^ q‖) := by
    simpa only [zero_add, hsum, norm_pow] using ht
  exact isLittleO_norm_right.mp ht'
theorem exists_positive_taylor_jets_of_analyticAt_zero (f : ℝ → F)
    (hf : AnalyticAt ℝ f 0) (hzero : f 0 = 0) :
    ∃ A : ℕ → F, ∀ q : ℕ,
      IsLittleO (𝓝 (0 : ℝ))
        (fun s => f s - ∑ i ∈ Finset.range q, s ^ (i + 1) • A (i + 1))
        (fun s : ℝ => s ^ q) := by
  obtain ⟨A, hA, hjet⟩ := exists_taylor_jets_of_analyticAt_zero f hf
  refine ⟨A, fun q => ?_⟩
  have ht := hjet q
  simpa only [Finset.sum_range_succ', hA, hzero, smul_zero, add_zero] using ht
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
variable {n m : ℕ}
theorem exists_gaussianMoment_finite_jets
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (d q : ℕ) (hq : 0 < q) :
    ∃ A : ℕ → SymmetricMomentForm n (d+1), ∀ j : ℕ, 0 < j → j ≤ q →
      IsLittleO (𝓝[>] (0 : ℝ))
        (fun s => symmetricGaussianMomentForm μ (d+1) s -
          ∑ i ∈ Finset.range j,s^(i+1) • A (i+1))
        (fun s : ℝ => s^j) := by
  let Q := d+q+1
  have hQ : 0 < Q := by dsimp [Q]; omega
  let k : Fin (2*Q) := ⟨d,by dsimp [Q]; omega⟩
  let R : (PolynomialFeatureSpace n (2*Q) →L[ℝ] ℝ) →L[ℝ]
      SymmetricMomentForm n (d+1) := symmetricPolynomialFeatureMomentRecovery (n := n) k
  obtain ⟨a,ha,ha0,herror⟩ := exists_featureMoment_analytic_approximation μ hm hμ Q hQ
  have hRa : AnalyticAt ℝ (fun s => R (a s)) 0 :=
    by
      have hl : AnalyticAt ℝ (fun x => R x) (a 0) := by
        exact ContinuousLinearMap.analyticAt (𝕜 := ℝ)
          (E := PolynomialFeatureSpace n (2*Q) →L[ℝ] ℝ)
          (F := SymmetricMomentForm n (d+1)) (by exact R) (a 0)
      exact hl.comp ha
  have hRa0 : R (a 0) = 0 := by rw [ha0,map_zero]
  obtain ⟨A,hA⟩ := exists_positive_taylor_jets_of_analyticAt_zero _ hRa hRa0
  have hrecover (s : ℝ) (hs : 0 < s) :
      R (featureMoment μ (2*Q) s) = symmetricGaussianMomentForm μ (d+1) s := by
    apply Subtype.ext
    exact polynomialFeatureMomentRecovery_featureMoment_of_growth μ 1 (m : ℝ)
      (IsUnitUniform.hasPolynomialGrowthBound μ hμ) k s hs
  have hRerror : IsBigO (𝓝[>] (0 : ℝ))
      (fun s => symmetricGaussianMomentForm μ (d+1) s - R (a s))
      (fun s : ℝ => s^((Q : ℝ)+1/2)) := by
    have h := (ContinuousLinearMap.isBigO_comp (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (F := PolynomialFeatureSpace n (2*Q) →L[ℝ] ℝ)
      (G := SymmetricMomentForm n (d+1)) R
      (fun s => featureMoment μ (2*Q) s - a s) (𝓝[>] (0 : ℝ))).trans herror
    apply h.congr' _ (Filter.EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [map_sub,hrecover s hs]
  refine ⟨A,?_⟩
  intro j hj hjq
  have hremainder : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => symmetricGaussianMomentForm μ (d+1) s - R (a s))
      (fun s : ℝ => s^j) := by
    apply hRerror.trans_isLittleO
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_nhdsGT_zero (a := (Q : ℝ)+1/2) (b := (j : ℝ)) (by
        have hnat : j ≤ Q := by dsimp [Q]; omega
        have hreal : (j : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hnat
        linarith))
  have hjet := (hA j).mono (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
  convert hremainder.add hjet using 1 <;> first | rfl | (funext s; abel)
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace Preiss
variable {n m : ℕ}
theorem gaussianMoment_isBigO_rpow (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (k : ℕ) (hk : 0 < k) :
    IsBigO (𝓝[>] (0 : ℝ)) (gaussianMomentForm μ k) (fun s : ℝ => s ^ ((k : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := norm_gaussianMomentForm_le (n := n) hm
  apply IsBigO.of_bound (C * 2 ^ k * (k : ℝ) ^ ((k : ℝ) / 2) / (k.factorial : ℝ))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt (show 0 < s from hs)) _)]
  convert hbound μ hμ k hk s hs using 1 <;> ring
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
namespace Preiss
variable {n m : ℕ}
theorem exists_gaussianMoment_taylor_coefficients (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) :
    ∃ B : MomentCoefficientFamily n, IsMomentExpansion μ B := by
  classical
  have hex (d : ℕ) := exists_coherent_taylor_coefficients_of_finite_jets
    (symmetricGaussianMomentForm μ (d+1))
    (exists_gaussianMoment_finite_jets μ hm hμ d)
  choose A hA using hex
  let B : MomentCoefficientFamily n := fun k j => match k with
    | 0 => 0
    | d+1 => (j.factorial : ℝ) • (A d j : MomentForm n (d+1))
  refine ⟨B,?_,?_⟩
  · intro k j σ u
    cases k with
    | zero => simp [B]
    | succ d =>
      change ((j.factorial : ℝ) • (A d j : MomentForm n (d+1))) (u ∘ σ) =
        ((j.factorial : ℝ) • (A d j : MomentForm n (d+1))) u
      simp only [ContinuousMultilinearMap.smul_apply]
      rw [(A d j).property σ u]
  · intro k hk q hq
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let S := symmetricContinuousMultilinearSubmodule
      (ι := Fin (d+1)) (E := Euclidean n) (F := ℝ)
    have h := (ContinuousLinearMap.isBigO_comp (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (F := SymmetricMomentForm n (d+1)) (G := MomentForm n (d+1)) S.subtypeL
      (fun s => symmetricGaussianMomentForm μ (d+1) s -
        ∑ i ∈ Finset.range q,s^(i+1) • A d (i+1)) (𝓝[>] (0 : ℝ))).trans_isLittleO (hA d q hq)
    have hplain : IsLittleO (𝓝[>] (0 : ℝ))
        (fun s => gaussianMomentForm μ (d+1) s -
          ∑ i ∈ Finset.range q,s^(i+1) • (A d (i+1) : MomentForm n (d+1)))
        (fun s : ℝ => s^q) := by
      simpa only [map_sub,map_sum,map_smul,Submodule.subtypeL_apply,
        symmetricGaussianMomentForm] using h
    have hpoly (s : ℝ) : momentTaylorPolynomial B (d+1) q s =
        ∑ i ∈ Finset.range q,s^(i+1) • (A d (i+1) : MomentForm n (d+1)) := by
      unfold momentTaylorPolynomial
      apply Finset.sum_congr rfl
      intro i _
      change (s^(i+1)/((i+1).factorial : ℝ)) •
        (((i+1).factorial : ℝ) • (A d (i+1) : MomentForm n (d+1))) = _
      rw [smul_smul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    simpa only [hpoly] using hplain
theorem gaussianMomentCoefficient_eq_zero_of_two_mul_lt
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (k j : ℕ) (hj : 0 < j) (hkj : 2 * j < k) : B k j = 0 := by
  have hk : 0 < k := by omega
  have hjk : (j : ℝ) < (k : ℝ) / 2 := by
    have hh : (2 : ℝ) * j < k := by exact_mod_cast hkj
    linarith
  have hz := taylorCoefficient_eq_zero_of_lt_growth (gaussianMomentForm μ k)
    (fun j => ((j.factorial : ℝ)⁻¹) • B k j)
    (gaussianMoment_isBigO_rpow μ hm hμ k hk) (fun q hq => by
      simpa only [momentTaylorPolynomial, div_eq_mul_inv, mul_smul] using hB.2 k hk q hq)
    j hj hjk
  exact (smul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
theorem sum_gaussianMomentCoefficient_eq_norm_pow
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (q : ℕ) (hq : 0 < q) (x : Euclidean n) (hx : x ∈ μ.support) :
    (∑ k ∈ Finset.range (2 * q), B (k + 1) q (fun _ => x)) = ‖x‖ ^ (2 * q) := by
  revert hq
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    let S (s : ℝ) := ∑ k ∈ Finset.range (2 * (p + 1)), gaussianMomentForm μ (k + 1) s (fun _ => x)
    let U (s : ℝ) := ∑ k ∈ Finset.range (2 * (p + 1)), momentTaylorPolynomial B (k + 1) (p + 1) s (fun _ => x)
    let T (s : ℝ) := ∑ j ∈ Finset.range (p + 1), s ^ (j + 1) * ‖x‖ ^ (2 * (j + 1)) / ((j + 1).factorial : ℝ)
    let c (j : ℕ) := ∑ k ∈ Finset.range (2 * (p + 1)), B (k + 1) j (fun _ => x)
    have hSU : IsLittleO (𝓝[>] (0 : ℝ)) (fun s => S s - U s) (fun s : ℝ => s ^ (p + 1)) := by
      have hterm (k : ℕ) : IsLittleO (𝓝[>] (0 : ℝ))
          (fun s => gaussianMomentForm μ (k + 1) s (fun _ => x) -
            momentTaylorPolynomial B (k + 1) (p + 1) s (fun _ => x))
          (fun s : ℝ => s ^ (p + 1)) := by
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Euclidean n) ℝ (fun _ => x)
        have h := (ev.isBigO_comp
          (fun s => gaussianMomentForm μ (k + 1) s - momentTaylorPolynomial B (k + 1) (p + 1) s)
          (𝓝[>] (0 : ℝ))).trans_isLittleO (hB.2 (k + 1) (Nat.succ_pos _) (p + 1) (Nat.succ_pos _))
        simpa only [ev, ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.sub_apply] using h
      have hsum := IsLittleO.sum (s := Finset.range (2 * (p + 1))) (fun k _ => hterm k)
      convert! hsum using 1
      funext s
      simp only [Finset.sum_apply, Finset.sum_sub_distrib, S, U]
    obtain ⟨C, hC, hbound⟩ := gaussianMoment_taylor_remainder (n := n) hm (p + 1) (Nat.succ_pos _)
    have hSTO : IsBigO (𝓝[>] (0 : ℝ)) (fun s => S s - T s)
        (fun s : ℝ => s ^ (((p + 1 : ℕ) : ℝ) + 1 / 2)) := by
      apply IsBigO.of_bound (C * (‖x‖ ^ 2) ^ (((p + 1 : ℕ) : ℝ) + 1 / 2))
      filter_upwards [self_mem_nhdsWithin] with s hs
      calc
        ‖S s - T s‖ ≤ C * (s * ‖x‖ ^ 2) ^ (((p + 1 : ℕ) : ℝ) + 1 / 2) :=
          hbound μ hμ x hx s hs
        _ = _ := by
          rw [Real.mul_rpow (le_of_lt (show 0 < s from hs)) (sq_nonneg _),
            Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt (show 0 < s from hs)) _)]
          ring
    have hST : IsLittleO (𝓝[>] (0 : ℝ)) (fun s => S s - T s) (fun s : ℝ => s ^ (p + 1)) := by
      simpa only [Real.rpow_natCast] using
        hSTO.trans_isLittleO (isLittleO_rpow_nhdsGT_zero (b := ((p + 1 : ℕ) : ℝ)) (by linarith))
    have hUT : IsLittleO (𝓝[>] (0 : ℝ)) (fun s => U s - T s) (fun s : ℝ => s ^ (p + 1)) := by
      convert! hST.sub hSU using 1
      funext s
      ring
    have hc (j : ℕ) (hj : 0 < j) (hjp : j < p + 1) : c j = ‖x‖ ^ (2 * j) := by
      have hsum : (∑ k ∈ Finset.range (2 * j), B (k + 1) j (fun _ => x)) = c j := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hkj
        have hklarge : 2 * j ≤ k := Nat.le_of_not_gt (fun h => hkj (Finset.mem_range.mpr h))
        rw [gaussianMomentCoefficient_eq_zero_of_two_mul_lt μ hm hμ B hB (k + 1) j hj (by omega)]
        simp
      rw [← hsum]
      exact ih j hjp hj
    have hU (s : ℝ) : U s = ∑ j ∈ Finset.range (p + 1),
        (s ^ (j + 1) / ((j + 1).factorial : ℝ)) * c (j + 1) := by
      dsimp only [U, momentTaylorPolynomial, c]
      simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
    have hpoly (s : ℝ) : U s - T s = (s ^ (p + 1)) •
        ((((p + 1).factorial : ℝ)⁻¹) * (c (p + 1) - ‖x‖ ^ (2 * (p + 1)))) := by
      rw [hU]
      dsimp only [T]
      rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
      have hz : (∑ j ∈ Finset.range p,
          ((s ^ (j + 1) / ((j + 1).factorial : ℝ)) * c (j + 1) -
            s ^ (j + 1) * ‖x‖ ^ (2 * (j + 1)) / ((j + 1).factorial : ℝ))) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hc (j + 1) (Nat.succ_pos _) (Nat.succ_lt_succ (Finset.mem_range.mp hj))]
        ring
      rw [hz, zero_add, smul_eq_mul]
      ring
    have hz : (((p + 1).factorial : ℝ)⁻¹) * (c (p + 1) - ‖x‖ ^ (2 * (p + 1))) = 0 := by
      apply eq_zero_of_isLittleO_pow_smul (p + 1)
      simpa only [hpoly] using hUT
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))))
theorem gaussianMoment_scaled_odd_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (k : ℕ) (hk : Odd k) :
    Tendsto (fun s : ℝ => (s ^ (-(k : ℝ) / 2)) • gaussianMomentForm μ k s)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨j, rfl⟩ := hk
  have hpoly (s : ℝ) : momentTaylorPolynomial B (2 * j + 1) (j + 1) s =
      (s ^ (j + 1)) • ((((j + 1).factorial : ℝ)⁻¹) • B (2 * j + 1) (j + 1)) := by
    rw [momentTaylorPolynomial, Finset.sum_range_succ]
    have hz : (∑ i ∈ Finset.range j, (s ^ (i + 1) / ((i + 1).factorial : ℝ)) •
        B (2 * j + 1) (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [gaussianMomentCoefficient_eq_zero_of_two_mul_lt μ hm hμ B hB
        (2 * j + 1) (i + 1) (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega), smul_zero]
    rw [hz, zero_add, div_eq_mul_inv, mul_smul]
  have hpO : IsBigO (𝓝[>] (0 : ℝ)) (momentTaylorPolynomial B (2 * j + 1) (j + 1))
      (fun s : ℝ => s ^ (j + 1)) := by
    apply IsBigO.of_bound ‖(((j + 1).factorial : ℝ)⁻¹) • B (2 * j + 1) (j + 1)‖
    apply Eventually.of_forall
    intro s
    rw [hpoly, norm_smul, mul_comm]
  have hrem := (hB.2 (2 * j + 1) (by omega) (j + 1) (Nat.succ_pos _)).isBigO
  have hfO : IsBigO (𝓝[>] (0 : ℝ)) (gaussianMomentForm μ (2 * j + 1))
      (fun s : ℝ => s ^ (j + 1)) := by
    convert! hrem.add hpO using 1
    funext s
    exact (sub_add_cancel _ _).symm
  have hlo : IsLittleO (𝓝[>] (0 : ℝ)) (gaussianMomentForm μ (2 * j + 1))
      (fun s : ℝ => s ^ (((2 * j + 1 : ℕ) : ℝ) / 2)) := by
    apply hfO.trans_isLittleO
    simpa only [Real.rpow_natCast] using
      (isLittleO_rpow_nhdsGT_zero (a := ((j + 1 : ℕ) : ℝ))
        (b := ((2 * j + 1 : ℕ) : ℝ) / 2) (by push_cast; linarith))
  apply hlo.tendsto_inv_smul_nhds_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [show -((2 * j + 1 : ℕ) : ℝ) / 2 = -(((2 * j + 1 : ℕ) : ℝ) / 2) by ring,
    Real.rpow_neg (le_of_lt (show 0 < s from hs))]
theorem gaussianMoment_scaled_even_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun s : ℝ => (s ^ j)⁻¹ • gaussianMomentForm μ (2 * j) s)
      (𝓝[>] 0) (𝓝 (((j.factorial : ℝ)⁻¹) • B (2 * j) j)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hpoly (s : ℝ) : momentTaylorPolynomial B (2 * (q + 1)) (q + 1) s =
      (s ^ (q + 1) / ((q + 1).factorial : ℝ)) • B (2 * (q + 1)) (q + 1) := by
    rw [momentTaylorPolynomial, Finset.sum_range_succ]
    have hz : (∑ i ∈ Finset.range q, (s ^ (i + 1) / ((i + 1).factorial : ℝ)) •
        B (2 * (q + 1)) (i + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [gaussianMomentCoefficient_eq_zero_of_two_mul_lt μ hm hμ B hB
        (2 * (q + 1)) (i + 1) (Nat.succ_pos _) (by have := Finset.mem_range.mp hi; omega), smul_zero]
    rw [hz, zero_add]
  have ht := (hB.2 (2 * (q + 1)) (by omega) (q + 1) (Nat.succ_pos _)).tendsto_inv_smul_nhds_zero
  have hsum := ht.add_const ((((q + 1).factorial : ℝ)⁻¹) • B (2 * (q + 1)) (q + 1))
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hpoly, smul_sub, smul_smul]
  have hpow : s ^ (q + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (show 0 < s from hs))
  have heq : (s ^ (q + 1))⁻¹ * (s ^ (q + 1) / ((q + 1).factorial : ℝ)) =
      ((q + 1).factorial : ℝ)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  rw [heq]
  abel
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem mixed_gaussian_limit_of_moment_expansion
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (b v w : Euclidean n) :
    Tendsto (fun s : ℝ => (8 * s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v) ^ 2 *
        inner ℝ (z - b) w ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (3 * B 3 2 ![v,v,w] - 4 * B 2 1 ![v,v] * inner ℝ b w)) := by
  have h₃ := gaussianMoment_second_scaled_limit μ B hB 3 (by decide)
    (gaussianMomentCoefficient_eq_zero_of_two_mul_lt μ hm hμ B hB 3 1 (by decide) (by decide))
    ![v,v,w]
  have h₂ := gaussianMoment_first_scaled_limit μ B hB 2 (by decide) ![v,v]
  have ht := (h₃.const_mul 6).sub ((h₂.const_mul 4).mul_const (inner ℝ b w))
  have hc : 6 * (B 3 2 ![v,v,w] / 2) = 3 * B 3 2 ![v,v,w] := by ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hint (k : ℕ) (u : Fin k → Euclidean n) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euclidean n) ℝ u).integrable_comp
      (integrable_gaussianMomentKernel μ hm hμ k s hs')
  have hi₃ : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 * inner ℝ z w) μ := by
    simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
      Fin.prod_univ_three, pow_two, mul_assoc] using hint 3 ![v,v,w]
  have hi₂ : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2) μ := by
    simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
      Fin.prod_univ_two, pow_two, mul_assoc] using hint 2 ![v,v]
  have split : (∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 * inner ℝ (z-b) w ∂μ) =
      (∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 * inner ℝ z w ∂μ) -
      (∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 ∂μ) * inner ℝ b w := by
    simp_rw [inner_sub_left, mul_sub]
    rw [integral_sub hi₃ (hi₂.mul_const _), integral_mul_const]
  rw [split, gaussianMomentForm_apply μ 3 s (integrable_gaussianMomentKernel μ hm hμ 3 s hs'),
    gaussianMomentForm_apply μ 2 s (integrable_gaussianMomentKernel μ hm hμ 2 s hs')]
  simp only [gaussianMoment, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have swap₃ : (∫ z, inner ℝ z v * inner ℝ z v * inner ℝ z w * Real.exp (-s * ‖z‖ ^ 2) ∂μ) =
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 * inner ℝ z w ∂μ := by
    congr 1
    funext z
    ring
  have swap₂ : (∫ z, (inner ℝ z v * inner ℝ z v) * Real.exp (-s * ‖z‖ ^ 2) ∂μ) =
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v)^2 ∂μ := by
    congr 1
    funext z
    ring
  rw [swap₃, swap₂]
  norm_num
  have hmass : gaussianMass μ s ≠ 0 := by
    rw [gaussianMass_unitUniform μ hm hμ s hs']
    exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs' _)).ne'
  unfold gaussianMass at hmass ⊢
  simp only [neg_mul] at hmass ⊢
  field_simp [hs'.ne', hmass]
  <;> ring
theorem normalized_centered_gaussian_limit_of_first_coefficient
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (b w : Euclidean n) (hb : B 1 1 (fun _ => w) = 2 * inner ℝ b w) :
    Tendsto (fun s => (∫ z, inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ) /
      gaussianMass μ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := ((gaussianMoment_first_scaled_limit μ B hB 1 (by decide) (fun _ => w)).div_const 2).sub_const
    (inner ℝ b w)
  rw [hb, show 2 * inner ℝ b w / 2 - inner ℝ b w = 0 by ring] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hi₁ : Integrable (fun z => inner ℝ z w * Real.exp (-s * ‖z‖^2)) μ := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euclidean n) ℝ
      (fun _ => w)).integrable_comp (integrable_gaussianMomentKernel μ hm hμ 1 s hs')
    simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
      Fin.prod_univ_one, mul_comm] using h
  have hi₀ : Integrable (fun z : Euclidean n => Real.exp (-s * ‖z‖^2)) μ := by
    simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_gaussian_of_polynomial_growth
      μ hμ.1 1 (m : ℝ) (IsUnitUniform.hasPolynomialGrowthBound μ hμ) 0 s hs'
  have hmass : gaussianMass μ s ≠ 0 := by
    rw [gaussianMass_unitUniform μ hm hμ s hs']
    exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs' _)).ne'
  simp_rw [inner_sub_left, sub_mul]
  rw [integral_sub hi₁ (hi₀.const_mul _), integral_const_mul,
    gaussianMomentForm_apply μ 1 s (integrable_gaussianMomentKernel μ hm hμ 1 s hs')]
  simp only [gaussianMoment, Fin.prod_univ_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  unfold gaussianMass at hmass ⊢
  simp only [neg_mul] at hmass ⊢
  field_simp [hmass, hs'.ne']
  <;> ring
theorem exists_normalized_norm_sq_centered_gaussian_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B) (b w : Euclidean n) :
    ∃ L : ℝ, Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, ‖z‖^2 * inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let A (i : Fin n) := 3 * B 3 2 ![e i,e i,w] - 4 * B 2 1 ![e i,e i] * inner ℝ b w
  have hlim := tendsto_finset_sum Finset.univ (fun i _ =>
    mixed_gaussian_limit_of_moment_expansion μ hm hμ B hB b (e i) w)
  refine ⟨(∑ i, A i) / 8, ?_⟩
  apply (hlim.div_const 8).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have hint (i : Fin n) : Integrable
      (fun z => Real.exp (-s * ‖z‖^2) * (inner ℝ z (e i))^2 * inner ℝ (z-b) w) μ := by
    have h₃ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => Euclidean n) ℝ
      ![e i,e i,w]).integrable_comp (integrable_gaussianMomentKernel μ hm hμ 3 s hs')
    have h₂ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euclidean n) ℝ
      ![e i,e i]).integrable_comp (integrable_gaussianMomentKernel μ hm hμ 2 s hs')
    have hi₃ : Integrable (fun z => Real.exp (-s * ‖z‖^2) * (inner ℝ z (e i))^2 * inner ℝ z w) μ := by
      simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
        Fin.prod_univ_three, pow_two, mul_assoc] using h₃
    have hi₂ : Integrable (fun z => Real.exp (-s * ‖z‖^2) * (inner ℝ z (e i))^2) μ := by
      simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
        Fin.prod_univ_two, pow_two, mul_assoc] using h₂
    apply (hi₃.sub (hi₂.mul_const (inner ℝ b w))).congr
    exact Eventually.of_forall fun z => by simp only [Pi.sub_apply, inner_sub_left, mul_sub]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hint i)]
  have hsum (z : Euclidean n) :
      (∑ i, Real.exp (-s * ‖z‖^2) * (inner ℝ z (e i))^2 * inner ℝ (z-b) w) =
        ‖z‖^2 * inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, e.sum_sq_inner_left z]
    ring
  simp_rw [hsum]
  ring
theorem normalized_norm_sq_centered_gaussian_limit_eq_zero
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (b w : Euclidean n) (hb : B 1 1 (fun _ => w) = 2 * inner ℝ b w) :
    Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, ‖z‖^2 * inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨L,hL⟩ := exists_normalized_norm_sq_centered_gaussian_limit μ hm hμ B hB b w
  let f : ℝ → ℝ := fun s =>
    (∫ z, inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ) / gaussianMass μ s
  let f' : ℝ → ℝ := fun s => ((m : ℝ) / (2*s)) * f s -
    (∫ z, ‖z‖^2 * inner ℝ (z-b) w * Real.exp (-s * ‖z‖^2) ∂μ) / gaussianMass μ s
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    normalized_centered_gaussian_limit_of_first_coefficient μ hm hμ B hB b w hb
  have hd : ∀ᶠ s in 𝓝[>] (0 : ℝ), HasDerivAt f (f' s) s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hasDerivAt_normalized_centered_gaussian_unitUniform μ hm hμ b w s hs
  have hder : Tendsto (fun s => s * f' s) (𝓝[>] (0 : ℝ)) (𝓝 (-L)) := by
    have h := (hf.const_mul ((m : ℝ)/2)).sub hL
    simp only [mul_zero, zero_sub] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    dsimp only [f']
    have hmass : gaussianMass μ s ≠ 0 := by
      rw [gaussianMass_unitUniform μ hm hμ s hs]
      exact (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)).ne'
    field_simp [hs'.ne', hmass]
    <;> ring
  have hzero := scale_derivative_limit_eq_zero f f' 0 (-L) hd hf hder
  have hLzero : L = 0 := neg_eq_zero.mp hzero
  simpa only [hLzero] using hL
theorem contracted_gaussian_limit_eq_zero_of_bounded_tube
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (K : Submodule ℝ (Euclidean n)) (b : Euclidean n) (w : Kᗮ)
    (hb : B 1 1 (fun _ => (w : Euclidean n)) = 2 * inner ℝ b (w : Euclidean n))
    (R : ℝ) (hR : 0 ≤ R) (htube : ∀ z ∈ μ.support, ‖z - K.starProjection z‖ ≤ R) :
    Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖^2) * ‖K.starProjection z‖^2 * inner ℝ (z-b) (w : Euclidean n) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Q : Euclidean n →L[ℝ] Euclidean n := ContinuousLinearMap.id ℝ _ - K.starProjection
  have hQeq (z : Euclidean n) : Q z = z - K.starProjection z := rfl
  let F : Euclidean n → ℝ := fun z => ‖Q z‖^2 * inner ℝ (z-b) (w : Euclidean n)
  let C : ℝ := R^2 * ((R + ‖b‖) * ‖w‖)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᵐ z ∂μ, ‖F z‖ ≤ C := by
    filter_upwards [μ.support_mem_ae] with z hz
    have hQ : ‖Q z‖ ≤ R := htube z hz
    have hP : inner ℝ (K.starProjection z) (w : Euclidean n) = 0 :=
      K.inner_right_of_mem_orthogonal (K.orthogonalProjectionOnto z).property w.property
    have hinner : inner ℝ (z-b) (w : Euclidean n) = inner ℝ (Q z-b) (w : Euclidean n) := by
      rw [hQeq]
      simp only [inner_sub_left, hP, sub_zero]
    have hn : ‖Q z-b‖ ≤ R + ‖b‖ := (norm_sub_le _ _).trans (add_le_add hQ (le_refl ‖b‖))
    have hi : ‖inner ℝ (z-b) (w : Euclidean n)‖ ≤ (R+‖b‖)*‖w‖ := by
      rw [hinner, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    dsimp only [F, C]
    rw [norm_mul, norm_pow, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ 2) hi
      (norm_nonneg _) (sq_nonneg R)
  have hint (s : ℝ) (hs : 0 < s) : Integrable (fun z : Euclidean n => Real.exp (-s*‖z‖^2)) μ := by
    simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_gaussian_of_polynomial_growth
      μ hμ.1 1 (m : ℝ) (IsUnitUniform.hasPolynomialGrowthBound μ hμ) 0 s hs
  have hmass (s : ℝ) (hs : 0 < s) : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  have herror := tendsto_scale_normalized_integral_of_ae_bound μ
    (fun s z => Real.exp (-s*‖z‖^2)) F C
    (fun s hs => Eventually.of_forall fun z => (Real.exp_pos _).le) hint hmass hbound
  have hfull := normalized_norm_sq_centered_gaussian_limit_eq_zero μ hm hμ B hB b w hb
  have h := hfull.sub herror
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  let P : MvPolynomial (Fin n) ℝ :=
    (∑ j : Fin n, MvPolynomial.C (w.val j) * MvPolynomial.X j) -
      MvPolynomial.C (inner ℝ b (w : Euclidean n))
  have heval (z : Euclidean n) : MvPolynomial.eval (fun j => z j) P = inner ℝ (z-b) (w : Euclidean n) := by
    rw [inner_sub_left]
    change MvPolynomial.eval (fun j => z j) P =
      (∑ j : Fin n, w.val j * z j) - inner ℝ b (w : Euclidean n)
    simp [P]
  have hiFull : Integrable
      (fun z => ‖z‖^2 * inner ℝ (z-b) (w : Euclidean n) * Real.exp (-s*‖z‖^2)) μ := by
    simpa only [heval] using integrable_norm_pow_mul_polynomial_mul_gaussian μ 1 (m : ℝ)
      (by positivity) (IsUnitUniform.hasPolynomialGrowthBound μ hμ).2.2 P 2 s hs'
  have hiErr : Integrable (fun z => Real.exp (-s*‖z‖^2) * F z) μ := by
    apply ((hint s hs').const_mul C).mono'
    · exact (show Continuous (fun z => Real.exp (-s*‖z‖^2) * F z) by
        dsimp [F]; fun_prop).aestronglyMeasurable
    · filter_upwards [hbound] with z hz
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  change (s / gaussianMass μ s) * _ - (s / gaussianMass μ s) * _ = _
  rw [← mul_sub, ← integral_sub hiFull hiErr]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection z K
    rw [K.starProjection_orthogonal_val] at hpyth
    dsimp only [F]
    rw [hQeq, hpyth]
    ring
end Preiss
end
section
open MeasureTheory Filter Set
open scoped BigOperators
namespace Preiss
variable {n : ℕ}
noncomputable def subspaceMomentTraceCLM (U : Submodule ℝ (Euclidean n)) :
    MomentForm n 2 →L[ℝ] ℝ :=
  ∑ i : Fin (Module.finrank ℝ U),
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euclidean n) ℝ
      (fun _ => (stdOrthonormalBasis ℝ U i : Euclidean n))
theorem subspaceMomentTraceCLM_apply (U : Submodule ℝ (Euclidean n))
    (A : MomentForm n 2) :
    subspaceMomentTraceCLM U A = bilinearTrace (restrictBilinear (momentBilinear A) U) := by
  rw [bilinearTrace_eq_sum_diagonal _ (stdOrthonormalBasis ℝ U)]
  simp only [subspaceMomentTraceCLM, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.apply_apply]
  apply Finset.sum_congr rfl
  intro i _
  change A (fun _ => (stdOrthonormalBasis ℝ U i : Euclidean n)) =
    A (Fin.cons (stdOrthonormalBasis ℝ U i : Euclidean n)
      (fun _ => (stdOrthonormalBasis ℝ U i : Euclidean n)))
  congr 1
  funext j
  fin_cases j <;> rfl
theorem subspaceMomentTraceCLM_momentKernel (U : Submodule ℝ (Euclidean n))
    (z : Euclidean n) :
    subspaceMomentTraceCLM U (momentKernel 2 z) = ‖U.starProjection z‖ ^ 2 := by
  simp only [subspaceMomentTraceCLM, ContinuousLinearMap.sum_apply,
    ContinuousMultilinearMap.apply_apply, momentKernel_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h := (stdOrthonormalBasis ℝ U).sum_sq_inner_left (U.orthogonalProjectionOnto z)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  change (∑ i, (inner ℝ z (stdOrthonormalBasis ℝ U i : Euclidean n)) ^ 2) =
    ‖U.starProjection z‖ ^ 2 at h
  exact h
theorem subspaceTrace_gaussianMoment_eq_integral
    (U : Submodule ℝ (Euclidean n)) (μ : Measure (Euclidean n)) (s : ℝ)
    (hint : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel 2 z) μ) :
    subspaceMomentTraceCLM U (gaussianMomentForm μ 2 s) =
      (2 * s^2 * (gaussianMass μ s)⁻¹) *
        ∫ z, Real.exp (-s * ‖z‖ ^ 2) * ‖U.starProjection z‖ ^ 2 ∂μ := by
  rw [gaussianMomentForm, map_smul,
    ← (subspaceMomentTraceCLM U).integral_comp_comm hint]
  simp only [map_smul, subspaceMomentTraceCLM_momentKernel, smul_eq_mul]
  norm_num only [Nat.factorial, Nat.cast_ofNat]
  ring
theorem subspaceTrace_gaussianMoment_of_cylinder
    (U : Submodule ℝ (Euclidean n)) (μ : Measure (Euclidean n))
    (b : Euclidean n) (s : ℝ)
    (h1 : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel 1 z) μ)
    (h2 : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) • momentKernel 2 z) μ)
    (hcyl : ∀ᵐ z ∂μ, ‖U.starProjection z‖ ^ 2 = 2 * inner ℝ b z) :
    subspaceMomentTraceCLM U (gaussianMomentForm μ 2 s) =
      2*s * gaussianMomentForm μ 1 s (fun _ => b) := by
  rw [subspaceTrace_gaussianMoment_eq_integral U μ s h2,
    gaussianMomentForm_apply μ 1 s h1]
  have hi : (∫ z, Real.exp (-s * ‖z‖ ^ 2) * ‖U.starProjection z‖ ^ 2 ∂μ) =
      2 * ∫ z, Real.exp (-s * ‖z‖ ^ 2) * inner ℝ z b ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hcyl] with z hz
    rw [hz, real_inner_comm b z]
    ring
  rw [hi]
  simp only [gaussianMoment, gaussianMass, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one, Fin.prod_univ_one]
  simp_rw [mul_comm (inner ℝ _ b)]
  ring
end Preiss
end
section
open Filter Set Asymptotics
open scoped Topology
namespace Preiss
theorem first_second_taylor_coefficients_of_mul_scale
    (f g : ℝ → ℝ) (a b c d : ℝ)
    (hf : IsLittleO (𝓝[>] (0 : ℝ)) (fun s => f s - s * a) (fun s : ℝ => s))
    (hg : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => g s - s * b - (s ^ 2 / 2) * c) (fun s : ℝ => s ^ 2))
    (heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s = d * s * f s) :
    b = 0 ∧ c = 2 * d * a := by
  have hprod := (hf.mul_isBigO (isBigO_refl (fun s : ℝ => s) (𝓝[>] (0 : ℝ)))).const_mul_left d
  have hga : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => g s - s ^ 2 * (d * a)) (fun s : ℝ => s ^ 2) := by
    apply hprod.congr' ?_ ?_
    · filter_upwards [heq] with s hs
      rw [hs]
      ring
    · exact Eventually.of_forall fun s => by ring
  have hpoly : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => s * b + s ^ 2 * (c / 2 - d * a)) (fun s : ℝ => s ^ 2) := by
    apply (hga.sub hg).congr' ?_ (EventuallyEq.refl _ _)
    exact Eventually.of_forall fun s => by ring
  have h21 : IsLittleO (𝓝[>] (0 : ℝ)) (fun s : ℝ => s ^ 2) (fun s : ℝ => s) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_rpow_nhdsGT_zero (a := (2 : ℝ)) (b := (1 : ℝ)) (by norm_num))
  have hlin : IsLittleO (𝓝[>] (0 : ℝ)) (fun s : ℝ => s * b) (fun s : ℝ => s) := by
    apply ((hpoly.trans_isBigO h21.isBigO).sub (h21.const_mul_left (c / 2 - d * a))).congr'
      ?_ (EventuallyEq.refl _ _)
    exact Eventually.of_forall fun s => by ring
  have hb : b = 0 := eq_zero_of_isLittleO_pow_smul 1 b
    (by simpa only [pow_one, smul_eq_mul] using hlin)
  have hc : c / 2 - d * a = 0 := eq_zero_of_isLittleO_pow_smul 2 (c / 2 - d * a)
    (by simpa only [hb, mul_zero, zero_add, smul_eq_mul] using hpoly)
  exact ⟨hb, by nlinarith⟩
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
theorem gaussianMoment_taylor_remainder_map
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n)
    (hB : IsMomentExpansion μ B) (k : ℕ) (hk : 0 < k)
    (L : MomentForm n k →L[ℝ] ℝ) (q : ℕ) (hq : 0 < q) :
    IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => L (gaussianMomentForm μ k s) -
        ∑ i ∈ Finset.range q, (s^(i+1) / ((i+1).factorial : ℝ)) * L (B k (i+1)))
      (fun s : ℝ => s^q) := by
  have h := (ContinuousLinearMap.isBigO_comp (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (F := MomentForm n k) (G := ℝ) L
    (fun s => gaussianMomentForm μ k s - momentTaylorPolynomial B k q s)
    (𝓝[>] (0 : ℝ))).trans_isLittleO (hB.2 k hk q hq)
  simpa only [map_sub, momentTaylorPolynomial, map_sum, map_smul, smul_eq_mul] using h
theorem subspaceTrace_secondCoefficient_of_cylinder
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (U : Submodule ℝ (Euclidean n)) (b : Euclidean n)
    (hcyl : ∀ᵐ z ∂μ, ‖U.starProjection z‖^2 = 2 * inner ℝ b z) :
    bilinearTrace (restrictBilinear (momentBilinear (B 2 2)) U) =
      4 * B 1 1 (fun _ => b) := by
  let E : MomentForm n 1 →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euclidean n) ℝ (fun _ => b)
  let L := subspaceMomentTraceCLM U
  have hf : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => gaussianMomentForm μ 1 s (fun _ => b) - s * B 1 1 (fun _ => b))
      (fun s : ℝ => s) := by
    simpa [E, Finset.sum_range_succ] using
      gaussianMoment_taylor_remainder_map μ B hB 1 zero_lt_one E 1 zero_lt_one
  have hg : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => L (gaussianMomentForm μ 2 s) - s * L (B 2 1) - (s^2/2)*L (B 2 2))
      (fun s : ℝ => s^2) := by
    have h := gaussianMoment_taylor_remainder_map μ B hB 2 (by decide) L 2 (by decide)
    convert h using 1
    funext s
    norm_num [Finset.sum_range_succ]
    ring
  have heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), L (gaussianMomentForm μ 2 s) =
      2*s*gaussianMomentForm μ 1 s (fun _ => b) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact subspaceTrace_gaussianMoment_of_cylinder U μ b s
      (integrable_gaussianMomentKernel μ hm hμ 1 s hs)
      (integrable_gaussianMomentKernel μ hm hμ 2 s hs) hcyl
  have h := first_second_taylor_coefficients_of_mul_scale
    (fun s => gaussianMomentForm μ 1 s (fun _ => b))
    (fun s => L (gaussianMomentForm μ 2 s))
    (B 1 1 (fun _ => b)) (L (B 2 1)) (L (B 2 2)) 2 hf hg heq
  simpa only [L, subspaceMomentTraceCLM_apply, show (2:ℝ)*2=4 by norm_num] using h.2
end Preiss
end
section
open Filter Set
open scoped Topology BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem tendsto_scaled_homogeneous_sum
    (A : (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (d : ℕ) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (y : ℕ → E) (v : E) (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun i => ∑ k ∈ Finset.range (d+1),
      (r i)^((k : ℝ)-(d : ℝ)) * A k (fun _ => y i)) atTop
      (𝓝 (A d (fun _ => v))) := by
  have heval (k : ℕ) : Tendsto (fun i => A k (fun _ => y i)) atTop
      (𝓝 (A k (fun _ => v))) :=
    (A k).cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun _ => hy))
  have hlow : Tendsto (fun i => ∑ k ∈ Finset.range d,
      (r i)^((k : ℝ)-(d : ℝ)) * A k (fun _ => y i)) atTop (𝓝 0) := by
    have hterm (k : ℕ) (hk : k ∈ Finset.range d) :
        Tendsto (fun i => (r i)^((k : ℝ)-(d : ℝ)) * A k (fun _ => y i))
          atTop (𝓝 0) := by
      have hkd : (k : ℝ) < d := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hkd)).comp hr
      have hp' : Tendsto (fun i => (r i)^((k : ℝ)-(d : ℝ))) atTop (𝓝 0) := by
        simpa only [show (k : ℝ)-(d : ℝ) = -((d : ℝ)-(k : ℝ)) by ring,
          Function.comp_def] using hp
      simpa using hp'.mul (heval k)
    simpa using tendsto_finsetSum (Finset.range d) hterm
  simpa only [Finset.sum_range_succ, sub_self, Real.rpow_zero, one_mul, zero_add]
    using hlow.add (heval d)
theorem leading_diagonal_nonneg_of_rescaled_points
    (A : (k : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (d : ℕ) (S : Set E)
    (hS : ∀ z ∈ S, 0 ≤ ∑ k ∈ Finset.range (d+1), A k (fun _ => z))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hrinf : Tendsto r atTop atTop)
    (y : ℕ → E) (v : E) (hy : Tendsto y atTop (𝓝 v))
    (hmem : ∀ᶠ i in atTop, r i • y i ∈ S) : 0 ≤ A d (fun _ => v) := by
  apply ge_of_tendsto (tendsto_scaled_homogeneous_sum A d r hrinf y v hy)
  filter_upwards [hmem] with i hi
  have hpos := mul_nonneg (Real.rpow_nonneg (hr i).le (-(d : ℝ)))
    (hS (r i • y i) hi)
  have hscale (k : ℕ) :
      (r i)^(-(d : ℝ)) * A k (fun _ => r i • y i) =
        (r i)^((k : ℝ)-(d : ℝ)) * A k (fun _ => y i) := by
    rw [(A k).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (hr i)]
    congr 2
    ring
  simpa only [Finset.mul_sum, hscale] using hpos
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem symmetricMultilinear_eq_zero_of_diagonal {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F)
    (hsym : ∀ (σ : Equiv.Perm (Fin k)) (u : Fin k → E), A (u ∘ σ) = A u)
    (hdiag : ∀ x : E, A (fun _ => x) = 0) : A = 0 := by
  classical
  ext u
  change A u = 0
  have h := A.iteratedFDeriv_comp_diagonal (0 : E) u
  have hfun : (fun x : E => A (fun _ => x)) = fun _ => (0 : F) := funext hdiag
  rw [hfun] at h
  have hσ (σ : Equiv.Perm (Fin k)) : A (fun i => u (σ i)) = A u := hsym σ u
  have hz : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) • A u = 0 := by
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, ContinuousMultilinearMap.zero_apply,
      hσ, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul] using h.symm
  exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
theorem symmetricTrilinear_diagonal_add
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → E), A (u ∘ σ) = A u)
    (p q : E) :
    A ![p+q,p+q,p+q] = A ![p,p,p] + 3 * A ![p,p,q] +
      3 * A ![p,q,q] + A ![q,q,q] := by
  have add₁ (a b y z : E) : A ![a+b,y,z] = A ![a,y,z] + A ![b,y,z] := by
    change (A.curryLeft (a+b)) ![y,z] =
      (A.curryLeft a) ![y,z] + (A.curryLeft b) ![y,z]
    simp only [map_add, ContinuousMultilinearMap.add_apply]
  have add₂ (x a b z : E) : A ![x,a+b,z] = A ![x,a,z] + A ![x,b,z] := by
    change ((A.curryLeft x).curryLeft (a+b)) ![z] =
      ((A.curryLeft x).curryLeft a) ![z] + ((A.curryLeft x).curryLeft b) ![z]
    simp only [map_add, ContinuousMultilinearMap.add_apply]
  have add₃ (x y a b : E) : A ![x,y,a+b] = A ![x,y,a] + A ![x,y,b] := by
    change (((A.curryLeft x).curryLeft y).curryLeft (a+b)) ![] =
      (((A.curryLeft x).curryLeft y).curryLeft a) ![] +
        (((A.curryLeft x).curryLeft y).curryLeft b) ![]
    simp only [map_add, ContinuousMultilinearMap.add_apply]
  have swap₁ (a b c : E) : A ![b,a,c] = A ![a,b,c] := by
    have hperm : (![a,b,c] ∘ Equiv.swap (0 : Fin 3) 1) = ![b,a,c] := by
      ext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [hperm] using hsym (Equiv.swap (0 : Fin 3) 1) ![a,b,c]
  have swap₂ (a b c : E) : A ![a,c,b] = A ![a,b,c] := by
    have hperm : (![a,b,c] ∘ Equiv.swap (1 : Fin 3) 2) = ![a,c,b] := by
      ext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simpa only [hperm] using hsym (Equiv.swap (1 : Fin 3) 2) ![a,b,c]
  have h₁ := swap₂ p p q
  have h₂ := (swap₁ p q p).trans h₁
  have h₃ := swap₁ p q q
  have h₄ := (swap₂ q p q).trans h₃
  simp only [add₁, add₂, add₃, h₁, h₂, h₃, h₄]
  ring
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
namespace Preiss
theorem exists_polynomial_norm_bound_outside_unit_ball {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ z : Euclidean n, 1 ≤ ‖z‖ →
      ‖MvPolynomial.eval (fun j => z j) P‖ ≤ C * ‖z‖ ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      exact ⟨‖a‖, norm_nonneg _, 0, by simp⟩
  | add P Q hP hQ =>
      obtain ⟨C, hC, d, hd⟩ := hP
      obtain ⟨D, hD, e, he⟩ := hQ
      refine ⟨C + D, add_nonneg hC hD, d + e, ?_⟩
      intro z hz
      simp only [MvPolynomial.eval_add]
      calc
        _ ≤ ‖MvPolynomial.eval (fun j => z j) P‖ + ‖MvPolynomial.eval (fun j => z j) Q‖ := norm_add_le _ _
        _ ≤ C * ‖z‖ ^ d + D * ‖z‖ ^ e := add_le_add (hd z hz) (he z hz)
        _ ≤ C * ‖z‖ ^ (d + e) + D * ‖z‖ ^ (d + e) := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_right d e)) hC)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (Nat.le_add_left e d)) hD)
        _ = _ := by ring
  | mul_X P i hP =>
      obtain ⟨C, hC, d, hd⟩ := hP
      refine ⟨C, hC, d + 1, ?_⟩
      intro z hz
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, norm_mul]
      calc
        _ ≤ C * ‖z‖ ^ d * ‖z‖ := mul_le_mul (hd z hz) (PiLp.norm_apply_le z i)
          (norm_nonneg _) (mul_nonneg hC (pow_nonneg (norm_nonneg _) _))
        _ = _ := by rw [pow_succ]; ring
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported
namespace Preiss
theorem norm_integral_sub_cutoff_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f χ : X → ℝ) (K : Set X)
    (hf : Integrable f μ) (hc : Integrable (fun x => χ x * f x) μ)
    (hone : ∀ x ∈ K, χ x = 1) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    ‖(∫ x, f x ∂μ) - ∫ x, χ x * f x ∂μ‖ ≤ ∫ x in Kᶜ, ‖f x‖ ∂μ := by
  rw [← integral_sub hf hc]
  have heq : (∫ x in Kᶜ, f x - χ x * f x ∂μ) = ∫ x, f x - χ x * f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hxK : x ∈ K := by simpa only [mem_compl_iff, not_not] using hx
      simp [hone x hxK])
  rw [← heq]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hf.sub hc).norm.integrableOn hf.norm.integrableOn
  apply Eventually.of_forall
  intro x
  calc
    ‖f x - χ x * f x‖ = ‖1 - χ x‖ * ‖f x‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ x).2)]
      linarith [(hχ x).1]) (norm_nonneg _)
    _ = ‖f x‖ := one_mul _
theorem vague_integral_of_uniform_norm_tails {n : ℕ}
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν)
    (f : Euclidean n → ℝ) (hf : Continuous f)
    (hfi : ∀ i, Integrable f (μ i)) (hfn : Integrable f ν)
    (htail : ∀ ε > 0, ∃ K : Set (Euclidean n), IsCompact K ∧
      (∀ i, (∫ x in Kᶜ, ‖f x‖ ∂μ i) < ε) ∧
      (∫ x in Kᶜ, ‖f x‖ ∂ν) < ε) :
    Tendsto (fun i => ∫ x, f x ∂μ i) atTop (𝓝 (∫ x, f x ∂ν)) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, hK, hKi, hKn⟩ := htail (ε / 3) (by positivity)
  obtain ⟨χ, hone, _, hcompact, hχ⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let g : C_c(Euclidean n, ℝ) :=
    ⟨⟨fun x => χ x * f x, χ.continuous.mul hf⟩, hcompact.mul_right⟩
  have hgi (i : ℕ) : Integrable (fun x => χ x * f x) (μ i) := by
    letI := hμ i
    exact g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hgn : Integrable (fun x => χ x * f x) ν := by
    letI := hν
    exact g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim g) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h₁ := (norm_integral_sub_cutoff_le (μ i) f χ K (hfi i) (hgi i)
    (fun x hx => hone hx) hχ).trans_lt (hKi i)
  have h₃ := (norm_integral_sub_cutoff_le ν f χ K hfn hgn
    (fun x hx => hone hx) hχ).trans_lt hKn
  have h₂ := hN i hi
  simp only [Real.dist_eq] at h₂ ⊢
  change |(∫ x, χ x * f x ∂μ i) - ∫ x, χ x * f x ∂ν| < ε / 3 at h₂
  rw [Real.norm_eq_abs] at h₁ h₃
  have ht₁ := abs_sub_le (∫ x, f x ∂μ i) (∫ x, χ x * f x ∂μ i) (∫ x, f x ∂ν)
  have ht₂ := abs_sub_le (∫ x, χ x * f x ∂μ i) (∫ x, χ x * f x ∂ν) (∫ x, f x ∂ν)
  rw [abs_sub_comm (∫ x, χ x * f x ∂ν) (∫ x, f x ∂ν)] at ht₂
  linarith
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
theorem polynomial_gaussian_uniform_norm_tail
    (C p : ℝ) (P : MvPolynomial (Fin n) ℝ) (s : ℝ) (hs : 0 < s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ (μ : Measure (Euclidean n)), μ.Regular →
      HasPolynomialGrowthBound μ C p → ∀ R ≥ R₀,
      (∫ z in (closedBall 0 R)ᶜ,
        ‖MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖ ^ 2)‖ ∂μ) < ε := by
  obtain ⟨D, hD, d, hd⟩ := exists_polynomial_norm_bound_outside_unit_ball P
  have hDp : 0 < D + 1 := by positivity
  obtain ⟨R₀, hR₀, htail⟩ := gaussian_polynomial_uniform_tail (n := n)
    C p d s hs (ε / (D + 1)) (by positivity)
  refine ⟨max R₀ 1, lt_of_lt_of_le hR₀ (le_max_left _ _), ?_⟩
  intro μ hμ hgrowth R hR
  have hRtail : R₀ ≤ R := (le_max_left _ _).trans hR
  have hRone : 1 ≤ R := (le_max_right _ _).trans hR
  have hpoly : Integrable (fun z : Euclidean n =>
      MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_polynomial_mul_gaussian
      μ C p hgrowth.1 hgrowth.2.2 P 0 s hs
  have hgauss := integrable_norm_pow_mul_gaussian_of_polynomial_growth μ hμ C p hgrowth d s hs
  have hbound : (∫ z in (closedBall 0 R)ᶜ,
      ‖MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖ ^ 2)‖ ∂μ) ≤
      D * (∫ z in (closedBall 0 R)ᶜ, ‖z‖ ^ d * Real.exp (-s * ‖z‖ ^ 2) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hpoly.norm.integrableOn (hgauss.const_mul D).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with z hz
    have hzR : R < ‖z‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hz
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd z (hRone.trans hzR.le)) (Real.exp_pos _).le
  have hsmall := htail μ hμ hgrowth R hRtail
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left hsmall.le hD)
  have hid : (D + 1) * (ε / (D + 1)) = ε := mul_div_cancel₀ ε hDp.ne'
  have hδ : 0 < ε / (D + 1) := by positivity
  nlinarith
theorem vague_integral_polynomial_mul_gaussian
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν) (C p : ℝ)
    (hgrowth : ∀ i, HasPolynomialGrowthBound (μ i) C p)
    (hνgrowth : HasPolynomialGrowthBound ν C p)
    (P : MvPolynomial (Fin n) ℝ) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun i => ∫ z, MvPolynomial.eval (fun j => z j) P *
      Real.exp (-s * ‖z‖ ^ 2) ∂μ i) atTop
      (𝓝 (∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖ ^ 2) ∂ν)) := by
  have hc : Continuous (fun z : Euclidean n => MvPolynomial.eval (fun j => z j) P) :=
    P.continuous_eval.comp (by fun_prop)
  apply vague_integral_of_uniform_norm_tails μ ν hμ hν hlim _ (by fun_prop)
  · intro i
    simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_polynomial_mul_gaussian
      (μ i) C p (hgrowth i).1 (hgrowth i).2.2 P 0 s hs
  · simpa only [pow_zero, one_mul] using integrable_norm_pow_mul_polynomial_mul_gaussian
      ν C p hνgrowth.1 hνgrowth.2.2 P 0 s hs
  · intro ε hε
    obtain ⟨R, hR, htail⟩ := polynomial_gaussian_uniform_norm_tail C p P s hs ε hε
    exact ⟨closedBall 0 R, isCompact_closedBall _ _,
      fun i => htail (μ i) (hμ i) (hgrowth i) R le_rfl,
      htail ν hν hνgrowth R le_rfl⟩
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
theorem vague_gaussianMomentForm_apply (hm : 0 < m)
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, IsUnitUniform m (μ i)) (hν : IsUnitUniform m ν)
    (hlim : Measure.WeaklyConverges μ ν)
    (k : ℕ) (s : ℝ) (hs : 0 < s) (u : Fin k → Euclidean n) :
    Tendsto (fun i => gaussianMomentForm (μ i) k s u) atTop
      (𝓝 (gaussianMomentForm ν k s u)) := by
  let P : MvPolynomial (Fin n) ℝ :=
    ∏ i : Fin k, ∑ j : Fin n, MvPolynomial.C (u i j) * MvPolynomial.X j
  have heval (z : Euclidean n) :
      MvPolynomial.eval (fun j => z j) P = ∏ i, inner ℝ z (u i) := by
    dsimp [P]
    rw [MvPolynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro i _
    change MvPolynomial.eval (fun j => z j)
      (∑ j : Fin n, MvPolynomial.C (u i j) * MvPolynomial.X j) =
        ∑ j : Fin n, u i j * z j
    simp
  let c := (2 * s) ^ k / (k.factorial : ℝ) *
    (Real.Gamma ((m : ℝ) / 2 + 1) * s ^ (-((m : ℝ) / 2)))⁻¹
  have hform (ρ : Measure (Euclidean n)) (hρ : IsUnitUniform m ρ) :
      gaussianMomentForm ρ k s u =
        c * ∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-s * ‖z‖^2) ∂ρ := by
    rw [gaussianMomentForm_apply ρ k s (integrable_gaussianMomentKernel ρ hm hρ k s hs)]
    change ((2 * s) ^ k / (k.factorial : ℝ) * (gaussianMass ρ s)⁻¹) *
      (∫ z, (∏ i, inner ℝ z (u i)) * Real.exp (-s * ‖z‖^2) ∂ρ) = _
    rw [gaussianMass_unitUniform ρ hm hρ s hs]
    simp only [heval, c]
  have h := vague_integral_polynomial_mul_gaussian μ ν (fun i => (hμ i).1) hν.1
    hlim 1 (m : ℝ) (fun i => IsUnitUniform.hasPolynomialGrowthBound _ (hμ i))
    (IsUnitUniform.hasPolynomialGrowthBound ν hν) P s hs
  have hseq : (fun i => gaussianMomentForm (μ i) k s u) =
      fun i => c * ∫ z, MvPolynomial.eval (fun j => z j) P *
        Real.exp (-s * ‖z‖^2) ∂μ i := funext fun i => hform _ (hμ i)
  rw [hseq, hform ν hν]
  exact h.const_mul c
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
theorem gaussianMomentForm_smul (μ : Measure (Euclidean n))
    (c : ℝ≥0∞) (hc : 0 < c) (hcfin : c ≠ ∞) (k : ℕ) (s : ℝ) :
    gaussianMomentForm (c • μ) k s = gaussianMomentForm μ k s := by
  have hcr : c.toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos (ne_of_gt hc) hcfin)
  simp [gaussianMomentForm, gaussianMass, integral_smul_measure, smul_smul,
    smul_eq_mul, mul_inv_rev, mul_assoc, hcr]
theorem gaussianMomentForm_dilate {n m : ℕ} (μ : Measure (Euclidean n))
    (k : ℕ) (s r : ℝ) (hr : 0 < r) :
    gaussianMomentForm (dimensionalBlowup m μ 0 r) k s =
      (r ^ k) • gaussianMomentForm μ k (s / r ^ 2) := by
  let φ : Euclidean n → Euclidean n := fun z => r⁻¹ • z
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hweight (t : ℝ) : Continuous (fun z : Euclidean n => Real.exp (-t * ‖z‖ ^ 2)) := by fun_prop
  have hkernel (t : ℝ) : Continuous (fun z : Euclidean n =>
      Real.exp (-t * ‖z‖ ^ 2) • momentKernel k z) :=
    (hweight t).smul (continuous_momentKernel k)
  have hnorm (z : Euclidean n) : ‖φ z‖ ^ 2 = (r ^ 2)⁻¹ * ‖z‖ ^ 2 := by
    dsimp [φ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow]
  have hexp (z : Euclidean n) : Real.exp (-s * ‖φ z‖ ^ 2) =
      Real.exp (-(s / r ^ 2) * ‖z‖ ^ 2) := by
    rw [hnorm]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have hmass : gaussianMass (μ.map φ) s = gaussianMass μ (s / r ^ 2) := by
    unfold gaussianMass
    rw [integral_map hφ.aemeasurable (hweight s).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall hexp)
  have hmoment : (∫ z, Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z ∂μ.map φ) =
      (r ^ k)⁻¹ • (∫ z, Real.exp (-(s / r ^ 2) * ‖z‖ ^ 2) • momentKernel k z ∂μ) := by
    rw [integral_map hφ.aemeasurable (hkernel s).aestronglyMeasurable, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [hexp]
    change Real.exp (-(s / r ^ 2) * ‖z‖ ^ 2) • momentKernel k (r⁻¹ • z) = _
    rw [momentKernel_smul, inv_pow]
    simp only [smul_smul]
    congr 1
    ring
  have hscale : ((2 * s) ^ k / (k.factorial : ℝ)) * (r ^ k)⁻¹ =
      r ^ k * ((2 * (s / r ^ 2)) ^ k / (k.factorial : ℝ)) := by
    have hrk : r ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hr)
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow : (r ^ 2) ^ k = (r ^ k) ^ 2 := by simp only [← pow_mul, Nat.mul_comm]
    simp only [mul_pow, div_pow, hpow]
    field_simp [hrk, hfac]
  have hmap : gaussianMomentForm (μ.map φ) k s =
      r ^ k • gaussianMomentForm μ k (s / r ^ 2) := by
    unfold gaussianMomentForm
    rw [hmass, hmoment]
    simp only [smul_smul]
    congr 1
    calc
      _ = (((2 * s) ^ k / (k.factorial : ℝ)) * (r ^ k)⁻¹) *
          (gaussianMass μ (s / r ^ 2))⁻¹ := by ring
      _ = _ := by rw [hscale]; ring
  have hc : 0 < (ENNReal.ofReal (r ^ m))⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have hcfin : (ENNReal.ofReal (r ^ m))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hr m)))
  have hscalar := gaussianMomentForm_smul (μ.map φ) (ENNReal.ofReal (r ^ m))⁻¹ hc hcfin k s
  simpa only [dimensionalBlowup, sub_zero, φ] using hscalar.trans hmap
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set
open scoped BigOperators Topology
variable {n m : ℕ}
theorem tendsto_inv_sq_atTop_nhdsGT_zero :
    Tendsto (fun r : ℝ => (r^2)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  have hpow : Tendsto (fun r : ℝ => r^2) atTop atTop := by
    simpa only [Real.rpow_two] using tendsto_rpow_atTop (show (0 : ℝ) < 2 by norm_num)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp hpow,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact inv_pos.mpr (sq_pos_of_pos hr)
theorem blowdown_gaussianMoment_even_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (j : ℕ) (hj : 0 < j) :
    Tendsto (fun r : ℝ => gaussianMomentForm (dimensionalBlowup m μ 0 r) (2*j) 1)
      atTop (𝓝 ((j.factorial : ℝ)⁻¹ • B (2*j) j)) := by
  apply ((gaussianMoment_scaled_even_limit μ hm hμ B hB j hj).comp
    tendsto_inv_sq_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [gaussianMomentForm_dilate (m := m) μ (2*j) 1 r hr,one_div]
  simp only [Function.comp_apply,inv_pow,inv_inv,pow_mul]
theorem exists_blowdown_gaussianMoment_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (k : ℕ) (hk : 0 < k) :
    ∃ L : MomentForm n k, Tendsto
      (fun r : ℝ => gaussianMomentForm (dimensionalBlowup m μ 0 r) k 1) atTop (𝓝 L) := by
  obtain ⟨B,hB⟩ := exists_gaussianMoment_taylor_coefficients μ hm hμ
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j,rfl⟩ := even_iff_exists_two_mul.mp he
    have hj : 0 < j := by omega
    refine ⟨((j.factorial : ℝ)⁻¹) • B (2*j) j,
      ((gaussianMoment_scaled_even_limit μ hm hμ B hB j hj).comp
        tendsto_inv_sq_atTop_nhdsGT_zero).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [gaussianMomentForm_dilate (m := m) μ (2*j) 1 r hr,one_div]
    simp only [Function.comp_apply,inv_pow,inv_inv,pow_mul]
  · refine ⟨0,((gaussianMoment_scaled_odd_limit μ hm hμ B hB k ho).comp
      tendsto_inv_sq_atTop_nhdsGT_zero).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [gaussianMomentForm_dilate (m := m) μ k 1 r hr,one_div]
    have hp : ((r^2)⁻¹)^(-(k : ℝ)/2) = r^k := by
      calc
        _ = (r^(-2 : ℝ))^(-(k : ℝ)/2) := by rw [Real.rpow_neg hr.le,Real.rpow_two]
        _ = r^((-2 : ℝ)*(-(k : ℝ)/2)) := (Real.rpow_mul hr.le _ _).symm
        _ = r^(k : ℝ) := by congr 1; ring
        _ = _ := Real.rpow_natCast _ _
    simp only [Function.comp_apply, hp]
theorem gaussian_integral_product_eq_moment
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (k : ℕ) (u : Fin k → Euclidean n) :
    (∫ z, (∏ i,inner ℝ z (u i)) * Real.exp (-‖z‖^2) ∂μ) =
      ((k.factorial : ℝ)/2^k * Real.Gamma ((m : ℝ)/2+1)) *
        gaussianMomentForm μ k 1 u := by
  have hmass : gaussianMass μ 1 = Real.Gamma ((m : ℝ)/2+1) := by
    simpa using gaussianMass_unitUniform μ hm hμ 1 zero_lt_one
  have hform : gaussianMomentForm μ k 1 u =
      ((2 : ℝ)^k/(k.factorial : ℝ) * (Real.Gamma ((m : ℝ)/2+1))⁻¹) *
        ∫ z, (∏ i,inner ℝ z (u i)) * Real.exp (-‖z‖^2) ∂μ := by
    rw [gaussianMomentForm_apply μ k 1 (integrable_gaussianMomentKernel μ hm hμ k 1 zero_lt_one)]
    change (((2 : ℝ)*1)^k/(k.factorial : ℝ) * (gaussianMass μ 1)⁻¹) *
      (∫ z, (∏ i,inner ℝ z (u i)) * Real.exp (-1*‖z‖^2) ∂μ) = _
    rw [hmass]
    simp
  rw [hform]
  have hg : Real.Gamma ((m : ℝ)/2+1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hg,hkfac]
theorem exists_blowdown_product_gaussian_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (k : ℕ) (u : Fin k → Euclidean n) :
    ∃ l : ℝ, Tendsto (fun r : ℝ => ∫ z,
      (∏ i,inner ℝ z (u i)) * Real.exp (-‖z‖^2)
        ∂dimensionalBlowup m μ 0 r) atTop (𝓝 l) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨Real.Gamma ((m : ℝ)/2+1),tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hν := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 hr
    symm
    simpa [gaussianMass] using gaussianMass_unitUniform
      (dimensionalBlowup m μ 0 r) hm hν 1 zero_lt_one
  · obtain ⟨L,hL⟩ := exists_blowdown_gaussianMoment_limit μ hm hμ k (Nat.pos_of_ne_zero hk)
    have hEval := ((ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin k => Euclidean n) ℝ u).continuous.tendsto L).comp hL
    refine ⟨((k.factorial : ℝ)/2^k * Real.Gamma ((m : ℝ)/2+1)) * L u,
      (tendsto_const_nhds.mul hEval).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (gaussian_integral_product_eq_moment (dimensionalBlowup m μ 0 r) hm
      (isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 hr) k u).symm
theorem exists_coordinate_product_representation (d : Fin n →₀ ℕ) :
    ∃ k : ℕ, ∃ u : Fin k → Euclidean n, ∀ z : Euclidean n,
      d.prod (fun j a => z j ^ a) = ∏ i,inner ℝ z (u i) := by
  classical
  let I := Σ j : Fin n, Fin (d j)
  let k := Fintype.card I
  let e : Fin k ≃ I := (Fintype.equivFin I).symm
  let u : Fin k → Euclidean n := fun i => EuclideanSpace.single (e i).1 1
  refine ⟨k,u,?_⟩
  intro z
  rw [d.prod_fintype (fun j a => z j^a) (fun _ => pow_zero _)]
  calc
    (∏ j,z j^(d j)) = ∏ a : I,z a.1 := by
      dsimp [I]
      rw [Fintype.prod_sigma]
      simp
    _ = ∏ i : Fin k,z (e i).1 := (Equiv.prod_comp e (fun a : I => z a.1)).symm
    _ = _ := by simp [u,EuclideanSpace.inner_single_right]
theorem integrable_polynomial_gaussian_unitUniform
    (μ : Measure (Euclidean n)) (hμ : IsUnitUniform m μ)
    (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun z => MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖^2)) μ := by
  have hg := IsUnitUniform.hasPolynomialGrowthBound μ hμ
  simpa only [pow_zero,one_mul,neg_one_mul] using
    integrable_norm_pow_mul_polynomial_mul_gaussian μ 1 (m : ℝ) hg.1 hg.2.2 P 0 1 zero_lt_one
theorem blowdown_gaussian_polynomial_limit (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (P : MvPolynomial (Fin n) ℝ) :
    ∃ l : ℝ, Tendsto (fun r : ℝ => ∫ z,
      MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖^2)
        ∂dimensionalBlowup m μ 0 r) atTop (𝓝 l) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨k,u,hu⟩ := exists_coordinate_product_representation d
    obtain ⟨l,hl⟩ := exists_blowdown_product_gaussian_limit μ hm hμ k u
    refine ⟨c*l,(tendsto_const_nhds.mul hl).congr' (Filter.Eventually.of_forall ?_)⟩
    intro r
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [MvPolynomial.eval_monomial,hu]
    ring
  | add P Q hP hQ =>
    obtain ⟨l,hl⟩ := hP
    obtain ⟨t,ht⟩ := hQ
    refine ⟨l+t,(hl.add ht).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hν := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 hr
    rw [← integral_add (integrable_polynomial_gaussian_unitUniform _ hν P)
      (integrable_polynomial_gaussian_unitUniform _ hν Q)]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [MvPolynomial.eval_add,add_mul]
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem dimensionalBlowup_flatOn (V : Plane m n) (c : ℝ≥0∞)
    (x : Euclidean n) (hx : x ∈ V.1) (r : ℝ) (hr : 0 < r) :
    dimensionalBlowup m (flatOn V c) x r = flatOn V c := by
  let μV : Measure V.1 := Measure.hausdorffMeasure (m : ℝ)
  haveI : Measure.IsAddHaarMeasure μV := by
    dsimp [μV]
    simpa only [V.property] using
      (inferInstance : Measure.IsAddHaarMeasure
        (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1))
  let v : V.1 := ⟨x, hx⟩
  let f : V.1 → V.1 := fun y => r⁻¹ • (y - v)
  have hf : Measurable f :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  have ht : μV.map (fun y => y - v) = μV := by
    simpa only [sub_eq_add_neg] using Measure.IsAddRightInvariant.map_add_right_eq_self (μ := μV) (-v)
  have hmap : μV.map f = ENNReal.ofReal (r ^ m) • μV := by
    have hsub : Measurable (fun y : V.1 => y - v) :=
      (continuous_id.sub continuous_const).measurable
    change μV.map ((fun y : V.1 => r⁻¹ • y) ∘ (fun y => y - v)) = _
    rw [← Measure.map_map (continuous_const_smul r⁻¹).measurable
      hsub, ht,
      Measure.map_addHaar_smul μV (inv_ne_zero hr.ne'), V.property]
    simp only [inv_pow, inv_inv, abs_of_pos (pow_pos hr m)]
  have hval : Measurable (fun y : V.1 => (y : Euclidean n)) := continuous_subtype_val.measurable
  have heq : (fun y : Euclidean n => r⁻¹ • (y - x)) ∘
      (fun y : V.1 => (y : Euclidean n)) =
      (fun y : V.1 => (y : Euclidean n)) ∘ f := rfl
  have hambient : Measurable (fun y : Euclidean n => r⁻¹ • (y - x)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  have hp : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
  rw [flatOn, ← map_hausdorffMeasure_subtype_eq_restrict V,
    dimensionalBlowup_smul _ _ _ hr]
  congr 1
  unfold dimensionalBlowup
  rw [Measure.map_map hambient hval, heq, ← Measure.map_map hval hf,
    hmap, Measure.map_smul, smul_smul,
    ENNReal.inv_mul_cancel hp ENNReal.ofReal_ne_top, one_smul]
end Preiss
end
end
section
open MeasureTheory Metric Set
open scoped ENNReal BigOperators
namespace Preiss
variable {m n : ℕ}
theorem isConical_unitFlat (V : Plane m n) : IsConical m (unitFlat V) := by
  intro r hr
  rw [unitFlat, dimensionalBlowup_smul _ _ _ hr,
    dimensionalBlowup_flatOn V 1 0 V.1.zero_mem r hr]
theorem unitFlat_eq_dirac_of_dim_zero (V : Plane 0 n) :
    unitFlat V = Measure.dirac (0 : Euclidean n) := by
  have hV : V.1 = ⊥ := Submodule.finrank_eq_zero.mp V.property
  have hae : ∀ᵐ z ∂unitFlat V, z = 0 := by
    filter_upwards [(unitFlat V).support_mem_ae] with z hz
    simpa only [unitFlat_support, hV, SetLike.mem_coe, Submodule.mem_bot] using hz
  have hrepr : unitFlat V = unitFlat V {0} • Measure.dirac (0 : Euclidean n) := by
    simpa only [Finset.sum_singleton] using
      (Measure.ae_mem_finset_iff (s := ({0} : Finset (Euclidean n)))).mp
        (by simpa only [Finset.mem_singleton] using hae)
  have hb := unitFlat_closedBall V 0 V.1.zero_mem zero_lt_one
  rw [hrepr] at hb
  have hmass : unitFlat V {0} = 1 := by simpa using hb
  rw [hrepr, hmass, one_smul]
theorem gaussianMomentForm_dirac_zero_diagonal (k : ℕ) (s : ℝ) (x : Euclidean n) :
    gaussianMomentForm (Measure.dirac (0 : Euclidean n)) k s (fun _ => x) =
      if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [gaussianMomentForm, gaussianMass, momentKernel_apply]
  | succ k => simp [gaussianMomentForm, gaussianMass, momentKernel_apply]
theorem flat_gaussianMoment_diagonal_dim_zero (V : Plane 0 n) (j : ℕ)
    (s : ℝ) (x : Euclidean n) :
    gaussianMomentForm (unitFlat V) (2*j) s (fun _ => x) =
      s ^ j * ‖proj V x‖ ^ (2*j) / (j.factorial : ℝ) := by
  have hV : V.1 = ⊥ := Submodule.finrank_eq_zero.mp V.property
  have hproj : proj V x = 0 := by
    change ((V.1.orthogonalProjectionOnto x : V.1) : Euclidean n) = 0
    have h := (V.1.orthogonalProjectionOnto x).property
    simpa only [hV, Submodule.mem_bot] using h
  rw [unitFlat_eq_dirac_of_dim_zero, gaussianMomentForm_dirac_zero_diagonal, hproj]
  cases j <;> simp
theorem gaussianMomentForm_unitFlat_diagonal_project (V : Plane m n) (k : ℕ)
    (s : ℝ) (hs : 0 < s) (x : Euclidean n) :
    gaussianMomentForm (unitFlat V) k s (fun _ => x) =
      gaussianMomentForm (unitFlat V) k s (fun _ => proj V x) := by
  have hg := IsUnitUniform.hasPolynomialGrowthBound (unitFlat V) (isUnitUniform_unitFlat V)
  have hint := integrable_gaussianMomentKernel_of_integrable_norm (unitFlat V) k s
    (integrable_norm_pow_mul_gaussian_of_ball_bound (unitFlat V) 1 (m : ℝ)
      hg.1 hg.2.2 k s hs)
  rw [gaussianMomentForm_apply _ _ _ hint, gaussianMomentForm_apply _ _ _ hint]
  unfold gaussianMoment
  congr 1
  apply integral_congr_ae
  filter_upwards [(unitFlat V).support_mem_ae] with z hz
  rw [unitFlat_support] at hz
  have hinner : inner ℝ z (proj V x) = inner ℝ z x := by
    have h := V.1.starProjection_inner_eq_zero x z hz
    rw [inner_sub_left] at h
    have heq : inner ℝ x z = inner ℝ (proj V x) z := sub_eq_zero.mp h
    calc
      _ = inner ℝ (proj V x) z := real_inner_comm _ _
      _ = inner ℝ x z := heq.symm
      _ = _ := real_inner_comm _ _
  simp only [hinner]
theorem gaussianMomentForm_unitFlat_zero_diagonal (V : Plane m n)
    (s : ℝ) (hs : 0 < s) (x : Euclidean n) :
    gaussianMomentForm (unitFlat V) 0 s (fun _ => x) = 1 := by
  have hg := IsUnitUniform.hasPolynomialGrowthBound (unitFlat V) (isUnitUniform_unitFlat V)
  have hint := integrable_gaussianMomentKernel_of_integrable_norm (unitFlat V) 0 s
    (integrable_norm_pow_mul_gaussian_of_ball_bound (unitFlat V) 1 (m : ℝ)
      hg.1 hg.2.2 0 s hs)
  have hmass := integral_gaussian_pos_of_ball_bound (unitFlat V) (unitFlat_ne_zero V)
    1 (m : ℝ) hg.1 hg.2.2 s hs
  rw [gaussianMomentForm_apply _ _ _ hint]
  simpa only [gaussianMoment, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    one_mul, Finset.univ_eq_empty, Finset.prod_empty] using inv_mul_cancel₀ hmass.ne'
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
variable {n m : ℕ}
theorem gaussianMomentForm_homogeneous_of_isConical (μ : Measure (Euclidean n))
    (hc : IsConical m μ) (k : ℕ) (s : ℝ) (hs : 0 < s) :
    gaussianMomentForm μ k s = s ^ ((k : ℝ) / 2) • gaussianMomentForm μ k 1 := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h := gaussianMomentForm_dilate (m := m) μ k s (Real.sqrt s) hr
  rw [hc _ hr,Real.sq_sqrt hs.le,div_self hs.ne'] at h
  have hpow : (Real.sqrt s)^k = s^((k : ℝ)/2) := by
    calc
      _ = (s ^ (1/2 : ℝ)) ^ (k : ℝ) := by rw [Real.sqrt_eq_rpow,Real.rpow_natCast]
      _ = s ^ ((1/2 : ℝ)*(k : ℝ)) := (Real.rpow_mul hs.le _ _).symm
      _ = _ := by congr 1; ring
  simpa only [hpow] using h
theorem conical_gaussianMoment_odd (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (hc : IsConical m μ)
    (k : ℕ) (hk : Odd k) (s : ℝ) (hs : 0 < s) : gaussianMomentForm μ k s = 0 := by
  obtain ⟨B,hB⟩ := exists_gaussianMoment_taylor_coefficients μ hm hμ
  have ht := gaussianMoment_scaled_odd_limit μ hm hμ B hB k hk
  have heq : (fun t : ℝ => (t^(-(k : ℝ)/2)) • gaussianMomentForm μ k t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun _ => gaussianMomentForm μ k 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [gaussianMomentForm_homogeneous_of_isConical μ hc k t ht,smul_smul,
      show -(k : ℝ)/2 = -((k : ℝ)/2) by ring,Real.rpow_neg ht.le,
      inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht _)),one_smul]
  have hz : gaussianMomentForm μ k 1 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (ht.congr' heq)
  rw [gaussianMomentForm_homogeneous_of_isConical μ hc k s hs,hz,smul_zero]
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem gaussianMomentCoefficient_eq_of_exact_homogeneity
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (k d : ℕ) (hk : 0 < k) (hd : 0 < d) (a : MomentForm n k)
    (hf : ∀ s : ℝ, 0 < s → gaussianMomentForm μ k s = s ^ d • a)
    (j : ℕ) (hj : 0 < j) :
    B k j = if j = d then (j.factorial : ℝ) • a else 0 := by
  let A : ℕ → MomentForm n k := fun q => (q.factorial : ℝ)⁻¹ • B k q
  have hA (q : ℕ) (hq : 0 < q) : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => gaussianMomentForm μ k s - ∑ i ∈ Finset.range q, s ^ (i+1) • A (i+1))
      (fun s : ℝ => s ^ q) := by
    convert hB.2 k hk q hq using 1
    funext s
    congr 1
    unfold momentTaylorPolynomial
    apply Finset.sum_congr rfl
    intro i _
    simp only [A, div_eq_mul_inv, smul_smul]
  have heq := taylorCoefficient_eq_of_exact_monomial (gaussianMomentForm μ k) A a d hd hf hA j hj
  have h := congrArg (fun v : MomentForm n k => (j.factorial : ℝ) • v) heq
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simpa only [A, smul_smul, mul_inv_cancel₀ hfac, one_smul, smul_ite, smul_zero] using h
theorem gaussianMomentCoefficient_conical
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ) (hc : IsConical m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (k j : ℕ) (hk : 0 < k) (hj : 0 < j) :
    B k j = if k = 2*j then (j.factorial : ℝ) • gaussianMomentForm μ k 1 else 0 := by
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨d,hd⟩ := heven
    have hk2 : k = 2*d := by omega
    have hdpos : 0 < d := by omega
    have hf (s : ℝ) (hs : 0 < s) :
        gaussianMomentForm μ k s = s ^ d • gaussianMomentForm μ k 1 := by
      rw [gaussianMomentForm_homogeneous_of_isConical μ hc k s hs]
      have hexp : (k : ℝ)/2 = (d : ℝ) := by rw [hk2]; push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have h := gaussianMomentCoefficient_eq_of_exact_homogeneity μ B hB k d hk hdpos
      (gaussianMomentForm μ k 1) hf j hj
    have heq : (j = d) ↔ k = 2*j := by omega
    simpa only [heq] using h
  · have hf (s : ℝ) (hs : 0 < s) : gaussianMomentForm μ k s = s ^ 1 • (0 : MomentForm n k) := by
      rw [conical_gaussianMoment_odd μ hm hμ hc k hodd s hs, smul_zero]
    have h := gaussianMomentCoefficient_eq_of_exact_homogeneity μ B hB k 1 hk (by decide)
      0 hf j hj
    have hne : k ≠ 2*j := by
      obtain ⟨q,hq⟩ := hodd
      omega
    simpa only [if_neg hne, smul_zero, ite_self] using h
theorem conical_even_moment_on_support
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ) (hc : IsConical m μ)
    (j : ℕ) (hj : 0 < j) (x : Euclidean n) (hx : x ∈ μ.support) :
    gaussianMomentForm μ (2*j) 1 (fun _ => x) = ‖x‖ ^ (2*j) / (j.factorial : ℝ) := by
  obtain ⟨B,hB⟩ := exists_gaussianMoment_taylor_coefficients μ hm hμ
  have h := sum_gaussianMomentCoefficient_eq_norm_pow μ hm hμ B hB j hj x hx
  have hsum : (∑ k ∈ Finset.range (2*j), B (k+1) j (fun _ => x)) =
      (j.factorial : ℝ) * gaussianMomentForm μ (2*j) 1 (fun _ => x) := by
    rw [Finset.sum_eq_single (2*j-1)]
    · have hk : 2*j-1+1 = 2*j := by omega
      rw [hk, gaussianMomentCoefficient_conical μ hm hμ hc B hB (2*j) j (by omega) hj,
        if_pos rfl, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
    · intro k hk hne
      rw [gaussianMomentCoefficient_conical μ hm hμ hc B hB (k+1) j (by omega) hj,
        if_neg (by omega), ContinuousMultilinearMap.zero_apply]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hsum] at h
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mpr
  simpa only [mul_comm] using h
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
namespace Preiss
variable {n m : ℕ}
theorem flat_gaussianMoment_diagonal (V : Plane m n) (j : ℕ) (s : ℝ) (hs : 0 < s)
    (x : Euclidean n) :
    gaussianMomentForm (unitFlat V) (2 * j) s (fun _ => x) =
      s ^ j * ‖proj V x‖ ^ (2 * j) / (j.factorial : ℝ) := by
  by_cases hm : m = 0
  · subst m
    exact flat_gaussianMoment_diagonal_dim_zero V j s x
  by_cases hj : j = 0
  · subst j
    simpa using gaussianMomentForm_unitFlat_zero_diagonal V s hs x
  have hform := conical_even_moment_on_support (unitFlat V) (Nat.pos_of_ne_zero hm)
    (isUnitUniform_unitFlat V) (isConical_unitFlat V) j (Nat.pos_of_ne_zero hj)
    (proj V x) (by rw [unitFlat_support]; exact (V.1.orthogonalProjectionOnto x).property)
  rw [gaussianMomentForm_unitFlat_diagonal_project V (2*j) s hs x,
    gaussianMomentForm_homogeneous_of_isConical (unitFlat V) (isConical_unitFlat V) (2*j) s hs,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul, hform]
  have hexp : ((2*j : ℕ) : ℝ)/2 = (j : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  ring
end Preiss
end
section
open InnerProductSpace
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_orthogonal_representative [CompleteSpace E]
    (K : Submodule ℝ E) (L : E →L[ℝ] ℝ) (hL : ∀ x ∈ K, L x = 0) :
    ∃ b : Kᗮ, ∀ x : E, L x = inner ℝ (b : E) x := by
  let b : E := (InnerProductSpace.toDual ℝ E).symm L
  have hb : b ∈ Kᗮ := by
    apply (K.mem_orthogonal' b).mpr
    intro x hx
    rw [show inner ℝ b x = L x from InnerProductSpace.toDual_symm_apply]
    exact hL x hx
  refine ⟨⟨b, hb⟩, ?_⟩
  intro x
  exact InnerProductSpace.toDual_symm_apply.symm
theorem normal_coordinates_of_quadratic_identity
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (b : Kᗮ) (x : E)
    (h : 2 * inner ℝ (b : E) x + ‖K.starProjection x‖ ^ 2 = ‖x‖ ^ 2) :
    ‖x - K.starProjection x‖ ^ 2 = 2 * inner ℝ (b : E) x ∧
      ‖x - K.starProjection x - (b : E)‖ = ‖b‖ ∧
      ‖x - K.starProjection x‖ ≤ 2 * ‖b‖ := by
  have hP := Submodule.norm_sq_eq_add_norm_sq_starProjection x K
  rw [K.starProjection_orthogonal_val] at hP
  have hq : ‖x - K.starProjection x‖ ^ 2 = 2 * inner ℝ (b : E) x := by linarith
  have hbP : inner ℝ (b : E) (K.starProjection x) = 0 :=
    K.inner_left_of_mem_orthogonal (K.orthogonalProjectionOnto x).property b.property
  have hbq : inner ℝ (x - K.starProjection x) (b : E) = inner ℝ (b : E) x := by
    rw [real_inner_comm, inner_sub_right, hbP, sub_zero]
  have hs := norm_sub_sq_real (x - K.starProjection x) (b : E)
  rw [hbq, hq] at hs
  have heq : ‖x - K.starProjection x - (b : E)‖ = ‖b‖ := by
    have h₁ := norm_nonneg (x - K.starProjection x - (b : E))
    have h₂ := norm_nonneg (b : E)
    change ‖x - K.starProjection x - (b : E)‖ = ‖(b : E)‖
    nlinarith
  refine ⟨hq, heq, ?_⟩
  have htri := norm_add_le (x - K.starProjection x - (b : E)) (b : E)
  rw [sub_add_cancel, heq] at htri
  change ‖x - K.starProjection x‖ ≤ 2 * ‖(b : E)‖
  change ‖x - K.starProjection x‖ ≤ ‖(b : E)‖ + ‖(b : E)‖ at htri
  linarith
end Preiss
end
section
open MeasureTheory Metric Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
def IsFirstMomentNormalVector (B : MomentCoefficientFamily n) (V : Plane m n)
    (b : V.1ᗮ) : Prop :=
  ∀ x : Euclidean n, B 1 1 (fun _ => x) = 2 * inner ℝ (b : Euclidean n) x
theorem exists_firstMomentNormalVector_of_restrict_eq_zero
    (B : MomentCoefficientFamily n) (V : Plane m n)
    (hzero : ∀ u : V.1, B 1 1 (fun _ => (u : Euclidean n)) = 0) :
    ∃ b : V.1ᗮ, IsFirstMomentNormalVector B V b := by
  let A : Euclidean n →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (Euclidean n) ℝ (B 1 1)
  have hA (x : Euclidean n) : A x = B 1 1 (fun _ => x) := by
    dsimp only [A]
    rw [continuousMultilinearCurryFin1_apply]
    congr 1
  let L : Euclidean n →L[ℝ] ℝ := (1 / 2 : ℝ) • A
  have hL : ∀ x ∈ V.1, L x = 0 := by
    intro x hx
    have hz := hzero ⟨x, hx⟩
    simp only [L, ContinuousLinearMap.smul_apply, smul_eq_mul, hA, hz, mul_zero]
  obtain ⟨b, hb⟩ := exists_orthogonal_representative V.1 L hL
  refine ⟨b, ?_⟩
  intro x
  have h := hb x
  simp only [L, ContinuousLinearMap.smul_apply, smul_eq_mul, hA] at h
  linarith
theorem evenMomentCoefficient_eq_projection_norm
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (j : ℕ) (hj : 0 < j) (x : Euclidean n) :
    B (2 * j) j (fun _ => x) = ‖proj V x‖ ^ (2 * j) := by
  obtain ⟨hreg, _, r, hr, hrinf, hlim⟩ := hV
  have hν (i : ℕ) := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i)
  have hmoment := (blowdown_gaussianMoment_even_limit μ hm hμ B hB j hj).comp hrinf
  have heval := ((ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (2*j) => Euclidean n) ℝ (fun _ => x)).continuous.tendsto
      ((j.factorial : ℝ)⁻¹ • B (2*j) j)).comp hmoment
  have hvague := vague_gaussianMomentForm_apply hm _ (unitFlat V) hν
    (isUnitUniform_unitFlat V) hlim (2*j) 1 zero_lt_one (fun _ => x)
  have heq := tendsto_nhds_unique heval hvague
  simp only [ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul,
    flat_gaussianMoment_diagonal V j 1 zero_lt_one x, one_pow, one_mul] at heq
  have hf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_left_cancel₀ (inv_ne_zero hf)
  simpa only [div_eq_mul_inv, mul_comm] using heq
theorem oddMomentCoefficient_restrict_plane_eq_zero
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (j : ℕ) (hj : 0 < j) (u : Fin (2 * j - 1) → V.1) :
    B (2 * j - 1) j (fun i => (u i : Euclidean n)) = 0 := by
  classical
  let d := 2*j-1
  have hdpos : 0 < d := by dsimp [d]; omega
  have hdsucc : d+1 = 2*j := by dsimp [d]; omega
  let A : (k : ℕ) → MomentForm n k := fun k => if k = 0 then 0 else B k j
  have hpoly (z : Euclidean n) (hz : z ∈ μ.support) :
      0 ≤ ∑ k ∈ Finset.range (d+1), A k (fun _ => z) := by
    have hsum := sum_gaussianMomentCoefficient_eq_norm_pow μ hm hμ B hB j hj z hz
    have heven := evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV j hj z
    have hproj : ‖proj V z‖ ≤ ‖z‖ := V.1.norm_orthogonalProjectionOnto_apply_le z
    have hpow := pow_le_pow_left₀ (norm_nonneg (proj V z)) hproj (2*j)
    rw [← hdsucc, Finset.sum_range_succ] at hsum
    rw [hdsucc, heven] at hsum
    have hshift : (∑ k ∈ Finset.range (d+1), A k (fun _ => z)) =
        ∑ k ∈ Finset.range d, B (k+1) j (fun _ => z) := by
      rw [Finset.sum_range_succ']
      simp [A]
    rw [hshift]
    linarith
  have hnonneg (v : V.1) : 0 ≤ B d j (fun _ => (v : Euclidean n)) := by
    obtain ⟨hreg, _, r, hr, hrinf, hlim⟩ := hV
    have hν (i : ℕ) := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i)
    have hv : (v : Euclidean n) ∈ (unitFlat V).support := by
      rw [unitFlat_support]
      exact v.property
    obtain ⟨y, hmem, hy⟩ := exists_support_sequence_of_vague _ _
      (fun i => (hν i).1) hreg hlim v hv
    have hrescale : ∀ᶠ i in atTop, r i • y i ∈ μ.support := by
      filter_upwards [hmem] with i hi
      rw [dimensionalBlowup_support μ 0 (hr i)] at hi
      obtain ⟨z, hz, hzy⟩ := hi
      rw [← hzy]
      simpa only [sub_zero, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul] using hz
    have h := leading_diagonal_nonneg_of_rescaled_points A d μ.support hpoly
      r hr hrinf y v hy hrescale
    simpa only [A, if_neg hdpos.ne'] using h
  have hdiag (v : V.1) : B d j (fun _ => (v : Euclidean n)) = 0 := by
    have hpos := hnonneg v
    have hneg := hnonneg (-v)
    have hdodd : Odd d := ⟨j-1, by dsimp [d]; omega⟩
    have hmap := (B d j).map_smul_univ (fun _ : Fin d => (-1 : ℝ))
      (fun _ => (v : Euclidean n))
    have heq : B d j (fun _ => (-(v : Euclidean n))) =
        - B d j (fun _ => (v : Euclidean n)) := by
      simpa only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hdodd.neg_one_pow, neg_one_smul] using hmap
    change 0 ≤ B d j (fun _ => (-(v : Euclidean n))) at hneg
    rw [heq] at hneg
    linarith
  let T := (B d j).compContinuousLinearMap (fun _ => V.1.subtypeL)
  have hT : T = 0 := symmetricMultilinear_eq_zero_of_diagonal T
    (fun σ v => hB.1 d j σ (fun i => (v i : Euclidean n))) hdiag
  exact congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin d => V.1) ℝ => f u) hT
theorem exists_firstMomentNormalVector
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V)) :
    ∃ b : V.1ᗮ, IsFirstMomentNormalVector B V b := by
  apply exists_firstMomentNormalVector_of_restrict_eq_zero B V
  intro u
  simpa using oddMomentCoefficient_restrict_plane_eq_zero μ hm hμ B hB V hV
    1 zero_lt_one (fun _ => u)
theorem support_normal_sq_eq_inner
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (x : Euclidean n) (hx : x ∈ μ.support) :
    ‖x - proj V x‖ ^ 2 = 2 * inner ℝ (b : Euclidean n) x ∧
    ‖x - proj V x - (b : Euclidean n)‖ = ‖b‖ ∧
    ‖x - proj V x‖ ≤ 2 * ‖b‖ := by
  have hs := sum_gaussianMomentCoefficient_eq_norm_pow μ hm hμ B hB 1 zero_lt_one x hx
  have he : B 2 1 (fun _ => x) = ‖proj V x‖ ^ 2 := by
    simpa using evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV 1 zero_lt_one x
  norm_num [Finset.sum_range_succ] at hs
  rw [he, hb x] at hs
  exact normal_coordinates_of_quadratic_identity V.1 b x hs
theorem trace_secondMomentCoefficient_normal_eq
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b) :
    bilinearTrace (restrictBilinear (momentBilinear (B 2 2)) V.1ᗮ) = 8 * ‖b‖ ^ 2 := by
  letI : μ.Regular := hμ.1
  have hcyl : ∀ᵐ z ∂μ, ‖V.1ᗮ.starProjection z‖ ^ 2 = 2 * inner ℝ (b : Euclidean n) z := by
    filter_upwards [μ.support_mem_ae] with z hz
    rw [V.1.starProjection_orthogonal_val]
    exact (support_normal_sq_eq_inner μ hm hμ B hB V hV b hb z hz).1
  rw [subspaceTrace_secondCoefficient_of_cylinder μ hm hμ B hB V.1ᗮ b hcyl,
    hb b, real_inner_self_eq_norm_sq]
  change (4 : ℝ) * (2 * ‖b‖^2) = 8 * ‖b‖^2
  ring
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n m : ℕ}
abbrev RigidityOmega (V : Plane m n) := V.1 →L[ℝ] V.1 →L[ℝ] V.1ᗮ
abbrev RigidityAdjustedForm (V : Plane m n) := V.1 →L[ℝ] V.1 →L[ℝ] ℝ
def IsRigidityOmega (B : MomentCoefficientFamily n) (V : Plane m n) (b : V.1ᗮ)
    (ω : RigidityOmega V) : Prop :=
  (∀ u v, ω u v = ω v u) ∧
  ∀ u v : V.1, ∀ w : V.1ᗮ,
    inner ℝ (ω u v) w =
      3 * B 3 2 ![(u : Euclidean n), (v : Euclidean n), (w : Euclidean n)] -
        4 * inner ℝ u v * inner ℝ b w
def IsRigidityAdjustedForm (B : MomentCoefficientFamily n) (V : Plane m n)
    (b : V.1ᗮ) (ω : RigidityOmega V) (A : RigidityAdjustedForm V) : Prop :=
  (∀ u v, A u v = A v u) ∧
  ∀ u v : V.1,
    A u v = B 2 2 ![(u : Euclidean n), (v : Euclidean n)] + inner ℝ (ω u v) b
theorem exists_rigidity_forms_of_symmetry
    (B : MomentCoefficientFamily n) (V : Plane m n) (b : V.1ᗮ)
    (h₃ : ∀ u v w : Euclidean n, B 3 2 ![u,v,w] = B 3 2 ![v,u,w])
    (h₂ : ∀ u v : Euclidean n, B 2 2 ![u,v] = B 2 2 ![v,u]) :
    ∃ ω : RigidityOmega V, IsRigidityOmega B V b ω ∧
      ∃ A : RigidityAdjustedForm V, IsRigidityAdjustedForm B V b ω A := by
  classical
  let R : (Euclidean n →L[ℝ] ℝ) →L[ℝ] V.1ᗮ :=
    (InnerProductSpace.toDual ℝ V.1ᗮ).symm.toContinuousLinearEquiv.toContinuousLinearMap |>.comp
      ((ContinuousLinearMap.compL ℝ V.1ᗮ (Euclidean n) ℝ).flip V.1ᗮ.subtypeL)
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V.1) V.1ᗮ :=
    R.compContinuousMultilinearMap
      ((B 3 2).curryRight.compContinuousLinearMap (fun _ => V.1.subtypeL))
  let C : RigidityOmega V :=
    (continuousMultilinearCurryFin1 ℝ V.1 V.1ᗮ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      T.curryLeft
  have hC (u v : V.1) (w : V.1ᗮ) :
      inner ℝ (C u v) w = B 3 2 ![(u : Euclidean n),(v : Euclidean n),(w : Euclidean n)] := by
    change inner ℝ ((InnerProductSpace.toDual ℝ V.1ᗮ).symm _) w = _
    rw [InnerProductSpace.toDual_symm_apply]
    change B 3 2 _ = B 3 2 _
    congr 1
    ext i
    fin_cases i <;> rfl
  let J : ℝ →L[ℝ] V.1ᗮ := ContinuousLinearMap.toSpanSingleton ℝ b
  let D : RigidityOmega V :=
    ((ContinuousLinearMap.compL ℝ V.1 ℝ V.1ᗮ) J).comp (innerSL ℝ)
  let ω : RigidityOmega V := (3 : ℝ) • C - (4 : ℝ) • D
  have hω (u v : V.1) (w : V.1ᗮ) :
      inner ℝ (ω u v) w =
        3 * B 3 2 ![(u : Euclidean n),(v : Euclidean n),(w : Euclidean n)] -
          4 * inner ℝ u v * inner ℝ b w := by
    change inner ℝ ((3 : ℝ) • C u v - (4 : ℝ) • ((inner ℝ u v) • b)) w = _
    simp only [inner_sub_left, real_inner_smul_left, hC]
    ring
  have hsym (u v : V.1) : ω u v = ω v u := by
    apply ext_inner_right ℝ
    intro w
    rw [hω, hω, h₃, real_inner_comm v u]
  let P : RigidityAdjustedForm V :=
    (continuousMultilinearCurryFin1 ℝ V.1 ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((B 2 2).compContinuousLinearMap (fun _ => V.1.subtypeL)).curryLeft
  have hP (u v : V.1) : P u v = B 2 2 ![(u : Euclidean n),(v : Euclidean n)] := by
    change B 2 2 _ = B 2 2 _
    congr 1
    ext i
    fin_cases i <;> rfl
  let A : RigidityAdjustedForm V := P +
    ((ContinuousLinearMap.compL ℝ V.1 V.1ᗮ ℝ) (innerSL ℝ b)).comp ω
  have hA (u v : V.1) : A u v =
      B 2 2 ![(u : Euclidean n),(v : Euclidean n)] + inner ℝ (ω u v) b := by
    change P u v + inner ℝ b (ω u v) = _
    rw [hP, real_inner_comm b]
  refine ⟨ω, ⟨hsym, hω⟩, A, ?_, hA⟩
  intro u v
  rw [hA, hA, h₂, hsym]
theorem exists_rigidityOmega_and_adjustedForm
    (μ : MeasureTheory.Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b) :
    ∃ ω : RigidityOmega V, IsRigidityOmega B V b ω ∧
      ∃ A : RigidityAdjustedForm V, IsRigidityAdjustedForm B V b ω A := by
  apply exists_rigidity_forms_of_symmetry B V b
  · intro u v w
    have h := hB.1 3 2 (Equiv.swap 0 1) ![u,v,w]
    have heq : ![u,v,w] ∘ Equiv.swap (0 : Fin 3) 1 = ![v,u,w] := by
      funext i
      fin_cases i <;> simp [Function.comp_def, Equiv.swap_apply_def]
    rw [heq] at h
    exact h.symm
  · intro u v
    have h := hB.1 2 2 (Equiv.swap 0 1) ![u,v]
    have heq : ![u,v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v,u] := by
      funext i
      fin_cases i <;> simp [Function.comp_def, Equiv.swap_apply_def]
    rw [heq] at h
    exact h.symm
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
variable {n m : ℕ}
variable (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
  (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
  (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
  (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
include hm hμ hB hV hb
theorem mixed_gaussian_limit_eq_omega (v w : Euclidean n) :
    Tendsto (fun s : ℝ => (8 * s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * (inner ℝ z v) ^ 2 *
        inner ℝ (z - (b : Euclidean n)) w ∂μ)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (3 * B 3 2 ![v, v, w] -
        4 * B 2 1 ![v, v] * inner ℝ (b : Euclidean n) w)) := by
  exact mixed_gaussian_limit_of_moment_expansion μ hm hμ B hB b v w
theorem contracted_gaussian_limit_eq_zero (w : V.1ᗮ) :
    Tendsto (fun s : ℝ => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * ‖proj V z‖ ^ 2 *
        inner ℝ (z - (b : Euclidean n)) (w : Euclidean n) ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  exact contracted_gaussian_limit_eq_zero_of_bounded_tube μ hm hμ B hB V.1 b w (hb w)
    (2*‖b‖) (by positivity) (fun z hz =>
      (support_normal_sq_eq_inner μ hm hμ B hB V hV b hb z hz).2.2)
end Preiss
end
section
namespace Preiss
variable {n m : ℕ}
noncomputable def rigidityError (V : Plane m n) (b : V.1ᗮ)
    (ω : RigidityOmega V) (A : RigidityAdjustedForm V) (z : Euclidean n) : ℝ :=
  A (V.1.orthogonalProjectionOnto z) (V.1.orthogonalProjectionOnto z) +
    inner ℝ (ω (V.1.orthogonalProjectionOnto z) (V.1.orthogonalProjectionOnto z) :
      Euclidean n) (z - proj V z - (b : Euclidean n))
end Preiss
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
theorem normalized_gaussian_inner_mul_limit_on_plane
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V)) (u v : V.1) :
    Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * inner ℝ z (u : Euclidean n) * inner ℝ z (v : Euclidean n) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ u v / 2)) := by
  have hdiag (a : V.1) : Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z (a : Euclidean n))^2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (‖a‖^2 / 2)) := by
    have he : B 2 1 ![(a : Euclidean n),(a : Euclidean n)] = ‖a‖^2 := by
      have hvect : ![(a : Euclidean n),(a : Euclidean n)] = (fun _ : Fin 2 => (a : Euclidean n)) := by
        ext i
        fin_cases i <;> rfl
      rw [hvect]
      have he := evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV 1 zero_lt_one a
      have hv : proj V (a : Euclidean n) = a := by
        exact Submodule.starProjection_eq_self_iff.mpr a.property
      simpa only [show 2*1=2 by rfl, hv, Submodule.norm_coe] using he
    simpa only [he] using normalized_gaussian_inner_sq_limit μ hm hμ B hB a
  have hints : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z (u : Euclidean n)+inner ℝ z (v : Euclidean n))^2 * 1) μ ∧
      Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z (u : Euclidean n))^2 * 1) μ ∧
      Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z (v : Euclidean n))^2 * 1) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ⟨by simpa only [Submodule.coe_add, inner_add_right, mul_one] using
      integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs (u+v),
      by simpa only [mul_one] using integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs u,
      by simpa only [mul_one] using integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs v⟩
  have hsum := hdiag (u+v)
  simp only [Submodule.coe_add, inner_add_right] at hsum
  have ht := tendsto_weighted_integral_mul_of_square_limits μ (𝓝[>] (0 : ℝ))
    (fun s z => Real.exp (-s*‖z‖^2)) (fun s => s/gaussianMass μ s)
    (fun z => inner ℝ z (u : Euclidean n)) (fun z => inner ℝ z (v : Euclidean n)) (fun _ => 1)
    hints _ _ _ (by simpa only [mul_one] using hsum)
    (by simpa only [mul_one] using hdiag u) (by simpa only [mul_one] using hdiag v)
  have he : (‖u+v‖^2 / 2 - ‖u‖^2 / 2 - ‖v‖^2 / 2) / 2 = inner ℝ u v / 2 := by
    rw [norm_add_sq_real]
    ring
  simpa only [mul_one, he] using ht
theorem normalized_gaussian_mixed_limit_rigidityOmega
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω) (u v : V.1) (w : V.1ᗮ) :
    Tendsto (fun s => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * inner ℝ z (u : Euclidean n) * inner ℝ z (v : Euclidean n) *
        inner ℝ (z-(b : Euclidean n)) (w : Euclidean n) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (ω u v) w / 8)) := by
  let p := V.1.orthogonalProjectionOnto
  let q : Euclidean n → V.1ᗮ := fun z => V.1ᗮ.orthogonalProjectionOnto (z-(b : Euclidean n))
  have hint (a : V.1) (w : V.1ᗮ) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ (p z) a)^2 * inner ℝ (q z) w) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [p, q, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using
      integrable_gaussian_inner_sq_centered_unitUniform μ hm hμ s hs b a w
  have hlim (a : V.1) (w : V.1ᗮ) : Tendsto (fun s => (s/gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ (p z) a)^2 * inner ℝ (q z) w ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (ω a a) w / 8)) := by
    have ht := (mixed_gaussian_limit_eq_omega μ hm hμ B hB V hV b hb a w).div_const 8
    have he : B 2 1 ![(a : Euclidean n),(a : Euclidean n)] = inner ℝ a a := by
      have hvect : ![(a : Euclidean n),(a : Euclidean n)] = (fun _ : Fin 2 => (a : Euclidean n)) := by
        ext i
        fin_cases i <;> rfl
      rw [hvect]
      have hv : proj V (a : Euclidean n) = a := Submodule.starProjection_eq_self_iff.mpr a.property
      simpa only [show 2*1=2 by rfl, hv, Submodule.norm_coe, real_inner_self_eq_norm_sq] using
        evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV 1 zero_lt_one a
    have homega := hω.2 a a w
    change inner ℝ (ω a a) w = 3 * B 3 2 ![(a : Euclidean n),(a : Euclidean n),(w : Euclidean n)] -
      4 * inner ℝ a a * inner ℝ (b : Euclidean n) (w : Euclidean n) at homega
    rw [he, ← homega] at ht
    apply ht.congr'
    exact Eventually.of_forall fun s => by
      simp only [p, q, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      ring
  have ht := tendsto_weighted_bilinear_mixed_of_diagonal_limits μ (𝓝[>] (0 : ℝ))
    (fun s z => Real.exp (-s*‖z‖^2)) (fun s => s/gaussianMass μ s) p q ω hω.1 hint hlim u v w
  simpa only [p, q, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] using ht
theorem rigidityOmega_contraction_of_mean_zero_and_error_limit
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω)
    (A : RigidityAdjustedForm V)
    (hmean : (∫ v : V.1, ω v v ∂stdGaussian V.1) = 0)
    (herror : Tendsto (fun s : ℝ => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * rigidityError V b ω A z ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    (∫ v : V.1, ‖ω v v‖^2 ∂stdGaussian V.1) =
      -8 * ∫ v : V.1, A v v ∂stdGaussian V.1 := by
  classical
  let e := stdOrthonormalBasis ℝ V.1
  let f := stdOrthonormalBasis ℝ V.1ᗮ
  let p := V.1.orthogonalProjectionOnto
  let q : Euclidean n → V.1ᗮ := fun z => V.1ᗮ.orthogonalProjectionOnto (z-(b : Euclidean n))
  have hint₂ (u v : V.1) (s : ℝ) (hs : 0 < s) : Integrable
      (fun z => Real.exp (-s*‖z‖^2) * inner ℝ z (u : Euclidean n) * inner ℝ z (v : Euclidean n)) μ := by
    have h := integrable_weighted_mul_of_squares μ (fun z => Real.exp (-s*‖z‖^2))
      (fun z => inner ℝ z (u : Euclidean n)) (fun z => inner ℝ z (v : Euclidean n)) (fun _ => 1)
      (by simpa only [inner_add_right, mul_one] using
        integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs ((u : Euclidean n)+v))
      (by simpa only [mul_one] using integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs u)
      (by simpa only [mul_one] using integrable_gaussian_inner_sq_unitUniform μ hm hμ s hs v)
    simpa only [mul_one] using h
  have hint₃ (u v : V.1) (w : V.1ᗮ) (s : ℝ) (hs : 0 < s) : Integrable
      (fun z => Real.exp (-s*‖z‖^2) * inner ℝ z (u : Euclidean n) * inner ℝ z (v : Euclidean n) *
        inner ℝ (z-(b : Euclidean n)) (w : Euclidean n)) μ := by
    apply integrable_weighted_mul_of_squares
    · simpa only [inner_add_right] using
        integrable_gaussian_inner_sq_centered_unitUniform μ hm hμ s hs b ((u : Euclidean n)+v) w
    · exact integrable_gaussian_inner_sq_centered_unitUniform μ hm hμ s hs b u w
    · exact integrable_gaussian_inner_sq_centered_unitUniform μ hm hμ s hs b v w
  apply gaussian_bilinear_contraction_of_weighted_moment_limits e f μ (𝓝[>] (0 : ℝ))
    (fun s z => Real.exp (-s*‖z‖^2)) (fun s => s/gaussianMass μ s) p q A ω hω.1 hmean
  · intro i j
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [p, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm (e i : Euclidean n), real_inner_comm (e j : Euclidean n), mul_assoc] using
      hint₂ (e i) (e j) s hs
  · intro i j
    simpa only [p, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm (e i : Euclidean n), real_inner_comm (e j : Euclidean n), mul_assoc] using
      normalized_gaussian_inner_mul_limit_on_plane μ hm hμ B hB V hV (e i) (e j)
  · intro i j
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [p, q, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm (e i : Euclidean n), real_inner_comm (e j : Euclidean n),
      real_inner_comm (ω (e i) (e j) : Euclidean n), mul_assoc] using
      hint₃ (e i) (e j) (ω (e i) (e j)) s hs
  · intro i j
    simpa only [p, q, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      real_inner_comm (e i : Euclidean n), real_inner_comm (e j : Euclidean n),
      real_inner_comm (ω (e i) (e j) : Euclidean n), mul_assoc,
      real_inner_self_eq_norm_sq] using
      normalized_gaussian_mixed_limit_rigidityOmega μ hm hμ B hB V hV b hb ω hω
        (e i) (e j) (ω (e i) (e j))
  · have heq (z : Euclidean n) :
        A (p z) (p z) + inner ℝ (ω (p z) (p z)) (q z) = rigidityError V b ω A z := by
      dsimp only [q, rigidityError, p]
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      have hz : inner ℝ (ω (V.1.orthogonalProjectionOnto z) (V.1.orthogonalProjectionOnto z) : Euclidean n)
          (proj V z) = 0 := V.1.inner_left_of_mem_orthogonal
            (V.1.orthogonalProjectionOnto z).property (ω _ _).property
      simp only [inner_sub_right, hz, sub_zero]
    simpa only [heq] using herror
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
theorem sum_mixed_gaussian_eq_projected
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (K : Submodule ℝ (Euclidean n)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ K) (b w : Euclidean n) (s : ℝ) (hs : 0 < s) :
    (∑ i, (8*s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2 * inner ℝ (z-b) w ∂μ) =
      8 * ((s / gaussianMass μ s) *
        ∫ z, Real.exp (-s*‖z‖^2) * ‖K.starProjection z‖^2 * inner ℝ (z-b) w ∂μ) := by
  classical
  have hint (i : ι) : Integrable
      (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2 * inner ℝ (z-b) w) μ := by
    have h₃ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => Euclidean n) ℝ
      ![(e i : Euclidean n),(e i : Euclidean n),w]).integrable_comp
      (integrable_gaussianMomentKernel μ hm hμ 3 s hs)
    have h₂ := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euclidean n) ℝ
      ![(e i : Euclidean n),(e i : Euclidean n)]).integrable_comp
      (integrable_gaussianMomentKernel μ hm hμ 2 s hs)
    have hi₃ : Integrable (fun z => Real.exp (-s*‖z‖^2) *
        (inner ℝ z (e i : Euclidean n))^2 * inner ℝ z w) μ := by
      simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
        Fin.prod_univ_three, pow_two, mul_assoc] using h₃
    have hi₂ : Integrable (fun z => Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2) μ := by
      simpa [Function.comp_def, ContinuousMultilinearMap.smul_apply, momentKernel_apply,
        Fin.prod_univ_two, pow_two, mul_assoc] using h₂
    apply (hi₃.sub (hi₂.mul_const (inner ℝ b w))).congr
    exact Eventually.of_forall fun z => by
      simp only [Pi.sub_apply, inner_sub_left, mul_sub]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hint i)]
  have hsq (z : Euclidean n) : (∑ i, (inner ℝ z (e i : Euclidean n))^2) = ‖K.starProjection z‖^2 := by
    simpa only [K.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.starProjection_apply, Submodule.norm_coe] using
      e.sum_sq_inner_left (K.orthogonalProjectionOnto z)
  have hsum (z : Euclidean n) :
      (∑ i, Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2 * inner ℝ (z-b) w) =
      Real.exp (-s*‖z‖^2) * ‖K.starProjection z‖^2 * inner ℝ (z-b) w := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsq]
  simp_rw [hsum]
  ring
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Preiss
theorem gaussian_integral_bilinear_eq_basis_sum
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] F) :
    (∫ v, A v v ∂stdGaussian E) = ∑ i, A (e i) (e i) := by
  apply ext_inner_left ℝ
  intro w
  let L : F →L[ℝ] ℝ := innerSL ℝ w
  let B : E →L[ℝ] E →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ E F ℝ) L).comp A
  change L (∫ v, A v v ∂stdGaussian E) = L (∑ i, A (e i) (e i))
  rw [← L.integral_comp_comm (integrable_gaussian_bilinear_diagonal A), map_sum]
  change (∫ v, B v v ∂stdGaussian E) = ∑ i, B (e i) (e i)
  rw [gaussian_integral_bilinear_eq_trace, bilinearTrace_eq_sum_diagonal B e]
theorem gaussian_integral_inner_bilinear_eq_zero_of_mean_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E →L[ℝ] F)
    (hmean : (∫ v, A v v ∂stdGaussian E) = 0) (w : F) :
    (∫ v, inner ℝ (A v v) w ∂stdGaussian E) = 0 := by
  have h := (innerSL ℝ w).integral_comp_comm (integrable_gaussian_bilinear_diagonal A)
  rw [hmean] at h
  simpa only [innerSL_apply_apply, map_zero, real_inner_comm] using h
theorem gaussian_integral_bilinear_eq_trace_of_mean_zero_correction
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D A : E →L[ℝ] E →L[ℝ] ℝ) (Ω : E →L[ℝ] E →L[ℝ] F)
    (hmean : (∫ v, Ω v v ∂stdGaussian E) = 0) (b : F)
    (hA : ∀ u v, A u v = D u v + inner ℝ (Ω u v) b) :
    bilinearTrace D = ∫ v, A v v ∂stdGaussian E := by
  have hinner : Integrable (fun u => inner ℝ (Ω u u) b) (stdGaussian E) := by
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ b).integrable_comp (integrable_gaussian_bilinear_diagonal Ω)
  have hz := gaussian_integral_inner_bilinear_eq_zero_of_mean_zero Ω hmean b
  calc
    bilinearTrace D = ∫ u, D u u ∂stdGaussian E :=
      (gaussian_integral_bilinear_eq_trace D).symm
    _ = (∫ u, D u u ∂stdGaussian E) + ∫ u, inner ℝ (Ω u u) b ∂stdGaussian E := by
      rw [hz, add_zero]
    _ = ∫ u, D u u + inner ℝ (Ω u u) b ∂stdGaussian E :=
      (integral_add (integrable_gaussian_bilinear_diagonal D) hinner).symm
    _ = ∫ u, A u u ∂stdGaussian E := by simp_rw [hA]
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
theorem integral_rigidityOmega_eq_zero
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω) :
    (∫ v : V.1, ω v v ∂stdGaussian V.1) = 0 := by
  classical
  let e := stdOrthonormalBasis ℝ V.1
  have hB21 (u : V.1) : B 2 1 ![(u : Euclidean n),(u : Euclidean n)] = inner ℝ u u := by
    have h := evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV 1 (by decide) u
    have hu : ![(u : Euclidean n),(u : Euclidean n)] = (fun _ : Fin 2 => (u : Euclidean n)) := by
      funext i
      fin_cases i <;> rfl
    rw [hu]
    simpa [proj, real_inner_self_eq_norm_sq] using h
  apply ext_inner_right ℝ
  intro w
  rw [inner_zero_left, gaussian_integral_bilinear_eq_basis_sum e ω, sum_inner]
  have hlim := tendsto_finset_sum Finset.univ (fun i _ => show
      Tendsto (fun s => (8*s / gaussianMass μ s) *
        ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2 *
          inner ℝ (z-(b : Euclidean n)) (w : Euclidean n) ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (ω (e i) (e i)) w)) from by
    rw [hω.2]
    simpa only [hB21, Submodule.coe_inner] using
      mixed_gaussian_limit_eq_omega μ hm hμ B hB V hV b hb (e i) w)
  have hz : Tendsto (fun s => ∑ i, (8*s / gaussianMass μ s) *
      ∫ z, Real.exp (-s*‖z‖^2) * (inner ℝ z (e i : Euclidean n))^2 *
        inner ℝ (z-(b : Euclidean n)) (w : Euclidean n) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (contracted_gaussian_limit_eq_zero μ hm hμ B hB V hV b hb w).const_mul 8
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (sum_mixed_gaussian_eq_projected μ hm hμ V.1 e b w s hs).symm
  exact tendsto_nhds_unique hlim hz
theorem trace_tangent_eq_integral_adjustedForm
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω)
    (A : RigidityAdjustedForm V) (hA : IsRigidityAdjustedForm B V b ω A) :
    bilinearTrace (restrictBilinear (momentBilinear (B 2 2)) V.1) =
      ∫ v : V.1, A v v ∂stdGaussian V.1 := by
  let D := restrictBilinear (momentBilinear (B 2 2)) V.1
  apply gaussian_integral_bilinear_eq_trace_of_mean_zero_correction D A ω
    (integral_rigidityOmega_eq_zero μ hm hμ B hB V hV b hb ω hω) b
  intro u v
  rw [hA.2]
  congr 1
  change B 2 2 ![(u : Euclidean n),(v : Euclidean n)] =
    B 2 2 (Fin.cons (u : Euclidean n) (fun _ => (v : Euclidean n)))
  congr 1
  ext i
  fin_cases i <;> rfl
end Preiss
end
section
open MeasureTheory ProbabilityTheory
namespace Preiss
theorem quadratic_lower_bound_of_square_upper
    (d q t : ℝ) (hd : 0 < d) (hq : 0 ≤ q)
    (h : (1+2/d)*t^2 ≤ -8*q*t) :
    -8*d*q/(d+2) ≤ t := by
  apply (div_le_iff₀ (by linarith : 0 < d+2)).mpr
  have hmul := mul_le_mul_of_nonneg_left h hd.le
  have hfac : d*(1+2/d)=d+2 := by field_simp <;> ring
  rw [← mul_assoc, hfac] at hmul
  have hquad : (d+2)*t^2 ≤ -8*d*q*t := by nlinarith [hmul]
  by_contra hn
  have ht : t*(d+2) < -8*d*q := lt_of_not_ge hn
  have ht0 : t < 0 := by nlinarith
  have hp : 0 < t*(t*(d+2)+8*d*q) := mul_pos_of_neg_of_neg ht0 (by linarith)
  nlinarith
theorem gaussian_bilinear_integral_lower_bound_of_square_upper
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u v, A u v = A v u)
    (hd : 0 < Module.finrank ℝ E) (q : ℝ) (hq : 0 ≤ q)
    (hupper : (∫ v, (A v v)^2 ∂stdGaussian E) ≤
      -8*q*(∫ v, A v v ∂stdGaussian E)) :
    -8*(Module.finrank ℝ E : ℝ)*q/((Module.finrank ℝ E : ℝ)+2) ≤
      ∫ v, A v v ∂stdGaussian E := by
  rw [gaussian_integral_bilinear_eq_trace] at hupper ⊢
  exact quadratic_lower_bound_of_square_upper _ _ _ (by exact_mod_cast hd) hq
    ((gaussian_integral_bilinear_sq_ge_trace_sq A hsym hd).trans hupper)
end Preiss
end
section
open MeasureTheory ProbabilityTheory
namespace Preiss
theorem gaussian_quadratic_bounds_of_mean_square_identity
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : ∀ u v, A u v = A v u)
    (ω : E →L[ℝ] E →L[ℝ] F) (hd : 0 < Module.finrank ℝ E)
    (q : ℝ) (hq : 0 ≤ q)
    (hpoint : ∀ v, (A v v)^2 ≤ q * ‖ω v v‖^2)
    (hmean : (∫ v, ‖ω v v‖^2 ∂stdGaussian E) =
      -8*(∫ v, A v v ∂stdGaussian E)) :
    (∫ v, (A v v)^2 ∂stdGaussian E) ≤ -8*q*(∫ v, A v v ∂stdGaussian E) ∧
    -8*(Module.finrank ℝ E : ℝ)*q/((Module.finrank ℝ E : ℝ)+2) ≤
      ∫ v, A v v ∂stdGaussian E := by
  have hAint : Integrable (fun v => (A v v)^2) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_gaussian_norm_sq_bilinear A
  have hωint := (integrable_gaussian_norm_sq_bilinear ω).const_mul q
  have h := integral_mono_ae hAint hωint (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul, hmean] at h
  have hupper : (∫ v, (A v v)^2 ∂stdGaussian E) ≤
      -8*q*(∫ v, A v v ∂stdGaussian E) := by nlinarith [h]
  exact ⟨hupper, gaussian_bilinear_integral_lower_bound_of_square_upper A hA hd q hq hupper⟩
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem bilinearTrace_eq_restrict_add_orthogonal
    (A : E →L[ℝ] E →L[ℝ] ℝ) (U : Submodule ℝ E) :
    bilinearTrace A = bilinearTrace (restrictBilinear A U) +
      bilinearTrace (restrictBilinear A Uᗮ) := by
  classical
  let e := stdOrthonormalBasis ℝ U
  let f := stdOrthonormalBasis ℝ Uᗮ
  let b := (e.prod f).map U.orthogonalDecomposition.symm
  rw [bilinearTrace_eq_sum_diagonal A b,
    bilinearTrace_eq_sum_diagonal _ e, bilinearTrace_eq_sum_diagonal _ f]
  simp only [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hbi : b (Sum.inl i) = (e i : E) := by simp [b]
    rw [hbi]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    have hbi : b (Sum.inr i) = (f i : E) := by simp [b]
    rw [hbi]
    rfl
end Preiss
end
section
open MeasureTheory
namespace Preiss
theorem integral_norm_pow_mul_gaussian_le_halfMass
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (k : ℕ) (hk : 0 < k) (s : ℝ) (hs : 0 < s)
    (hint : Integrable (fun z => ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2)) μ)
    (hhalf : Integrable (fun z => Real.exp (-(s / 2) * ‖z‖ ^ 2)) μ) :
    (∫ z, ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
      ((k : ℝ) / s) ^ ((k : ℝ) / 2) * ∫ z, Real.exp (-(s / 2) * ‖z‖ ^ 2) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hint (hhalf.const_mul _)
  intro z
  have he : Real.exp (-s * ‖z‖ ^ 2) =
      Real.exp (-(s / 2) * ‖z‖ ^ 2) * Real.exp (-(s / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_mul_gaussian_half_le (norm_nonneg z) hs k hk)
    (Real.exp_pos _).le
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {m n : ℕ}
theorem gaussianMass_half_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (s : ℝ) (hs : 0 < s) :
    gaussianMass μ (s / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) * gaussianMass μ s := by
  rw [gaussianMass_unitUniform μ hm hμ (s/2) (half_pos hs),
    gaussianMass_unitUniform μ hm hμ s hs,
    Real.div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  ring
theorem integral_norm_pow_mul_gaussian_le_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (k : ℕ) (hk : 0 < k)
    (s : ℝ) (hs : 0 < s) :
    (∫ z, ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) *
        s ^ (-((k : ℝ) / 2)) * gaussianMass μ s := by
  have hint (j : ℕ) (a : ℝ) (ha : 0 < a) :=
    integrable_norm_pow_mul_gaussian_of_polynomial_growth μ hμ.1 1 (m : ℝ)
      (IsUnitUniform.hasPolynomialGrowthBound μ hμ) j a ha
  have hhalf : Integrable (fun z : Euclidean n => Real.exp (-(s/2) * ‖z‖ ^ 2)) μ := by
    simpa only [pow_zero, one_mul] using hint 0 (s/2) (half_pos hs)
  have h := integral_norm_pow_mul_gaussian_le_halfMass μ k hk s hs (hint k s hs) hhalf
  change _ ≤ ((k : ℝ) / s) ^ ((k : ℝ) / 2) * gaussianMass μ (s/2) at h
  apply h.trans_eq
  rw [gaussianMass_half_unitUniform μ hm hμ s hs,
    Real.div_rpow (Nat.cast_nonneg k) hs.le, Real.rpow_neg hs.le]
  ring
theorem normalized_gaussian_norm_pow_le_unitUniform (μ : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ) (k : ℕ) (hk : 0 < k)
    (s : ℝ) (hs : 0 < s) :
    (∫ z, ‖z‖ ^ k * Real.exp (-s * ‖z‖ ^ 2) ∂μ) / gaussianMass μ s ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * (k : ℝ) ^ ((k : ℝ) / 2) *
        s ^ (-((k : ℝ) / 2)) := by
  have hmass : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  exact (div_le_iff₀ hmass).mpr
    (integral_norm_pow_mul_gaussian_le_unitUniform μ hm hμ k hk s hs)
end Preiss
end
section
open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {n : ℕ}
theorem gaussianMomentCoefficient_map_eq_zero_of_lt_growth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n)
    (hB : IsMomentExpansion μ B) (k : ℕ) (hk : 0 < k)
    (L : MomentForm n k →L[ℝ] F) {a : ℝ}
    (hbound : IsBigO (𝓝[>] (0 : ℝ)) (fun s => L (gaussianMomentForm μ k s))
      (fun s : ℝ => s^a)) (j : ℕ) (hj : 0 < j) (hja : (j : ℝ) < a) :
    L (B k j) = 0 := by
  have hexp (q : ℕ) (hq : 0 < q) : IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => L (gaussianMomentForm μ k s) -
        ∑ i ∈ Finset.range q, s^(i+1) • (((i+1).factorial : ℝ)⁻¹ • L (B k (i+1))))
      (fun s : ℝ => s^q) := by
    have h := (ContinuousLinearMap.isBigO_comp (𝕜₂ := ℝ) (𝕜₃ := ℝ)
      (F := MomentForm n k) (G := F) L
      (fun s => gaussianMomentForm μ k s - momentTaylorPolynomial B k q s)
      (𝓝[>] (0 : ℝ))).trans_isLittleO (hB.2 k hk q hq)
    simpa only [map_sub, momentTaylorPolynomial, map_sum, map_smul,
      div_eq_mul_inv, mul_smul] using h
  have hz := taylorCoefficient_eq_zero_of_lt_growth
    (fun s => L (gaussianMomentForm μ k s))
    (fun j => (j.factorial : ℝ)⁻¹ • L (B k j)) hbound hexp j hj hja
  exact (smul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
theorem gaussianMomentCoefficient_apply_eq_zero_of_lt_growth
    (μ : Measure (Euclidean n)) (B : MomentCoefficientFamily n)
    (hB : IsMomentExpansion μ B) (k : ℕ) (hk : 0 < k)
    (u : Fin k → Euclidean n) {a : ℝ}
    (hbound : IsBigO (𝓝[>] (0 : ℝ)) (fun s => gaussianMomentForm μ k s u)
      (fun s : ℝ => s^a)) (j : ℕ) (hj : 0 < j) (hja : (j : ℝ) < a) :
    B k j u = 0 := by
  exact gaussianMomentCoefficient_map_eq_zero_of_lt_growth μ B hB k hk
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Euclidean n) ℝ u)
    hbound j hj hja
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators
variable {n m : ℕ}
theorem gaussianMomentForm_apply_isBigO_of_product_bound
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (k d : ℕ) (u : Fin k → Euclidean n) (C : ℝ) (hC : 0 ≤ C)
    (hprod : ∀ᵐ z ∂μ, |∏ i, inner ℝ z (u i)| ≤ C * ‖z‖^d) :
    IsBigO (𝓝[>] (0 : ℝ)) (fun s => gaussianMomentForm μ k s u)
      (fun s : ℝ => s^((k : ℝ)-(d : ℝ)/2)) := by
  have hmass (s : ℝ) (hs : 0 < s) : 0 < gaussianMass μ s := by
    rw [gaussianMass_unitUniform μ hm hμ s hs]
    exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
  obtain ⟨D, hD, hnorm⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 < s →
      (∫ z, ‖z‖^d * Real.exp (-s*‖z‖^2) ∂μ) / gaussianMass μ s ≤
        D * s^(-((d : ℝ)/2)) := by
    by_cases hd : d = 0
    · subst d
      refine ⟨1, zero_le_one, fun s hs => ?_⟩
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero]
      change gaussianMass μ s / gaussianMass μ s ≤ 1
      exact (div_self (hmass s hs).ne').le
    · refine ⟨(2 : ℝ)^((m : ℝ)/2) * (d : ℝ)^((d : ℝ)/2), by positivity, ?_⟩
      intro s hs
      exact normalized_gaussian_norm_pow_le_unitUniform μ hm hμ d
        (Nat.pos_of_ne_zero hd) s hs
  apply IsBigO.of_bound ((2 : ℝ)^k / (k.factorial : ℝ) * C * D)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hspos : 0 < s := hs
  have hgrowth := IsUnitUniform.hasPolynomialGrowthBound μ hμ
  have hintd := integrable_norm_pow_mul_gaussian_of_polynomial_growth μ hμ.1
    1 (m : ℝ) hgrowth d s hspos
  have hIntegral : ‖∫ z, (∏ i, inner ℝ z (u i)) * Real.exp (-s*‖z‖^2) ∂μ‖ ≤
      C * ∫ z, ‖z‖^d * Real.exp (-s*‖z‖^2) ∂μ := by
    calc
      _ ≤ ∫ z, ‖(∏ i, inner ℝ z (u i)) * Real.exp (-s*‖z‖^2)‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ z, C * (‖z‖^d * Real.exp (-s*‖z‖^2)) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          (hintd.const_mul C)
        filter_upwards [hprod] with z hz
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
          using mul_le_mul_of_nonneg_right hz (Real.exp_pos (-s*‖z‖^2)).le
      _ = _ := integral_const_mul _ _
  have hcoef : 0 ≤ (2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹ := by
    have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hM := hmass s hspos
    positivity
  have hbound : ‖gaussianMomentForm μ k s u‖ ≤
      ((2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹) *
        (C * ∫ z, ‖z‖^d * Real.exp (-s*‖z‖^2) ∂μ) := by
    rw [gaussianMomentForm_apply μ k s (integrable_gaussianMomentKernel μ hm hμ k s hspos)]
    unfold gaussianMoment
    change ‖((2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹) *
      (∫ z, (∏ i, inner ℝ z (u i)) * Real.exp (-s*‖z‖^2) ∂μ)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left hIntegral hcoef
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hspos.le _)]
  calc
    _ ≤ ((2*s)^k / (k.factorial : ℝ) * (gaussianMass μ s)⁻¹) *
        (C * ∫ z, ‖z‖^d * Real.exp (-s*‖z‖^2) ∂μ) := hbound
    _ = ((2*s)^k / (k.factorial : ℝ) * C) *
        ((∫ z, ‖z‖^d * Real.exp (-s*‖z‖^2) ∂μ) / gaussianMass μ s) := by ring
    _ ≤ ((2*s)^k / (k.factorial : ℝ) * C) * (D * s^(-((d : ℝ)/2))) :=
      mul_le_mul_of_nonneg_left (hnorm s hspos) (by positivity)
    _ = ((2 : ℝ)^k / (k.factorial : ℝ) * C * D) *
        (s^(k : ℝ) * s^(-((d : ℝ)/2))) := by rw [Real.rpow_natCast, mul_pow]; ring
    _ = _ := by rw [← Real.rpow_add hspos]; congr 2 <;> ring
theorem thirdMomentCoefficient_two_normal_eq_zero_of_bounded_tube
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (K : Submodule ℝ (Euclidean n)) (R : ℝ) (hR : 0 ≤ R)
    (hsupport : ∀ z ∈ μ.support, ‖z - K.starProjection z‖ ≤ R)
    (v : Euclidean n) (w : Kᗮ) : B 3 2 ![v, (w : Euclidean n), (w : Euclidean n)] = 0 := by
  have hw (z : Euclidean n) (hz : z ∈ μ.support) :
      |inner ℝ z (w : Euclidean n)| ≤ R * ‖w‖ := by
    have hzero : inner ℝ (K.starProjection z) (w : Euclidean n) = 0 :=
      K.inner_right_of_mem_orthogonal (K.orthogonalProjectionOnto z).property w.property
    have heq : inner ℝ z (w : Euclidean n) =
        inner ℝ (z - K.starProjection z) (w : Euclidean n) := by
      rw [inner_sub_left, hzero, sub_zero]
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hsupport z hz) (norm_nonneg _))
  have hprod : ∀ᵐ z ∂μ,
      |∏ i : Fin 3, inner ℝ z (![v, (w : Euclidean n), (w : Euclidean n)] i)| ≤
        (‖v‖ * (R * ‖w‖)^2) * ‖z‖^1 := by
    filter_upwards [μ.support_mem_ae] with z hz
    calc
      _ = |inner ℝ z v| * |inner ℝ z (w : Euclidean n)|^2 := by
        simp [Fin.prod_univ_three, abs_mul, pow_two, mul_assoc]
      _ ≤ (‖z‖ * ‖v‖) * (R * ‖w‖)^2 := by
        gcongr
        · exact abs_real_inner_le_norm z v
        · exact hw z hz
      _ = _ := by ring
  have hbound := gaussianMomentForm_apply_isBigO_of_product_bound μ hm hμ 3 1
    ![v, (w : Euclidean n), (w : Euclidean n)] (‖v‖ * (R * ‖w‖)^2)
    (by positivity) hprod
  exact gaussianMomentCoefficient_apply_eq_zero_of_lt_growth μ B hB 3 (by decide)
    ![v, (w : Euclidean n), (w : Euclidean n)] hbound 2 (by decide) (by norm_num)
end Preiss
end
section
namespace Preiss
open MeasureTheory
variable {n m : ℕ}
variable (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
  (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
  (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
include hm hμ hB hV
theorem thirdMomentCoefficient_normal_vanishes (v : V.1) (w : V.1ᗮ) :
    B 3 2 ![(v : Euclidean n), (v : Euclidean n), (v : Euclidean n)] = 0 ∧
    B 3 2 ![(v : Euclidean n), (w : Euclidean n), (w : Euclidean n)] = 0 ∧
    B 3 2 ![(w : Euclidean n), (w : Euclidean n), (w : Euclidean n)] = 0 := by
  obtain ⟨b, hb⟩ := exists_firstMomentNormalVector μ hm hμ B hB V hV
  have htube (z : Euclidean n) (hz : z ∈ μ.support) :
      ‖z - V.1.starProjection z‖ ≤ 2 * ‖b‖ :=
    (support_normal_sq_eq_inner μ hm hμ B hB V hV b hb z hz).2.2
  refine ⟨?_, thirdMomentCoefficient_two_normal_eq_zero_of_bounded_tube
    μ hm hμ B hB V.1 (2 * ‖b‖) (by positivity) htube v w,
    thirdMomentCoefficient_two_normal_eq_zero_of_bounded_tube
    μ hm hμ B hB V.1 (2 * ‖b‖) (by positivity) htube w w⟩
  have h := oddMomentCoefficient_restrict_plane_eq_zero μ hm hμ B hB V hV
    2 (by decide) (fun _ => v)
  convert h using 1
  congr 1
  ext i
  fin_cases i <;> rfl
theorem fourth_order_support_identity (z : Euclidean n) (hz : z ∈ μ.support) :
    B 1 2 (fun _ => z) + B 2 2 ![z, z] +
      3 * B 3 2 ![proj V z, proj V z, z - proj V z] =
      ‖z - proj V z‖ ^ 4 + 2 * ‖proj V z‖ ^ 2 * ‖z - proj V z‖ ^ 2 := by
  let v : V.1 := V.1.orthogonalProjectionOnto z
  let w : V.1ᗮ := ⟨z - proj V z, V.1.sub_starProjection_mem_orthogonal z⟩
  obtain ⟨hplane, htwo, hnormal⟩ :=
    thirdMomentCoefficient_normal_vanishes μ hm hμ B hB V hV v w
  have hcube := symmetricTrilinear_diagonal_add (B 3 2) (hB.1 3 2)
    (proj V z) (z - proj V z)
  have hsplit : proj V z + (z - proj V z) = z := by abel
  rw [hsplit] at hcube
  change B 3 2 ![proj V z, proj V z, proj V z] = 0 at hplane
  change B 3 2 ![proj V z, z - proj V z, z - proj V z] = 0 at htwo
  change B 3 2 ![z - proj V z, z - proj V z, z - proj V z] = 0 at hnormal
  rw [hplane, htwo, hnormal] at hcube
  simp only [mul_zero, add_zero, zero_add] at hcube
  have hsum := sum_gaussianMomentCoefficient_eq_norm_pow μ hm hμ B hB 2 (by decide) z hz
  have heven := evenMomentCoefficient_eq_projection_norm μ hm hμ B hB V hV 2 (by decide) z
  norm_num [Finset.sum_range_succ] at hsum heven
  have hdiag₂ : B 2 2 (fun _ => z) = B 2 2 ![z,z] := by
    congr 1
    ext i
    fin_cases i <;> rfl
  have hdiag₃ : B 3 2 (fun _ => z) = B 3 2 ![z,z,z] := by
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [heven, hdiag₂, hdiag₃, hcube] at hsum
  have hnorm := Submodule.norm_sq_eq_add_norm_sq_starProjection z V.1
  rw [V.1.starProjection_orthogonal_val] at hnorm
  change ‖z‖^2 = ‖proj V z‖^2 + ‖z-proj V z‖^2 at hnorm
  have hfour : ‖z‖^4 = ‖proj V z‖^4 +
      2 * ‖proj V z‖^2 * ‖z-proj V z‖^2 + ‖z-proj V z‖^4 := by
    calc
      _ = (‖z‖^2)^2 := by ring
      _ = _ := by rw [hnorm]; ring
  linarith
end Preiss
end
section
namespace Preiss
theorem norm_bilinear_diagonal_sub_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : E →L[ℝ] E →L[ℝ] F) (z p : E) :
    ‖Q z z - Q p p‖ ≤ ‖Q‖ * ‖z-p‖ * (‖z‖+‖p‖) := by
  have heq : Q z z - Q p p = Q (z-p) z + Q p (z-p) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [heq]
  calc
    _ ≤ ‖Q (z-p) z‖ + ‖Q p (z-p)‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖z-p‖ * ‖z‖ + ‖Q‖ * ‖p‖ * ‖z-p‖ :=
      add_le_add (Q.le_opNorm₂ (z-p) z) (Q.le_opNorm₂ p (z-p))
    _ = _ := by ring
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n m : ℕ}
theorem rigidityError_eq_coefficient_remainder
    (B : MomentCoefficientFamily n) (V : Plane m n) (b : V.1ᗮ)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω)
    (A : RigidityAdjustedForm V) (hA : IsRigidityAdjustedForm B V b ω A)
    (z : Euclidean n)
    (hnormal : ‖z-proj V z‖^2 = 2 * inner ℝ (b : Euclidean n) z)
    (hfour : B 1 2 (fun _ => z) + B 2 2 ![z,z] +
      3 * B 3 2 ![proj V z,proj V z,z-proj V z] =
        ‖z-proj V z‖^4 + 2*‖proj V z‖^2*‖z-proj V z‖^2) :
    rigidityError V b ω A z = ‖z-proj V z‖^4 - B 1 2 (fun _ => z) -
      (B 2 2 ![z,z] - B 2 2 ![proj V z,proj V z]) := by
  let p : V.1 := V.1.orthogonalProjectionOnto z
  let w : V.1ᗮ := ⟨z-proj V z,V.1.sub_starProjection_mem_orthogonal z⟩
  have hbp : inner ℝ (b : Euclidean n) (proj V z) = 0 :=
    V.1.inner_left_of_mem_orthogonal p.property b.property
  have hω' := hω.2 p p w
  change inner ℝ (ω p p : Euclidean n) (z-proj V z) =
    3 * B 3 2 ![proj V z,proj V z,z-proj V z] -
      4 * inner ℝ (proj V z) (proj V z) *
        inner ℝ (b : Euclidean n) (z-proj V z) at hω'
  have hbw : inner ℝ (b : Euclidean n) (z-proj V z) = inner ℝ (b : Euclidean n) z := by
    rw [inner_sub_right,hbp,sub_zero]
  rw [real_inner_self_eq_norm_sq,hbw] at hω'
  have hA' := hA.2 p p
  change A p p = B 2 2 ![proj V z,proj V z] +
    inner ℝ (ω p p : Euclidean n) (b : Euclidean n) at hA'
  change A p p + inner ℝ (ω p p : Euclidean n)
    (z-proj V z-(b : Euclidean n)) = _
  rw [inner_sub_right,hA',hω']
  have hcancel := congrArg (fun t : ℝ => 2 * ‖proj V z‖^2 * t) hnormal
  nlinarith [hfour]
theorem rigidityError_le_linear_growth
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω)
    (A : RigidityAdjustedForm V) (hA : IsRigidityAdjustedForm B V b ω A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ μ.support,
      |rigidityError V b ω A z| ≤ C * (1 + ‖z‖) := by
  let R : ℝ := 2 * ‖b‖
  let Q := momentBilinear (B 2 2)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hQ (u v : Euclidean n) : Q u v = B 2 2 ![u,v] := by
    change B 2 2 (Fin.cons u (fun _ => v)) = _
    congr 1
    ext i
    fin_cases i <;> rfl
  refine ⟨R^4 + ‖B 1 2‖ + 2*‖Q‖*R, by positivity, ?_⟩
  intro z hz
  have hcylinder := support_normal_sq_eq_inner μ hm hμ B hB V hV b hb z hz
  have hnormal : ‖z-proj V z‖ ≤ R := hcylinder.2.2
  have hp : ‖proj V z‖ ≤ ‖z‖ := V.1.norm_orthogonalProjectionOnto_apply_le z
  have herr := rigidityError_eq_coefficient_remainder B V b ω hω A hA z
    hcylinder.1 (fourth_order_support_identity μ hm hμ B hB V hV z hz)
  have hlinear : |B 1 2 (fun _ => z)| ≤ ‖B 1 2‖ * ‖z‖ := by
    simpa only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,pow_one] using (B 1 2).le_opNorm (fun _ => z)
  have hquadratic : |B 2 2 ![z,z] - B 2 2 ![proj V z,proj V z]| ≤
      2*‖Q‖*R*‖z‖ := by
    calc
      _ = ‖Q z z - Q (proj V z) (proj V z)‖ := by rw [hQ,hQ,Real.norm_eq_abs]
      _ ≤ ‖Q‖ * ‖z-proj V z‖ * (‖z‖+‖proj V z‖) :=
        norm_bilinear_diagonal_sub_le Q z (proj V z)
      _ ≤ (‖Q‖*R) * (2*‖z‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left hnormal (norm_nonneg Q))
        (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hfour : ‖z-proj V z‖^4 ≤ R^4 :=
    pow_le_pow_left₀ (norm_nonneg _) hnormal 4
  rw [herr]
  calc
    _ ≤ |‖z-proj V z‖^4 - B 1 2 (fun _ => z)| +
        |B 2 2 ![z,z] - B 2 2 ![proj V z,proj V z]| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le
        (‖z-proj V z‖^4 - B 1 2 (fun _ => z))
        (B 2 2 ![z,z] - B 2 2 ![proj V z,proj V z])
    _ ≤ (‖z-proj V z‖^4 + |B 1 2 (fun _ => z)|) +
        |B 2 2 ![z,z] - B 2 2 ![proj V z,proj V z]| := by
      apply add_le_add _ le_rfl
      apply abs_le.mpr
      constructor <;> nlinarith [le_abs_self (B 1 2 (fun _ => z)),
        neg_abs_le (B 1 2 (fun _ => z)),pow_nonneg (norm_nonneg (z-proj V z)) 4]
    _ ≤ (R^4 + ‖B 1 2‖*‖z‖) + 2*‖Q‖*R*‖z‖ :=
      add_le_add (add_le_add hfour hlinear) hquadratic
    _ ≤ _ := by
      have hQR : 0 ≤ 2*‖Q‖*R := by positivity
      nlinarith [norm_nonneg (B 1 2),mul_nonneg (pow_nonneg hR 4) (norm_nonneg z)]
end Preiss
end
section
open Filter
open scoped Topology
namespace Preiss
theorem quadratic_square_bound_of_bounded_offsets
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (ω : E →L[ℝ] E →L[ℝ] F)
    (y : ℕ → E) (v : E) (hy : Tendsto y atTop (𝓝 v))
    (q : ℕ → F) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ᶠ i in atTop, ‖q i‖ ≤ B)
    (herr : Tendsto (fun i => A (y i) (y i) + inner ℝ (ω (y i) (y i)) (q i))
      atTop (𝓝 0)) :
    (A v v)^2 ≤ B^2 * ‖ω v v‖^2 := by
  have hcA : Continuous (fun z => A z z) := A.continuous.clm_apply continuous_id
  have hcω : Continuous (fun z => ω z z) := ω.continuous.clm_apply continuous_id
  have hb : ∀ᶠ i in atTop, |A (y i) (y i)| ≤
      |A (y i) (y i) + inner ℝ (ω (y i) (y i)) (q i)| + B * ‖ω (y i) (y i)‖ := by
    filter_upwards [hq] with i hi
    have hinner := abs_real_inner_le_norm (ω (y i) (y i)) (q i)
    have htri := abs_add_le (A (y i) (y i) + inner ℝ (ω (y i) (y i)) (q i))
      (-inner ℝ (ω (y i) (y i)) (q i))
    simp only [add_neg_cancel_right, abs_neg] at htri
    have hnorm := mul_le_mul_of_nonneg_left hi (norm_nonneg (ω (y i) (y i)))
    nlinarith
  have hlim := tendsto_le_of_eventuallyLE ((hcA.tendsto v).comp hy).abs
    (herr.abs.add ((((hcω.tendsto v).comp hy).norm).const_mul B)) hb
  simp only [abs_zero, zero_add] at hlim
  have hs := (sq_le_sq₀ (abs_nonneg (A v v)) (mul_nonneg hB (norm_nonneg (ω v v)))).mpr hlim
  simpa only [sq_abs, mul_pow] using hs
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set
open scoped Topology
variable {n m : ℕ}
theorem adjustedForm_sq_le_of_rigidityError_linear_growth
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
    (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
    (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
    (ω : RigidityOmega V) (A : RigidityAdjustedForm V)
    (hlinear : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ μ.support,
      |rigidityError V b ω A z| ≤ C*(1+‖z‖)) (v : V.1) :
    (A v v)^2 ≤ ‖b‖^2 * ‖ω v v‖^2 := by
  obtain ⟨C,hC,hbound⟩ := hlinear
  have hVorig := hV
  obtain ⟨hreg,_,r,hr,hrinf,hlim⟩ := hV
  have hν (i : ℕ) := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i)
  have hv : (v : Euclidean n) ∈ (unitFlat V).support := by
    rw [unitFlat_support]; exact v.property
  obtain ⟨y,hmem,hy⟩ := exists_support_sequence_of_vague _ _
    (fun i => (hν i).1) hreg hlim v hv
  have hrescale : ∀ᶠ i in atTop, r i • y i ∈ μ.support := by
    filter_upwards [hmem] with i hi
    rw [dimensionalBlowup_support μ 0 (hr i)] at hi
    obtain ⟨z,hz,hzy⟩ := hi
    rw [← hzy]
    simpa only [sub_zero, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul] using hz
  let u := fun i => V.1.orthogonalProjectionOnto (y i)
  let q := fun i => r i • y i - proj V (r i • y i) - (b : Euclidean n)
  have hu : Tendsto u atTop (𝓝 v) := by
    simpa only [u, Function.comp_def, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using
      (V.1.orthogonalProjectionOnto.continuous.tendsto (v : Euclidean n)).comp hy
  have hq : ∀ᶠ i in atTop, ‖q i‖ ≤ ‖b‖ := by
    filter_upwards [hrescale] with i hi
    exact (support_normal_sq_eq_inner μ hm hμ B hB V
      hVorig b hb (r i • y i) hi).2.1.le
  have hrinv : Tendsto (fun i => (r i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hrinf
  have herr : Tendsto (fun i => A (u i) (u i) + inner ℝ (ω (u i) (u i) : Euclidean n) (q i))
      atTop (𝓝 0) := by
    have hscale (i : ℕ) :
        A (u i) (u i) + inner ℝ (ω (u i) (u i) : Euclidean n) (q i) =
          (r i)⁻¹^2 * rigidityError V b ω A (r i • y i) := by
      simp only [rigidityError, map_smul, ContinuousLinearMap.smul_apply,
        Submodule.coe_smul, smul_smul, smul_eq_mul, inner_smul_left, conj_trivial, u, q]
      field_simp [(hr i).ne']
      <;> ring
    have hlimbound : Tendsto (fun i => C*((r i)⁻¹^2+(r i)⁻¹*‖y i‖)) atTop (𝓝 0) := by
      simpa using ((hrinv.pow 2).add (hrinv.mul hy.norm)).const_mul C
    apply squeeze_zero_norm' _ hlimbound
    filter_upwards [hrescale] with i hi
    rw [hscale, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    calc
      (r i)⁻¹^2 * |rigidityError V b ω A (r i • y i)| ≤
          (r i)⁻¹^2 * (C*(1+‖r i • y i‖)) :=
        mul_le_mul_of_nonneg_left (hbound _ hi) (sq_nonneg _)
      _ = C*((r i)⁻¹^2+(r i)⁻¹*‖y i‖) := by
        rw [norm_smul, Real.norm_of_nonneg (hr i).le]
        field_simp [(hr i).ne']
        <;> ring
  let ω' : V.1 →L[ℝ] V.1 →L[ℝ] Euclidean n :=
    ((ContinuousLinearMap.compL ℝ V.1 V.1ᗮ (Euclidean n)) V.1ᗮ.subtypeL).comp ω
  exact quadratic_square_bound_of_bounded_offsets A ω'
    u v hu q ‖b‖ (norm_nonneg b) hq herr
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
theorem gaussian_integral_bound_of_linear_growth
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (f : E → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ z ∂μ, |f z| ≤ C * (1 + ‖z‖))
    (s : ℝ)
    (h0 : Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2)) μ)
    (h1 : Integrable (fun z => ‖z‖ * Real.exp (-s * ‖z‖ ^ 2)) μ) :
    Integrable (fun z => Real.exp (-s * ‖z‖ ^ 2) * f z) μ ∧
      |∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ| ≤
        C * ((∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ) +
          ∫ z, ‖z‖ * Real.exp (-s * ‖z‖ ^ 2) ∂μ) := by
  have hdom := (h0.add h1).const_mul C
  have hnorm : ∀ᵐ z ∂μ, ‖Real.exp (-s * ‖z‖ ^ 2) * f z‖ ≤
      C * (Real.exp (-s * ‖z‖ ^ 2) + ‖z‖ * Real.exp (-s * ‖z‖ ^ 2)) := by
    filter_upwards [hbound] with z hz
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    calc
      Real.exp (-s * ‖z‖ ^ 2) * |f z| ≤
          Real.exp (-s * ‖z‖ ^ 2) * (C * (1 + ‖z‖)) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = _ := by ring
  have hmeas : Measurable (fun z : E => Real.exp (-s * ‖z‖ ^ 2) * f z) := by
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable.mul hf
  have hint := hdom.mono' hmeas.aestronglyMeasurable hnorm
  refine ⟨hint, ?_⟩
  calc
    |∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ| =
        ‖∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖Real.exp (-s * ‖z‖ ^ 2) * f z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (Real.exp (-s * ‖z‖ ^ 2) + ‖z‖ * Real.exp (-s * ‖z‖ ^ 2)) ∂μ :=
      integral_mono_ae hint.norm hdom hnorm
    _ = _ := by rw [integral_const_mul, integral_add h0 h1]
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
theorem normalized_gaussian_integral_tendsto_zero_of_linear_growth
    {m n : ℕ} (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (f : Euclidean n → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ z ∂μ, |f z| ≤ C * (1 + ‖z‖)) :
    Tendsto (fun s : ℝ => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ) (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2)
  have hestimate (s : ℝ) (hs : 0 < s) :
      ‖(s / gaussianMass μ s) * ∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ‖ ≤
        C * s + C * K * s ^ (1/2 : ℝ) := by
    have hint (j : ℕ) := integrable_norm_pow_mul_gaussian_of_polynomial_growth μ hμ.1
      1 (m : ℝ) (IsUnitUniform.hasPolynomialGrowthBound μ hμ) j s hs
    have h0 : Integrable (fun z : Euclidean n => Real.exp (-s * ‖z‖ ^ 2)) μ := by
      simpa only [pow_zero, one_mul] using hint 0
    have h1 : Integrable (fun z : Euclidean n => ‖z‖ * Real.exp (-s * ‖z‖ ^ 2)) μ := by
      simpa only [pow_one] using hint 1
    have hmass : 0 < gaussianMass μ s := by
      rw [gaussianMass_unitUniform μ hm hμ s hs]
      exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos hs _)
    have hbound' := (gaussian_integral_bound_of_linear_growth μ f hf C hC hbound s h0 h1).2
    change |∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ| ≤
      C * (gaussianMass μ s + ∫ z, ‖z‖ * Real.exp (-s * ‖z‖ ^ 2) ∂μ) at hbound'
    have hmoment : (∫ z, ‖z‖ * Real.exp (-s * ‖z‖ ^ 2) ∂μ) ≤
        K * s ^ (-(1/2 : ℝ)) * gaussianMass μ s := by
      simpa only [K, Nat.cast_one, Real.one_rpow, pow_one, mul_one] using
        integral_norm_pow_mul_gaussian_le_unitUniform μ hm hμ 1 (by decide) s hs
    have hpow : s * s ^ (-(1/2 : ℝ)) = s ^ (1/2 : ℝ) := by
      calc
        s * s ^ (-(1/2 : ℝ)) = s ^ (1 : ℝ) * s ^ (-(1/2 : ℝ)) := by rw [Real.rpow_one]
        _ = s ^ (1/2 : ℝ) := by rw [← Real.rpow_add hs]; norm_num
    calc
      ‖(s / gaussianMass μ s) * ∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ‖ =
          (s / gaussianMass μ s) * |∫ z, Real.exp (-s * ‖z‖ ^ 2) * f z ∂μ| := by
        rw [norm_mul, Real.norm_of_nonneg (div_pos hs hmass).le, Real.norm_eq_abs]
      _ ≤ (s / gaussianMass μ s) *
          (C * (gaussianMass μ s + ∫ z, ‖z‖ * Real.exp (-s * ‖z‖ ^ 2) ∂μ)) :=
        mul_le_mul_of_nonneg_left hbound' (div_pos hs hmass).le
      _ ≤ (s / gaussianMass μ s) *
          (C * (gaussianMass μ s + K * s ^ (-(1/2 : ℝ)) * gaussianMass μ s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmoment) hC)
          (div_pos hs hmass).le
      _ = C * s + C * K * (s * s ^ (-(1/2 : ℝ))) := by field_simp [hmass.ne'] <;> ring
      _ = _ := by rw [hpow]
  have hsid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun s : ℝ => s ^ (1/2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1/2)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => C * s + C * K * s ^ (1/2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hsid.const_mul C).add (hp.const_mul (C*K))
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hestimate s hs
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
variable {n m : ℕ}
theorem continuous_rigidityError (V : Plane m n) (b : V.1ᗮ)
    (ω : RigidityOmega V) (A : RigidityAdjustedForm V) :
    Continuous (rigidityError V b ω A) := by
  have hP := V.1.orthogonalProjectionOnto.continuous
  have hA := (A.continuous.comp hP).clm_apply hP
  have hω := V.1ᗮ.subtypeL.continuous.comp ((ω.continuous.comp hP).clm_apply hP)
  have hp : Continuous (proj V) := V.1.subtypeL.continuous.comp hP
  exact hA.add (hω.inner ((continuous_id.sub hp).sub continuous_const))
theorem gaussian_rigidityError_limit_of_linear_growth
    (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (V : Plane m n) (b : V.1ᗮ) (ω : RigidityOmega V) (A : RigidityAdjustedForm V)
    (hlinear : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ μ.support,
      |rigidityError V b ω A z| ≤ C*(1+‖z‖)) :
    Tendsto (fun s : ℝ => (s/gaussianMass μ s)*
      ∫ z, Real.exp (-s*‖z‖^2)*rigidityError V b ω A z ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := hlinear
  apply normalized_gaussian_integral_tendsto_zero_of_linear_growth μ hm hμ
    (rigidityError V b ω A) (continuous_rigidityError V b ω A).measurable C hC
  letI : μ.Regular := hμ.1
  filter_upwards [μ.support_mem_ae] with z hz
  exact hbound z hz
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Preiss
variable {n m : ℕ}
variable (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
  (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
  (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
  (b : V.1ᗮ) (hb : IsFirstMomentNormalVector B V b)
  (ω : RigidityOmega V) (hω : IsRigidityOmega B V b ω)
  (A : RigidityAdjustedForm V) (hA : IsRigidityAdjustedForm B V b ω A)
include hm hμ hB hV hb hω hA
theorem adjustedForm_sq_le_norm_omega_sq (v : V.1) :
    (A v v) ^ 2 ≤ ‖b‖ ^ 2 * ‖ω v v‖ ^ 2 := by
  exact adjustedForm_sq_le_of_rigidityError_linear_growth μ hm hμ B hB V hV b hb ω A
    (rigidityError_le_linear_growth μ hm hμ B hB V hV b hb ω hω A hA) v
theorem adjustedForm_gaussian_error_tendsto_zero :
    Tendsto (fun s : ℝ => (s / gaussianMass μ s) *
      ∫ z, Real.exp (-s * ‖z‖ ^ 2) * rigidityError V b ω A z ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  exact gaussian_rigidityError_limit_of_linear_growth μ hm hμ V b ω A
    (rigidityError_le_linear_growth μ hm hμ B hB V hV b hb ω hω A hA)
theorem integral_adjustedForm_sq_le :
    (∫ v : V.1, (A v v) ^ 2 ∂stdGaussian V.1) ≤
      -8 * ‖b‖ ^ 2 * ∫ v : V.1, A v v ∂stdGaussian V.1 := by
  have hmean := rigidityOmega_contraction_of_mean_zero_and_error_limit μ hm hμ B hB V hV b hb ω hω A
    (integral_rigidityOmega_eq_zero μ hm hμ B hB V hV b hb ω hω)
    (adjustedForm_gaussian_error_tendsto_zero μ hm hμ B hB V hV b hb ω hω A hA)
  exact (gaussian_quadratic_bounds_of_mean_square_identity A hA.1 ω
    (by rw [V.2]; exact hm) (‖b‖^2) (sq_nonneg _)
    (adjustedForm_sq_le_norm_omega_sq μ hm hμ B hB V hV b hb ω hω A hA) hmean).1
theorem integral_adjustedForm_lower_bound :
    -8 * (m : ℝ) * ‖b‖ ^ 2 / ((m : ℝ) + 2) ≤
      ∫ v : V.1, A v v ∂stdGaussian V.1 := by
  have h := gaussian_bilinear_integral_lower_bound_of_square_upper A hA.1
    (by rw [V.2]; exact hm) (‖b‖^2) (sq_nonneg _)
    (integral_adjustedForm_sq_le μ hm hμ B hB V hV b hb ω hω A hA)
  simpa only [V.2] using h
theorem secondMomentCoefficient_trace_lower_bound :
    16 * ‖b‖ ^ 2 / ((m : ℝ) + 2) ≤ bilinearTrace (momentBilinear (B 2 2)) := by
  have hnormal := trace_secondMomentCoefficient_normal_eq μ hm hμ B hB V hV b hb
  have htangent := trace_tangent_eq_integral_adjustedForm μ hm hμ B hB V hV b hb ω hω A hA
  have hlower := integral_adjustedForm_lower_bound μ hm hμ B hB V hV b hb ω hω A hA
  rw [bilinearTrace_eq_restrict_add_orthogonal _ V.1, hnormal, htangent]
  have hd : 0 < (m:ℝ)+2 := by positivity
  apply (div_le_iff₀ hd).mpr
  have h := (div_le_iff₀ hd).mp hlower
  nlinarith
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Preiss
theorem complexMGF_eq_of_all_moments_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') (X : Ω → ℝ) (Y : Ω' → ℝ)
    (hX : ∀ t : ℝ, Integrable (fun x => Real.exp (t * X x)) μ)
    (hY : ∀ t : ℝ, Integrable (fun y => Real.exp (t * Y y)) ν)
    (hmom : ∀ k : ℕ, (∫ x, X x ^ k ∂μ) = ∫ y, Y y ^ k ∂ν) :
    complexMGF X μ = complexMGF Y ν := by
  have hsetX : integrableExpSet X μ = univ := eq_univ_of_forall hX
  have hsetY : integrableExpSet Y ν = univ := eq_univ_of_forall hY
  have hAX : AnalyticOnNhd ℂ (complexMGF X μ) univ := by
    simpa only [hsetX, interior_univ, mem_univ, setOf_true] using
      (analyticOnNhd_complexMGF (X := X) (μ := μ))
  have hAY : AnalyticOnNhd ℂ (complexMGF Y ν) univ := by
    simpa only [hsetY, interior_univ, mem_univ, setOf_true] using
      (analyticOnNhd_complexMGF (X := Y) (μ := ν))
  have hx0 : (0 : ℂ).re ∈ interior (integrableExpSet X μ) := by simp [hsetX]
  have hy0 : (0 : ℂ).re ∈ interior (integrableExpSet Y ν) := by simp [hsetY]
  have hderiv (k : ℕ) :
      iteratedDeriv k (complexMGF X μ) 0 = iteratedDeriv k (complexMGF Y ν) 0 := by
    rw [iteratedDeriv_complexMGF hx0, iteratedDeriv_complexMGF hy0]
    simp only [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal, hmom]
  have hcoeff :
      FormalMultilinearSeries.ofScalars ℂ
        (fun k => iteratedDeriv k (complexMGF X μ) 0 / (k.factorial : ℂ)) =
      FormalMultilinearSeries.ofScalars ℂ
        (fun k => iteratedDeriv k (complexMGF Y ν) 0 / (k.factorial : ℂ)) := by
    congr 1
    funext k
    rw [hderiv]
  have hseriesX := (hAX 0 (mem_univ _)).hasFPowerSeriesAt
  have hseriesY := (hAY 0 (mem_univ _)).hasFPowerSeriesAt
  rw [hcoeff] at hseriesX
  have hzero : HasFPowerSeriesAt (complexMGF X μ - complexMGF Y ν)
      (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
    simpa only [sub_self] using hseriesX.sub hseriesY
  have heq : complexMGF X μ =ᶠ[𝓝 (0 : ℂ)] complexMGF Y ν := by
    filter_upwards [hzero.eventually_eq_zero] with z hz
    exact sub_eq_zero.mp (by simpa only [Pi.sub_apply] using hz)
  exact hAX.eq_of_eventuallyEq hAY heq
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace Preiss
theorem measure_eq_of_gaussian_polynomial_moments_eq {n : ℕ}
    (μ ν : Measure (Euclidean n)) (hμ : μ.Regular) (hν : ν.Regular)
    (C p : ℝ) (hμgrowth : HasPolynomialGrowthBound μ C p)
    (hνgrowth : HasPolynomialGrowthBound ν C p)
    (heq : ∀ P : MvPolynomial (Fin n) ℝ,
      (∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖ ^ 2) ∂μ) =
      ∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖ ^ 2) ∂ν) : μ = ν := by
  classical
  let a : Euclidean n → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-‖z‖ ^ 2))
  let ρ := μ.withDensity a
  let σ := ν.withDensity a
  have ha : Measurable a := by dsimp [a]; fun_prop
  have ha_pos (z : Euclidean n) : a z ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have ha_top (z : Euclidean n) : a z ≠ ∞ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_gaussian μ C p hμgrowth
  letI : IsFiniteMeasure σ := isFiniteMeasure_withDensity_gaussian ν C p hνgrowth
  have hmom (P : MvPolynomial (Fin n) ℝ) :
      (∫ z, MvPolynomial.eval (fun j => z j) P ∂ρ) =
      ∫ z, MvPolynomial.eval (fun j => z j) P ∂σ := by
    change (∫ z, MvPolynomial.eval (fun j => z j) P ∂μ.withDensity a) =
      ∫ z, MvPolynomial.eval (fun j => z j) P ∂ν.withDensity a
    rw [integral_withDensity_eq_integral_toReal_smul ha
        (Filter.Eventually.of_forall fun z => (ha_top z).lt_top),
      integral_withDensity_eq_integral_toReal_smul ha
        (Filter.Eventually.of_forall fun z => (ha_top z).lt_top)]
    simp only [a, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    simpa only [mul_comm] using heq P
  have hweighted : ρ = σ := by
    apply Measure.ext_of_charFun
    funext v
    have hproj (k : ℕ) : (∫ z, (inner ℝ z v) ^ k ∂ρ) =
        ∫ z, (inner ℝ z v) ^ k ∂σ := by
      let P : MvPolynomial (Fin n) ℝ :=
        (∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) ^ k
      have heval (z : Euclidean n) : MvPolynomial.eval (fun j => z j) P = (inner ℝ z v) ^ k := by
        dsimp [P]
        rw [MvPolynomial.eval_pow]
        congr 1
        change MvPolynomial.eval (fun j => z j)
          (∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) = ∑ i : Fin n, v i * z i
        simp
      simpa only [heval] using hmom P
    have H := complexMGF_eq_of_all_moments_eq ρ σ (fun z => inner ℝ z v) (fun z => inner ℝ z v)
      (fun t => integrable_exp_inner_withDensity_gaussian μ C p hμgrowth v t)
      (fun t => integrable_exp_inner_withDensity_gaussian ν C p hνgrowth v t) hproj
    simpa only [complexMGF, charFun_apply, mul_comm] using congrFun H Complex.I
  have hcancelμ : ρ.withDensity (fun z => (a z)⁻¹) = μ :=
    withDensity_inv_same ha (Filter.Eventually.of_forall ha_pos) (Filter.Eventually.of_forall ha_top)
  have hcancelν : σ.withDensity (fun z => (a z)⁻¹) = ν :=
    withDensity_inv_same ha (Filter.Eventually.of_forall ha_pos) (Filter.Eventually.of_forall ha_top)
  calc
    μ = ρ.withDensity (fun z => (a z)⁻¹) := hcancelμ.symm
    _ = σ.withDensity (fun z => (a z)⁻¹) := congrArg (fun η => η.withDensity (fun z => (a z)⁻¹)) hweighted
    _ = ν := hcancelν
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported
variable {n m : ℕ}
theorem IsUnitUniform.ne_zero (μ : Measure (Euclidean n)) (hμ : IsUnitUniform m μ) :
    μ ≠ 0 := by
  intro h
  simpa only [h, Measure.support_zero, Set.mem_empty_iff_false] using hμ.2.1
theorem isUnitUniform_of_tangentAtInfinity
    (μ ν : Measure (Euclidean n)) (hμ : IsUnitUniform m μ)
    (hν : IsTangentAtInfinity m μ ν) : IsUnitUniform m ν := by
  obtain ⟨hreg, _, r, hr, _, hlim⟩ := hν
  exact isUnitUniform_of_vague _
    (fun i => isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i)) ν hreg hlim
theorem tangentAtInfinity_eq_of_unitUniform (hm : 0 < m)
    (μ ν ξ : Measure (Euclidean n)) (hμ : IsUnitUniform m μ)
    (hν : IsTangentAtInfinity m μ ν) (hξ : IsTangentAtInfinity m μ ξ) : ν = ξ := by
  have huν := isUnitUniform_of_tangentAtInfinity μ ν hμ hν
  have huξ := isUnitUniform_of_tangentAtInfinity μ ξ hμ hξ
  apply measure_eq_of_gaussian_polynomial_moments_eq ν ξ huν.1 huξ.1 1 (m : ℝ)
    (IsUnitUniform.hasPolynomialGrowthBound ν huν)
    (IsUnitUniform.hasPolynomialGrowthBound ξ huξ)
  intro P
  obtain ⟨l, hl⟩ := blowdown_gaussian_polynomial_limit μ hm hμ P
  have identify (ζ : Measure (Euclidean n)) (hζ : IsTangentAtInfinity m μ ζ) :
      (∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖^2) ∂ζ) = l := by
    have huζ := isUnitUniform_of_tangentAtInfinity μ ζ hμ hζ
    obtain ⟨hreg, _, r, hr, hrinf, hlim⟩ := hζ
    have hseq (i : ℕ) := isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i)
    have hgauss := vague_integral_polynomial_mul_gaussian
      (fun i => dimensionalBlowup m μ 0 (r i)) ζ
      (fun i => (hseq i).1) hreg hlim 1 (m : ℝ)
      (fun i => IsUnitUniform.hasPolynomialGrowthBound _ (hseq i))
      (IsUnitUniform.hasPolynomialGrowthBound ζ huζ) P 1 zero_lt_one
    have hgauss' : Tendsto (fun i => ∫ z,
        MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖^2)
          ∂dimensionalBlowup m μ 0 (r i)) atTop
        (𝓝 (∫ z, MvPolynomial.eval (fun j => z j) P * Real.exp (-‖z‖^2) ∂ζ)) := by
      simpa only [neg_one_mul] using hgauss
    exact tendsto_nhds_unique hgauss' (hl.comp hrinf)
  exact (identify ν hν).trans (identify ξ hξ).symm
theorem tangent_at_infinity_conical (hm : 0 < m) (hmn : m ≤ n)
    (ν ξ : Measure (Euclidean n)) (hν : IsUnitUniform m ν)
    (hξ : IsTangentAtInfinity m ν ξ) : IsConical m ξ := by
  intro s hs
  have huξ := isUnitUniform_of_tangentAtInfinity ν ξ hν hξ
  have hscaled := isUnitUniform_dimensionalBlowup ξ huξ 0 huξ.2.1 hs
  apply tangentAtInfinity_eq_of_unitUniform hm ν _ ξ hν _ hξ
  obtain ⟨hreg, _, r, hr, hrinf, hlim⟩ := hξ
  refine ⟨hscaled.1, IsUnitUniform.ne_zero _ hscaled, fun i => r i * s,
    fun i => mul_pos (hr i) hs, hrinf.atTop_mul_const hs, ?_⟩
  have hconv := vague_dimensionalBlowup_moving (m := m)
    (fun i => dimensionalBlowup m ν 0 (r i)) ξ
    (fun i => (isUnitUniform_dimensionalBlowup ν hν 0 hν.2.1 (hr i)).1)
    hreg hlim (fun _ => 0) 0 tendsto_const_nhds (fun _ => s) s
    (fun _ => hs) hs tendsto_const_nhds
  have hcompose (i : ℕ) :
      dimensionalBlowup m (dimensionalBlowup m ν 0 (r i)) 0 s =
        dimensionalBlowup m ν 0 (r i * s) := by
    simpa only [smul_zero, add_zero] using
      dimensionalBlowup_comp ν 0 0 (r i) s (hr i) hs
  simpa only [hcompose] using hconv
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n m : ℕ}
theorem flat_of_flat_at_infinity (μ ν : Measure (Euclidean n))
    (hm : 0 < m) (hμ : IsUnitUniform m μ)
    (hInfinity : IsTangentAtInfinity m μ ν) (hν : IsFlat m ν) : IsFlat m μ := by
  have hνuniform := isUnitUniform_of_tangentAtInfinity μ ν hμ hInfinity
  obtain ⟨V,c,hc,hct,hrepr⟩ := hν
  have hsupp : ν.support = (V.1 : Set (Euclidean n)) := by
    rw [hrepr]
    exact flatOn_support V hc
  have hνeq := unitUniform_eq_flat_of_support_subset_plane hm ν hνuniform V hsupp.subset
  have hV : IsTangentAtInfinity m μ (unitFlat V) := by simpa only [hνeq] using hInfinity
  obtain ⟨B,hB⟩ := exists_gaussianMoment_taylor_coefficients μ hm hμ
  obtain ⟨b,hb⟩ := exists_firstMomentNormalVector μ hm hμ B hB V hV
  have htrace := trace_secondMomentCoefficient_eq_zero μ hm hμ B hB
  obtain ⟨ω,hω,A,hA⟩ := exists_rigidityOmega_and_adjustedForm μ hm hμ B hB V hV b hb
  have hbound := secondMomentCoefficient_trace_lower_bound μ hm hμ B hB V hV b hb ω hω A hA
  rw [htrace] at hbound
  have hd : 0 < (m:ℝ)+2 := by positivity
  have hbzero : b = 0 := by
    have h := (div_le_iff₀ hd).mp hbound
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg b, sq_nonneg ‖b‖]
  have hμsupp : μ.support ⊆ (V.1 : Set (Euclidean n)) := by
    intro x hx
    have h := (support_normal_sq_eq_inner μ hm hμ B hB V hV b hb x hx).2.2
    rw [hbzero, norm_zero, mul_zero] at h
    have heq : x = proj V x := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    rw [heq]
    exact (V.1.orthogonalProjectionOnto x).property
  rw [unitUniform_eq_flat_of_support_subset_plane hm μ hμ V hμsupp]
  exact isFlat_unitFlat V
end Preiss
end
section
open MeasureTheory Metric Set
open scoped CompactlySupported
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped CompactlySupported ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end
section
open Filter Metric Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end
section
open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open Set
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
end Preiss
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open Metric Set
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory
open scoped BigOperators
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
section General
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
end General
end Preiss
end
section
open MeasureTheory Metric
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Set Filter
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Preiss
theorem HasPositiveFiniteDensityAt.smul
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {x : X} (h : HasPositiveFiniteDensityAt m μ x)
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    HasPositiveFiniteDensityAt m (c • μ) x := by
  obtain ⟨θ, hθ⟩ := h.hasDensity.exists_tendsto
  have hθpos : 0 < θ := by
    rw [← hθ.liminf_eq]
    exact h.1
  have hθfin : θ < ∞ := by
    rw [← hθ.limsup_eq]
    exact h.2.2
  have hlim : Tendsto (dimensional_density_ratio (c • μ).toOuterMeasure (m : ℝ) x)
      (𝓝[>] 0) (𝓝 (c * θ)) := by
    have hh := ENNReal.Tendsto.const_mul hθ (Or.inr hctop.ne)
    apply hh.congr
    intro r
    change c * (μ (Metric.closedEBall x (ENNReal.ofReal r)) /
      ENNReal.ofReal ((2*r)^(m : ℝ))) =
      (c • μ) (Metric.closedEBall x (ENNReal.ofReal r)) /
        ENNReal.ofReal ((2*r)^(m : ℝ))
    rw [Measure.smul_apply, smul_eq_mul, mul_div_assoc]
  have hlo : dimensional_lower_density (c • μ).toOuterMeasure (m : ℝ) x = c * θ :=
    hlim.liminf_eq
  have hup : dimensional_upper_density (c • μ).toOuterMeasure (m : ℝ) x = c * θ :=
    hlim.limsup_eq
  refine ⟨?_, hlo.trans hup.symm, ?_⟩
  · rw [hlo]
    exact ENNReal.mul_pos_iff.mpr ⟨hc, hθpos⟩
  · rw [hup]
    exact ENNReal.mul_lt_top hctop hθfin
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Preiss
end Preiss

open Preiss
theorem OMA.solution : OMA.R_mo_377580_R1_H3_R1.H1 := by
  intro n m hm hmn
  exact fun μ ν hu hi => ⟨tangent_at_infinity_conical hm hmn μ ν hu hi,
    flat_of_flat_at_infinity μ ν hm hu hi⟩
