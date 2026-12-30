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
lemma lower_le_upper_density (s : ℝ) (x : X) :
    dimensional_lower_density μ s x ≤ dimensional_upper_density μ s x :=
  Filter.liminf_le_limsup
    (⟨⊤, by simp⟩)
    (⟨0, Filter.eventually_map.2 <| Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ _ => bot_le⟩)
lemma density_exists_of_lower_eq_upper (s : ℝ) (x : X)
    (h : dimensional_lower_density μ s x = dimensional_upper_density μ s x) :
    HasDensity μ s x :=
  ⟨_, tendsto_of_liminf_eq_limsup rfl h.symm⟩
lemma eventually_gt_of_lower_density_gt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : α < dimensional_lower_density μ s x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), α < dimensional_density_ratio μ s x r :=
  Filter.eventually_lt_of_lt_liminf h
lemma eventually_lt_of_upper_density_lt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : dimensional_upper_density μ s x < α) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), dimensional_density_ratio μ s x r < α :=
  Filter.eventually_lt_of_limsup_lt h
section PseudoMetric
variable {Y : Type*} [PseudoMetricSpace Y]
lemma dimensional_density_ratio_closedBall (ν : OuterMeasure Y) (s : ℝ) (x : Y) {r : ℝ}
    (hr : 0 ≤ r) :
    dimensional_density_ratio ν s x r
      = ν (Metric.closedBall x r) / ENNReal.ofReal ((2 * r) ^ s) := by
  rw [dimensional_density_ratio, Metric.closedEBall_ofReal hr]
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
def positiveFiniteDensitySet {n : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {a | 0 < dimensional_lower_density μ.toOuterMeasure s a ∧
    dimensional_lower_density μ.toOuterMeasure s a ≤ dimensional_upper_density μ.toOuterMeasure s a ∧
    dimensional_upper_density μ.toOuterMeasure s a < ∞}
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
lemma lintegral_measure_closedBall_le (ν : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν]
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) {r : ℝ} (hr0 : 0 < r) :
    ∫⁻ x in closedBall x₀ R, ν (closedBall x r) ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
      ≤ ENNReal.ofReal (r ^ n) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ν (closedBall x₀ (R + r)) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {q | dist q.1 q.2 ≤ r} with hSdef
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦ S.indicator 1 (x, y) with hfdef
  have hfmeas : Measurable (Function.uncurry f) := by
    have : Function.uncurry f = S.indicator (1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
      funext p; simp [hfdef, Function.uncurry]
    rw [this]
    exact (measurable_one).indicator hS
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n), ∫⁻ y, f x y ∂ν = ν (closedBall x r) := by
    intro x
    have hfun : (fun y ↦ f x y) = (closedBall x r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
      funext y
      by_cases hy : y ∈ closedBall x r
      · have hxy : (x, y) ∈ S := by
          simpa [hSdef, dist_comm] using (mem_closedBall.mp hy)
        simp [hfdef, hy, hxy]
      · have hxy : (x, y) ∉ S := by
          simpa [hSdef, dist_comm, mem_closedBall] using hy
        simp [hfdef, hy, hxy]
    rw [hfun, lintegral_indicator measurableSet_closedBall]
    simp
  have houter : ∀ y : EuclideanSpace ℝ (Fin n), ∫⁻ x in closedBall x₀ R, f x y ∂volume
      ≤ (closedBall x₀ (R + r)).indicator
        (fun _ ↦ ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) y := by
    intro y
    have hfun : (fun x ↦ f x y) = (closedBall y r).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ closedBall y r
      · have hxy : (x, y) ∈ S := by
          simpa [hSdef] using (mem_closedBall.mp hx)
        simp [hfdef, hx, hxy]
      · have hxy : (x, y) ∉ S := by
          simpa [hSdef, mem_closedBall] using hx
        simp [hfdef, hx, hxy]
    by_cases hy : y ∈ closedBall x₀ (R + r)
    · have hle : ∫⁻ x in closedBall x₀ R, f x y ∂volume
          ≤ ∫⁻ x, f x y ∂volume := setLIntegral_le_lintegral _ _
      have hval : ∫⁻ x, f x y ∂volume = volume (closedBall y r) := by
        rw [hfun, lintegral_indicator measurableSet_closedBall]
        simp
      have hball : volume (closedBall y r)
          = ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
        have h := Measure.addHaar_closedBall (volume : Measure (EuclideanSpace ℝ (Fin n))) y hr0.le
        rw [hfr] at h
        simpa using h
      simp only [hy, indicator_of_mem]
      rw [hval, hball] at hle
      exact hle
    · have hzero : ∫⁻ x in closedBall x₀ R, f x y ∂volume = 0 := by
        refine setLIntegral_eq_zero measurableSet_closedBall ?_
        intro x hx
        have hxy : (x, y) ∉ S := by
          simp only [hSdef, mem_ofPred_eq, not_le]
          have h1 : dist x x₀ ≤ R := mem_closedBall.mp hx
          have h2 : R + r < dist y x₀ := by
            simpa [mem_closedBall, not_le] using hy
          have h3 := dist_triangle y x x₀
          rw [dist_comm x y]
          linarith
        simp [hfdef, hxy]
      simp [hzero]
  have hswap : ∫⁻ x, ∫⁻ y, f x y ∂ν ∂(volume.restrict (closedBall x₀ R))
      = ∫⁻ y, ∫⁻ x in closedBall x₀ R, f x y ∂volume ∂ν :=
    lintegral_lintegral_swap hfmeas.aemeasurable
  calc ∫⁻ x in closedBall x₀ R, ν (closedBall x r) ∂volume
      = ∫⁻ x, ∫⁻ y, f x y ∂ν ∂(volume.restrict (closedBall x₀ R)) := by
        simp only [hinner]
    _ = ∫⁻ y, ∫⁻ x in closedBall x₀ R, f x y ∂volume ∂ν := hswap
    _ ≤ ∫⁻ y, (closedBall x₀ (R + r)).indicator
          (fun _ ↦ ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) y ∂ν :=
        lintegral_mono houter
    _ = ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ν (closedBall x₀ (R + r)) := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
theorem no_uniform_lower_bound_of_lt_dim {s : ℝ} (hsn : s < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasureOnCompacts ν]
    {c : ℝ≥0∞} (hc : 0 < c)
    (hlow : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r → r < 1 →
      c * ENNReal.ofReal (r ^ s) ≤ ν (closedBall x r)) :
    False := by
  set E := EuclideanSpace ℝ (Fin n)
  set V : ℝ≥0∞ := volume (ball (0 : E) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hVclosed : volume (closedBall (0 : E) 1) = V := by
    have := Measure.addHaar_closedBall (volume : Measure E) (0 : E) (zero_le_one)
    simpa [hV] using this
  set K : ℝ≥0∞ := ν (closedBall (0 : E) 2) with hK
  have hKtop : K ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hkey : ∀ r : ℝ, 0 < r → r < 1 → c ≤ ENNReal.ofReal (r ^ (n - s)) * K := by
    intro r hr0 hr1
    have hlower : c * ENNReal.ofReal (r ^ s) * V
        ≤ ∫⁻ x in closedBall (0 : E) 1, ν (closedBall x r) ∂volume := by
      calc c * ENNReal.ofReal (r ^ s) * V
          = ∫⁻ _ in closedBall (0 : E) 1, c * ENNReal.ofReal (r ^ s) ∂volume := by
            rw [setLIntegral_const, hVclosed]
        _ ≤ _ := lintegral_mono fun x ↦ hlow x r hr0 hr1
    have hupper : ∫⁻ x in closedBall (0 : E) 1, ν (closedBall x r) ∂volume
        ≤ ENNReal.ofReal (r ^ n) * volume (ball (0 : E) 1) * K := by
      refine (lintegral_measure_closedBall_le ν 0 1 hr0).trans ?_
      gcongr
      exact measure_mono (closedBall_subset_closedBall (by linarith))
    have hcomb : c * ENNReal.ofReal (r ^ s) * V ≤ ENNReal.ofReal (r ^ n) * V * K :=
      hlower.trans hupper
    have hcomb' : (c * ENNReal.ofReal (r ^ s)) * V ≤ (ENNReal.ofReal (r ^ n) * K) * V := by
      calc (c * ENNReal.ofReal (r ^ s)) * V ≤ ENNReal.ofReal (r ^ n) * V * K := hcomb
        _ = (ENNReal.ofReal (r ^ n) * K) * V := by ring
    have hcancel : c * ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal (r ^ n) * K :=
      (ENNReal.mul_le_mul_iff_left hV0 hVtop).mp hcomb'
    have hsplit : ENNReal.ofReal (r ^ n) = ENNReal.ofReal (r ^ s) * ENNReal.ofReal (r ^ (n - s)) := by
      have hreal : (r : ℝ) ^ n = r ^ s * r ^ (n - s) := by
        rw [← Real.rpow_add hr0]
        rw [show s + ((n : ℝ) - s) = (n : ℝ) by ring, Real.rpow_natCast]
      rw [hreal, ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le s)]
    have hpow0 : ENNReal.ofReal (r ^ s) ≠ 0 := by
      simp [ENNReal.ofReal_eq_zero, not_le, Real.rpow_pos_of_pos hr0 s]
    have hpowtop : ENNReal.ofReal (r ^ s) ≠ ∞ := ENNReal.ofReal_ne_top
    have : c * ENNReal.ofReal (r ^ s)
        ≤ (ENNReal.ofReal (r ^ (n - s)) * K) * ENNReal.ofReal (r ^ s) := by
      calc c * ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal (r ^ n) * K := hcancel
        _ = (ENNReal.ofReal (r ^ (n - s)) * K) * ENNReal.ofReal (r ^ s) := by
            rw [hsplit]; ring
    exact (ENNReal.mul_le_mul_iff_left hpow0 hpowtop).mp this
  have hexp : (0 : ℝ) < (n : ℝ) - s := by linarith
  set ρ : ℕ → ℝ := fun k ↦ 1 / (k + 2) with hρ
  have hρ0 : ∀ k, 0 < ρ k := by
    intro k
    have : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    simpa [hρ] using this
  have hρ1 : ∀ k, ρ k < 1 := by
    intro k
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [hρ, div_lt_one (by linarith)]
    exact hk
  have hρtend : Tendsto ρ atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    rw [hρ]
    convert h2.inv_tendsto_atTop using 1
    funext k
    simp only [one_div, Pi.inv_apply]
  have hpowtend : Tendsto (fun k ↦ ENNReal.ofReal (ρ k ^ ((n : ℝ) - s)) * K) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((n : ℝ) - s)) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hexp.le)
    have h1 : Tendsto (fun k ↦ ρ k ^ ((n : ℝ) - s)) atTop (𝓝 ((0 : ℝ) ^ ((n : ℝ) - s))) :=
      hcont.tendsto.comp hρtend
    rw [Real.zero_rpow hexp.ne'] at h1
    have h2 : Tendsto (fun k ↦ ENNReal.ofReal (ρ k ^ ((n : ℝ) - s))) atTop (𝓝 0) := by
      convert (ENNReal.continuous_ofReal.tendsto 0).comp h1 using 1
      · funext k
        rfl
      · simp
    simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hKtop)
  have hle : c ≤ 0 :=
    ge_of_tendsto' hpowtend fun k ↦ hkey (ρ k) (hρ0 k) (hρ1 k)
  exact absurd (le_antisymm hle (by exact bot_le)) hc.ne'
end MattilaSupportGrowth
theorem support_ne_univ_of_lower_growth {s : ℝ} (hsn : s < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : Measure.Regular ν)
    {c : ℝ≥0∞} (hc : 0 < c)
    (hlow : ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
      c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ)) :
    Measure.support ν ≠ (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hfull
  let _ : ν.Regular := hν
  refine MattilaSupportGrowth.no_uniform_lower_bound_of_lt_dim hsn ν hc ?_
  intro x r hr0 _
  exact hlow x (by rw [hfull]; trivial) r hr0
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
lemma exists_null_of_not_density_point (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : Measure.Regular μ) {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), μ N = 0 ∧
      ∀ a ∈ B \ N, ∀ γ : ℝ≥0∞, 0 < γ →
        ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ B) ≤ γ * μ (closedBall a ρ) := by
  let _ : μ.Regular := hμ
  set P : EuclideanSpace ℝ (Fin n) → Prop := fun x ↦
    Tendsto (fun r ↦ μ (B ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) (𝓝 1)
    with hP
  have hae : ∀ᵐ x ∂μ.restrict B, P x := Besicovitch.ae_tendsto_measure_inter_div μ B
  have hbad : μ ({x | ¬ P x} ∩ B) = 0 :=
    le_antisymm ((Measure.le_restrict_apply _ _).trans (ae_iff.mp hae).le) zero_le
  obtain ⟨G, hGsub, hGmeas, hG0⟩ := exists_measurable_superset_of_null hbad
  refine ⟨G, ?_, ?_⟩
  · exact hG0
  rintro a ⟨haB, haG⟩ γ hγ
  have hPa : P a := by
    by_contra hcon
    exact haG (hGsub ⟨hcon, haB⟩)
  set γ' : ℝ≥0∞ := min γ 1 with hγ'
  have hγ'pos : 0 < γ' := lt_min hγ one_pos
  have hγ'le : γ' ≤ 1 := min_le_right _ _
  have hlt : (1 : ℝ≥0∞) - γ' < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hγ'pos.ne'
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (1 : ℝ≥0∞) - γ' < μ (B ∩ closedBall a ρ) / μ (closedBall a ρ) :=
    (tendsto_order.1 hPa).1 _ hlt
  filter_upwards [hev] with ρ hρ
  set A := μ (closedBall a ρ) with hA
  set Ai := μ (B ∩ closedBall a ρ) with hAi
  set Ac := μ (closedBall a ρ \ B) with hAc
  have hAtop : A ≠ ∞ := (isCompact_closedBall a ρ).measure_lt_top.ne
  have hsum : Ai + Ac = A := by
    rw [hAi, hAc, hA, Set.inter_comm]
    exact measure_inter_add_sdiff _ hB
  rcases eq_or_ne A 0 with hA0 | hA0
  · have : Ac ≤ A := by rw [← hsum]; exact le_add_self
    rw [hA0] at this ⊢
    simpa using this
  have hkey : ((1 : ℝ≥0∞) - γ') * A < Ai :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hA0) (Or.inl hAtop)).mp hρ
  have hmulle : γ' * A ≤ A := by
    calc γ' * A ≤ 1 * A := by gcongr
      _ = A := one_mul A
  have hsub' : A - γ' * A ≤ Ai := by
    refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) hkey)
    rw [ENNReal.sub_mul (fun _ _ ↦ hAtop), one_mul]
  have hstep : (A - γ' * A) + Ac ≤ A := by
    calc (A - γ' * A) + Ac ≤ Ai + Ac := by gcongr
      _ = A := hsum
  have hfinal : Ac ≤ γ' * A := by
    have h := ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top hAtop tsub_le_self) hstep
    rwa [ENNReal.sub_sub_cancel hAtop hmulle] at h
  exact hfinal.trans (by gcongr; exact min_le_left _ _)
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
lemma ball_bounds_of_mem {s : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ positiveFiniteDensitySet s μ) :
    ∃ p q r₀ : ℝ, 0 < p ∧ 0 < q ∧ 0 < r₀ ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r₀ → μ (closedBall a ρ) ≤ ENNReal.ofReal (q * ρ ^ s)) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall a ρ)) := by
  obtain ⟨hl, -, hu⟩ := ha
  obtain ⟨α, hα0, hαl⟩ := exists_between hl
  obtain ⟨β, huβ, hβ⟩ := exists_between hu
  have hαtop : α ≠ ∞ := ne_top_of_lt hαl
  have h1 := eventually_gt_of_lower_density_gt s a α hαl
  have h2 := eventually_lt_of_upper_density_lt s a β huβ
  obtain ⟨r₀, hr₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
  have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s
  have hαr : 0 < α.toReal := ENNReal.toReal_pos hα0.ne' hαtop
  have hβr : 0 < β.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le huβ).ne' hβ.ne
  have hX : ∀ ρ : ℝ, 0 < ρ → ∀ γ : ℝ≥0∞, γ ≠ ∞ →
      γ * ENNReal.ofReal ((2 * ρ) ^ s) = ENNReal.ofReal (γ.toReal * 2 ^ s * ρ ^ s) := by
    intro ρ hρ γ hγ
    rw [mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hγ,
      Real.mul_rpow zero_le_two hρ.le]
  refine ⟨α.toReal * 2 ^ s, β.toReal * 2 ^ s, r₀, by positivity, by positivity, hr₀, ?_, ?_⟩
  · intro ρ hρ hρr
    have h := (hsub ⟨hρ, hρr⟩).2
    rw [dimensional_density_ratio_closedBall _ _ _ hρ.le] at h
    have hXpos : ENNReal.ofReal ((2 * ρ) ^ s) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    rw [ENNReal.div_lt_iff (Or.inl hXpos) (Or.inl ENNReal.ofReal_ne_top), hX ρ hρ β hβ.ne] at h
    exact h.le
  · intro ρ hρ hρr
    have h := (hsub ⟨hρ, hρr⟩).1
    rw [dimensional_density_ratio_closedBall _ _ _ hρ.le] at h
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))
      (Or.inl ENNReal.ofReal_ne_top), hX ρ hρ α hαtop] at h
    exact h.le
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
def HasPositiveFiniteDensitiesAt (m : ℕ) (μ : Measure X) (x : X) : Prop :=
  0 < dimensional_lower_density μ.toOuterMeasure (m : ℝ) x ∧
    dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞
theorem HasPositiveFiniteDensityAt.hasDensity {m : ℕ} {μ : Measure X} {x : X}
    (h : HasPositiveFiniteDensityAt m μ x) : HasDensity μ.toOuterMeasure (m : ℝ) x :=
  density_exists_of_lower_eq_upper (m : ℝ) x h.2.1
theorem HasPositiveFiniteDensityAt.densities {m : ℕ} {μ : Measure X} {x : X}
    (h : HasPositiveFiniteDensityAt m μ x) : HasPositiveFiniteDensitiesAt m μ x :=
  ⟨h.1, h.2.2⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
theorem tendsto_radiusPowerRatio_of_densityRatio
    {X : Type*} [PseudoMetricSpace X] (m : ℕ) (μ : OuterMeasure X) (x : X)
    {θ : ℝ≥0∞}
    (h : Tendsto (dimensional_density_ratio μ (m : ℝ) x) (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun r : ℝ => μ (closedBall x r) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ m) * θ)) := by
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ m)
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) m)).ne'
  have hAinf : A ≠ ∞ := ENNReal.ofReal_ne_top
  have ht := ENNReal.Tendsto.const_mul h (Or.inr hAinf)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [dimensional_density_ratio_closedBall μ (m : ℝ) x hr.le]
  have hden : ENNReal.ofReal ((2 * r) ^ (m : ℝ)) = A * ENNReal.ofReal (r ^ m) := by
    rw [Real.rpow_natCast, mul_pow, ENNReal.ofReal_mul (by positivity)]
  rw [hden, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hA0 hAinf]
theorem HasPositiveFiniteDensityAt.exists_radiusPowerDensity
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {m : ℕ}
    {μ : Measure X} {x : X} (h : HasPositiveFiniteDensityAt m μ x) :
    ∃ q : ℝ, 0 < q ∧ Tendsto
      (fun r : ℝ => μ (closedBall x r) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)) := by
  obtain ⟨θ, hθ⟩ := h.hasDensity.exists_tendsto
  have hθpos : 0 < θ := by
    rw [← hθ.liminf_eq]
    exact h.1
  have hθfin : θ ≠ ∞ := by
    rw [← hθ.limsup_eq]
    exact h.2.2.ne
  refine ⟨(2 : ℝ) ^ m * θ.toReal, mul_pos (by positivity)
    (ENNReal.toReal_pos hθpos.ne' hθfin), ?_⟩
  have ht := tendsto_radiusPowerRatio_of_densityRatio m μ.toOuterMeasure x hθ
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hθfin]
  exact ht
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
theorem dimensionalBlowup_ball_mass_tendsto
    (μ : Measure (Euclidean n)) (x : Euclidean n) {q : ℝ} (hq : 0 ≤ q)
    (hd : Tendsto (fun t : ℝ => μ (closedBall x t) / ENNReal.ofReal (t ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun i => dimensionalBlowup m μ x (r i) (closedBall 0 R)) atTop
      (𝓝 (ENNReal.ofReal (q * R ^ m))) := by
  have hrR : Tendsto (fun i => r i * R) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hr0.mul_const R
    · exact Eventually.of_forall fun i => mul_pos (hr i) hR
  have ht := ENNReal.Tendsto.mul_const (hd.comp hrR)
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (R ^ m) ≠ ∞))
  rw [← ENNReal.ofReal_mul hq] at ht
  apply ht.congr'
  exact Eventually.of_forall fun i => by
    change (μ (closedBall x (r i * R)) / ENNReal.ofReal ((r i * R) ^ m)) *
      ENNReal.ofReal (R ^ m) = dimensionalBlowup m μ x (r i) (closedBall 0 R)
    rw [dimensionalBlowup, Measure.smul_apply, smul_eq_mul,
      show (fun z : Euclidean n => (r i)⁻¹ • (z - x)) = blowUpMap x (r i) from rfl,
      map_blowUp_apply_closedBall μ x (hr i), mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (hr i).le m), div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
    calc
      μ (closedBall x (r i * R)) *
          ((ENNReal.ofReal (r i ^ m))⁻¹ * (ENNReal.ofReal (R ^ m))⁻¹) *
          ENNReal.ofReal (R ^ m) =
        (ENNReal.ofReal (r i ^ m))⁻¹ * μ (closedBall x (r i * R)) *
          ((ENNReal.ofReal (R ^ m))⁻¹ * ENNReal.ofReal (R ^ m)) := by ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hR m)).ne'
          ENNReal.ofReal_ne_top, mul_one]
theorem dimensionalTangent_ball_law_at_zero
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    {q : ℝ} (hq : 0 < q)
    (hd : Tendsto (fun r : ℝ => μ (closedBall x r) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)))
    (ν : Measure (Euclidean n)) (hν : IsDimensionalTangent m μ ν x) :
    (∀ R : ℝ, 0 < R → ν (closedBall 0 R) = ENNReal.ofReal (q * R ^ m)) ∧
      (0 : Euclidean n) ∈ ν.support := by
  obtain ⟨r, hr, hr0, hlim⟩ := hν.2.2
  let τ (i : ℕ) := dimensionalBlowup m μ x (r i)
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds τ ν
    (fun i => regular_dimensionalBlowup μ inferInstance x (hr i)) hν.1).mp hlim
  have hmass (R : ℝ) (hR : 0 < R) : Tendsto (fun i => τ i (closedBall 0 R)) atTop
      (𝓝 (ENNReal.ofReal (q * R ^ m))) :=
    dimensionalBlowup_ball_mass_tendsto μ x hq.le hd r hr hr0 R hR
  have hball (R : ℝ) (hR : 0 < R) : ν (closedBall 0 R) = ENNReal.ofReal (q * R ^ m) := by
    apply le_antisymm
    · have key (S : ℝ) (hRS : R < S) : ν (closedBall 0 R) ≤ ENNReal.ofReal (q * S ^ m) := by
        calc
          ν (closedBall 0 R) ≤ ν (ball 0 S) := measure_mono (closedBall_subset_ball hRS)
          _ ≤ liminf (fun i => τ i (ball 0 S)) atTop := hb.2 _ isOpen_ball
          _ ≤ liminf (fun i => τ i (closedBall 0 S)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun _ => measure_mono ball_subset_closedBall)
          _ = _ := (hmass S (hR.trans hRS)).liminf_eq
      have hcont : Tendsto (fun S : ℝ => ENNReal.ofReal (q * S ^ m)) (𝓝[>] R)
          (𝓝 (ENNReal.ofReal (q * R ^ m))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_pow m))).tendsto R).mono_left
          nhdsWithin_le_nhds
      exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall key)
    · calc
        ENNReal.ofReal (q * R ^ m) = limsup (fun i => τ i (closedBall 0 R)) atTop :=
          (hmass R hR).limsup_eq.symm
        _ ≤ ν (closedBall 0 R) := hb.1 _ (isCompact_closedBall _ _)
  refine ⟨hball, ?_⟩
  apply Metric.nhds_basis_ball.mem_measureSupport.mpr
  intro R hR
  have hpos : 0 < ν (closedBall 0 (R / 2)) := by
    rw [hball (R / 2) (half_pos hR)]
    exact ENNReal.ofReal_pos.mpr (mul_pos hq (pow_pos (half_pos hR) m))
  exact hpos.trans_le (measure_mono (closedBall_subset_ball (half_lt_self hR)))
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
theorem IsDimensionalTangent.isTangentMeasure
    {μ ν : Measure (Euclidean n)} {x : Euclidean n}
    (h : IsDimensionalTangent m μ ν x) : IsTangentMeasure μ ν x := by
  obtain ⟨hreg, hne, r, hr, hr0, hlim⟩ := h
  refine ⟨hreg, hne, r, fun i => (ENNReal.ofReal ((r i) ^ m))⁻¹,
    hr, ?_, ?_, hr0, hlim⟩
  · intro i
    exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  · intro i
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos (hr i) m)).ne'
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
theorem IsDimensionalTangent.dilate
    {μ ν : Measure (Euclidean n)} [IsLocallyFiniteMeasure μ] {x : Euclidean n}
    (h : IsDimensionalTangent m μ ν x) {s : ℝ} (hs : 0 < s) :
    IsDimensionalTangent m μ (dimensionalBlowup m ν 0 s) x := by
  obtain ⟨hreg, hne, r, hr, hr0, hlim⟩ := h
  refine ⟨regular_dimensionalBlowup ν hreg 0 hs, ?_,
    fun i => r i * s, fun i => mul_pos (hr i) hs, ?_, ?_⟩
  · intro hzero
    have heq := dimensionalBlowup_comp (m := m) ν 0 0 s s⁻¹ hs (inv_pos.mpr hs)
    rw [hzero] at heq
    have : ν = 0 := by simpa [dimensionalBlowup, hs.ne'] using heq.symm
    exact hne this
  · simpa using hr0.mul_const s
  · have hconv := vague_dimensionalBlowup_moving (m := m)
      (fun i => dimensionalBlowup m μ x (r i)) ν
      (fun i => regular_dimensionalBlowup μ inferInstance x (hr i)) hreg hlim
      (fun _ => 0) 0 tendsto_const_nhds (fun _ => s) s
      (fun _ => hs) hs tendsto_const_nhds
    simpa only [dimensionalBlowup_comp _ _ _ _ _ (hr _) hs, smul_zero, add_zero]
      using hconv
theorem isTangentMeasure_smul
    {μ ν : Measure (Euclidean n)} {x : Euclidean n} (h : IsTangentMeasure μ ν x)
    {a : ℝ≥0∞} (ha : 0 < a) (hatop : a < ∞) : IsTangentMeasure μ (a • ν) x := by
  obtain ⟨hreg, hne, r, c, hr, hc, hctop, hr0, hlim⟩ := h
  haveI : ν.Regular := hreg
  refine ⟨Measure.Regular.smul hatop.ne, ?_, r, fun i => a * c i,
    hr, fun i => pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (hc i).ne'),
    fun i => ENNReal.mul_ne_top hatop.ne (hctop i), hr0, ?_⟩
  · intro hzero
    apply hne
    have heq := congrArg (fun ξ : Measure (Euclidean n) => a⁻¹ • ξ) hzero
    simpa [smul_smul, ENNReal.inv_mul_cancel ha.ne' hatop.ne] using heq
  · intro f
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => a.toReal) atTop
      (𝓝 a.toReal)).mul (hlim f)
    simpa only [← smul_smul, integral_smul_measure, smul_eq_mul] using hh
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
theorem isFlat_smul_iff (ν : Measure (Euclidean n)) {c : ℝ≥0∞}
    (hc : 0 < c) (hctop : c < ∞) : IsFlat m (c • ν) ↔ IsFlat m ν := by
  constructor
  · intro h
    have hh := h.smul (ENNReal.inv_pos.mpr hctop.ne)
      (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc.ne'))
    simpa only [smul_smul, ENNReal.inv_mul_cancel hc.ne' hctop.ne, one_smul] using hh
  · exact fun h => h.smul hc hctop
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem dimensionalTangent_ball_constant (hm : 0 < m)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (x : Euclidean n) {q : ℝ} (hq : 0 < q)
    (hd : Tendsto (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)))
    (hu : ∀ ξ, IsTangentMeasure μ ξ x → IsSUniform (m : ℝ) ξ)
    (ν : Measure (Euclidean n)) (hν : IsDimensionalTangent m μ ν x) :
    IsUniformWithConstant m q ν ∧ (0 : Euclidean n) ∈ ν.support := by
  obtain ⟨hball, hzero⟩ := dimensionalTangent_ball_law_at_zero μ x hq hd ν hν
  obtain ⟨_, hreg, _, c, hc, hcball⟩ := hu ν hν.isTangentMeasure
  have heq : ENNReal.ofReal c = ENNReal.ofReal q := by
    simpa only [Real.one_rpow, one_pow, mul_one] using
      (hcball 0 hzero 1 zero_lt_one).symm.trans (hball 1 zero_lt_one)
  have hcq : c = q := by
    have h := congrArg ENNReal.toReal heq
    simpa only [ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hq.le] using h
  subst c
  refine ⟨⟨hreg, ⟨0, hzero⟩, hq, ?_⟩, hzero⟩
  intro z hz R hR
  simpa only [Real.rpow_natCast] using hcball z hz R hR
theorem density_normalization_unitUniform (hm : 0 < m)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (x : Euclidean n) {q : ℝ} (hq : 0 < q)
    (hd : Tendsto (fun r : ℝ ↦ μ (closedBall x r) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal q)))
    (hu : ∀ ξ, IsTangentMeasure μ ξ x → IsSUniform (m : ℝ) ξ) :
    (∀ ν, IsDimensionalTangent m ((ENNReal.ofReal q)⁻¹ • μ) ν x ↔
      IsDimensionalTangent m μ (ENNReal.ofReal q • ν) x) ∧
    (∀ ν, IsDimensionalTangent m ((ENNReal.ofReal q)⁻¹ • μ) ν x → IsUnitUniform m ν) ∧
    (∀ ν : Measure (Euclidean n), IsFlat m (ENNReal.ofReal q • ν) ↔ IsFlat m ν) := by
  let C : ℝ≥0∞ := ENNReal.ofReal q
  have hC : 0 < C := ENNReal.ofReal_pos.mpr hq
  have hCtop : C < ∞ := ENNReal.ofReal_lt_top
  have hCinv : 0 < C⁻¹ := ENNReal.inv_pos.mpr hCtop.ne
  have hCinvtop : C⁻¹ < ∞ := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hC.ne')
  have hequiv (ν : Measure (Euclidean n)) :
      IsDimensionalTangent m (C⁻¹ • μ) ν x ↔ IsDimensionalTangent m μ (C • ν) x := by
    constructor
    · intro hν
      have hh := hν.smul hC hCtop
      simpa only [smul_smul, ENNReal.mul_inv_cancel hC.ne' hCtop.ne, one_smul] using hh
    · intro hν
      have hh := hν.smul hCinv hCinvtop
      simpa only [smul_smul, ENNReal.inv_mul_cancel hC.ne' hCtop.ne, one_smul] using hh
  refine ⟨hequiv, ?_, fun ν => isFlat_smul_iff ν hC hCtop⟩
  intro ν hν
  obtain ⟨hconst, hzero⟩ := dimensionalTangent_ball_constant hm μ x hq hd hu (C • ν)
    ((hequiv ν).mp hν)
  have hscaled := uniformWithConstant_smul (C • ν) hconst (inv_pos.mpr hq)
  have hunit : IsUniformWithConstant m 1 ν := by
    simpa only [C, inv_mul_cancel₀ hq.ne', ENNReal.ofReal_inv_of_pos hq,
      smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne'
        ENNReal.ofReal_ne_top, one_smul] using hscaled
  rw [measure_support_smul ν hC.ne'] at hzero
  exact (isUnitUniform_iff_constant_one ν).mpr ⟨hunit, hzero⟩
end Preiss
end
section
open Metric Set Filter Topology
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem dist_affine_rescale (a y z : E) {r : ℝ} (hr : 0 < r) :
    dist (a + r • y) z = r * dist y (r⁻¹ • (z - a)) := by
  have heq : a + r • y - z = r • (y - r⁻¹ • (z - a)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm]
theorem exists_points_rescaled_tendsto_of_infDist
    (D : Set E) (hD : D.Nonempty) (a y : E) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hlim : Tendsto (fun i => infDist (a + r i • y) D / r i) atTop (𝓝 0)) :
    ∃ z : ℕ → E, (∀ i, z i ∈ D) ∧
      Tendsto (fun i => (r i)⁻¹ • (z i - a)) atTop (𝓝 y) := by
  classical
  have hchoose (i : ℕ) : ∃ z ∈ D,
      dist (a + r i • y) z < infDist (a + r i • y) D + r i / ((i : ℝ) + 1) := by
    apply (infDist_lt_iff hD).mp
    exact lt_add_of_pos_right _ (div_pos (hr i) (by positivity))
  choose z hz hdist using hchoose
  refine ⟨z, hz, ?_⟩
  have hbound (i : ℕ) : dist ((r i)⁻¹ • (z i - a)) y ≤
      infDist (a + r i • y) D / r i + 1 / ((i : ℝ) + 1) := by
    have hid : dist ((r i)⁻¹ • (z i - a)) y = dist (a + r i • y) (z i) / r i := by
      rw [dist_affine_rescale a y (z i) (hr i), mul_div_cancel_left₀ _ (hr i).ne', dist_comm]
    rw [hid]
    calc dist (a + r i • y) (z i) / r i ≤
        (infDist (a + r i • y) D + r i / ((i : ℝ) + 1)) / r i :=
          div_le_div_of_nonneg_right (hdist i).le (hr i).le
      _ = _ := by rw [add_div, div_right_comm (r i), div_self (hr i).ne']
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hbound
    (by simpa using hlim.add tendsto_one_div_add_atTop_nhds_zero_nat)
end Preiss
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
theorem measure_toMeasurable_inter_eq_zero_of_disjoint {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (D U : Set α)
    (hD : μ D ≠ ∞) (hU : MeasurableSet U) (hdisj : Disjoint D U) :
    μ (toMeasurable μ D ∩ U) = 0 := by
  rw [μ.measure_toMeasurable_inter hU hD, hdisj.inter_eq, measure_empty]
end Preiss
end
section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace Preiss
variable {n m : ℕ}
def IsMeasureDensityOnePoint (μ : Measure (Euclidean n)) (H : Set (Euclidean n))
    (a : Euclidean n) : Prop :=
  ∀ γ : ℝ≥0∞, 0 < γ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    μ (closedBall a ρ \ H) ≤ γ * μ (closedBall a ρ)
theorem dist_set_rescaled_tendsto_zero_of_densityOne
    (μ ν : Measure (Euclidean n)) (hμ : μ.Regular) (hν : ν.Regular)
    (D : Set (Euclidean n)) (hD : μ D ≠ ∞) (a : Euclidean n)
    (hdens : IsMeasureDensityOnePoint μ (toMeasurable μ D) a)
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    (hlim : Measure.WeaklyConverges (fun i => dimensionalBlowup m μ a (r i)) ν)
    (y : Euclidean n) (hy : y ∈ ν.support) :
    Tendsto (fun i => infDist (a + r i • y) D / r i) atTop (𝓝 0) := by
  classical
  letI : ν.Regular := hν
  let τ (i : ℕ) := dimensionalBlowup m μ a (r i)
  let c (i : ℕ) : ℝ≥0∞ := (ENNReal.ofReal ((r i) ^ m))⁻¹
  have hτreg (i : ℕ) : (τ i).Regular := regular_dimensionalBlowup μ hμ a (hr i)
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds τ ν hτreg hν).mp hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpos : 0 < ν (ball y ε) :=
    (Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds y hε)
  obtain ⟨δ, hδ, hδν⟩ := exists_between hpos
  have hlow : ∀ᶠ i in atTop, δ < τ i (ball y ε) :=
    eventually_lt_of_lt_liminf (hδν.trans_le (hb.2 _ isOpen_ball))
  let S := ‖y‖ + ε + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hballsub : ball y ε ⊆ closedBall (0 : Euclidean n) S := by
    intro z hz
    have hz' : dist z y < ε := hz
    have htri := dist_triangle z y 0
    change dist z 0 ≤ S
    dsimp [S]
    simp only [dist_zero_right] at htri ⊢
    linarith
  let M : ℝ≥0∞ := ν (closedBall 0 S) + 1
  have hMtop : M ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨(isCompact_closedBall (0 : Euclidean n) S).measure_lt_top.ne, ENNReal.one_ne_top⟩
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hmass : ∀ᶠ i in atTop, τ i (closedBall 0 S) ≤ M := by
    apply (eventually_lt_of_limsup_lt ?_).mono fun _ hi => hi.le
    exact (hb.1 _ (isCompact_closedBall _ _)).trans_lt
      (ENNReal.lt_add_right (isCompact_closedBall (0 : Euclidean n) S).measure_lt_top.ne one_ne_zero)
  have hrad : Tendsto (fun i => r i * S) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hr0.mul_const S
    · exact Eventually.of_forall fun i => mul_pos (hr i) hS
  have hdensevent := hrad.eventually (hdens (δ / M) (ENNReal.div_pos hδ.ne' hMtop))
  filter_upwards [hlow, hmass, hdensevent] with i hi hmass hiD
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg infDist_nonneg (hr i).le)]
  by_contra hnot
  have hfar : ε * r i ≤ infDist (a + r i • y) D :=
    (le_div_iff₀ (hr i)).mp (not_lt.mp hnot)
  let U := blowUpMap a (r i) ⁻¹' ball y ε
  have hU : MeasurableSet U := (measurable_blowUpMap a (r i)) measurableSet_ball
  have hdisj : Disjoint D U := by
    apply Set.disjoint_left.mpr
    intro z hzD hzU
    have hz : dist y (blowUpMap a (r i) z) < ε := by
      simpa only [U, mem_preimage, mem_ball, dist_comm] using hzU
    have hdist : dist (a + r i • y) z < ε * r i := by
      rw [dist_affine_rescale a y z (hr i)]
      exact (mul_lt_mul_of_pos_left hz (hr i)).trans_eq (mul_comm _ _)
    exact (not_lt_of_ge (hfar.trans (infDist_le_dist_of_mem hzD))) hdist
  have hnull := measure_toMeasurable_inter_eq_zero_of_disjoint μ D U hD hU hdisj
  have hhole : μ U = μ (U \ toMeasurable μ D) := by
    rw [← measure_inter_add_sdiff U (measurableSet_toMeasurable μ D), inter_comm,
      hnull, zero_add]
  have hsub : U ⊆ closedBall a (r i * S) := by
    rw [← blowUpMap_preimage_closedBall a (hr i) S]
    exact preimage_mono hballsub
  have hsmall : τ i (ball y ε) ≤ δ := by
    calc
      τ i (ball y ε) = c i * μ U := by
        change (c i • μ.map (blowUpMap a (r i))) (ball y ε) = _
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply
          (measurable_blowUpMap a (r i)) measurableSet_ball]
      _ = c i * μ (U \ toMeasurable μ D) := by rw [hhole]
      _ ≤ c i * μ (closedBall a (r i * S) \ toMeasurable μ D) :=
        mul_le_mul' le_rfl (measure_mono (sdiff_subset_sdiff_left hsub))
      _ ≤ c i * ((δ / M) * μ (closedBall a (r i * S))) := mul_le_mul' le_rfl hiD
      _ = (δ / M) * τ i (closedBall 0 S) := by
        change _ = (δ / M) * (c i • μ.map (blowUpMap a (r i))) (closedBall 0 S)
        rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ a (hr i)]
        ac_rfl
      _ ≤ (δ / M) * M := mul_le_mul' le_rfl hmass
      _ = δ := ENNReal.div_mul_cancel hMpos.ne' hMtop
  exact (not_lt_of_ge hsmall) hi
end Preiss
end
section
open Filter Topology
open scoped PiCountable
namespace Preiss
variable {A B : Type*}
noncomputable def countableCoordinateMap (f : ℕ → A → ℝ) (a : A) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (2 : ℝ)⁻¹ ^ (j + 1) * f j a
theorem countableCoordinateMap_injective (f : ℕ → A → ℝ)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b) :
    Function.Injective (countableCoordinateMap f) := by
  intro a b hab
  apply hsep a b
  intro j
  have h := congrFun hab (j + 1)
  change (2 : ℝ)⁻¹ ^ (j + 1) * f j a = (2 : ℝ)⁻¹ ^ (j + 1) * f j b at h
  exact mul_left_cancel₀ (by positivity : (2 : ℝ)⁻¹ ^ (j + 1) ≠ 0) h
noncomputable abbrev countableCoordinateMetric (f : ℕ → A → ℝ)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b) : MetricSpace A :=
  MetricSpace.induced (countableCoordinateMap f)
    (countableCoordinateMap_injective f hsep) PiCountable.metricSpace
theorem countableCoordinateMetric_dist (f : ℕ → A → ℝ)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b) (a b : A) :
    letI := countableCoordinateMetric f hsep
    dist a b = ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) * min 1 |f j a - f j b| := by
  letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  change dist (countableCoordinateMap f a) (countableCoordinateMap f b) = _
  rw [PiCountable.dist_eq_tsum,
    (PiCountable.dist_summable (countableCoordinateMap f a)
      (countableCoordinateMap f b)).tsum_eq_zero_add]
  simp only [countableCoordinateMap, Encodable.encode_nat, dist_self, pow_zero,
    min_eq_right (by norm_num : (0 : ℝ) ≤ 1), zero_add]
  apply tsum_congr
  intro j
  rw [Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹ ^ (j + 1)),
    mul_min_of_nonneg 1 |f j a - f j b| (by positivity)]
  rw [mul_one]
theorem countableCoordinateMetric_tendsto_iff (f : ℕ → A → ℝ)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b)
    (g : B → A) (l : Filter B) (a : A) :
    letI := countableCoordinateMetric f hsep
    Tendsto g l (𝓝 a) ↔ ∀ j, Tendsto (fun b => f j (g b)) l (𝓝 (f j a)) := by
  letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  letI := countableCoordinateMetric f hsep
  have hemb : Topology.IsEmbedding (countableCoordinateMap f) :=
    (countableCoordinateMap_injective f hsep).isEmbedding_induced
  rw [hemb.tendsto_nhds_iff, tendsto_pi_nhds]
  constructor
  · intro h j
    have hw : (2 : ℝ)⁻¹ ^ (j + 1) ≠ 0 := by positivity
    have hj := (h (j + 1)).const_mul (((2 : ℝ)⁻¹ ^ (j + 1))⁻¹)
    simpa only [Function.comp_apply, countableCoordinateMap, ← mul_assoc,
      inv_mul_cancel₀ hw, one_mul] using hj
  · intro h j
    cases j with
    | zero => exact tendsto_const_nhds
    | succ j =>
        simpa only [Function.comp_apply, countableCoordinateMap] using
          (h j).const_mul ((2 : ℝ)⁻¹ ^ (j + 1))
end Preiss
end
section
open Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {X : Type*} [TopologicalSpace X]
structure DenseCompactTestFamily (X : Type*) [TopologicalSpace X] where
  tests : ℕ → C_c(X, ℝ)
  cutoffs : ∀ K : Set X, IsCompact K → ∃ j,
    (∀ x, 0 ≤ tests j x) ∧ ∀ x ∈ K, 1 ≤ tests j x
  approximation : ∀ f : C_c(X, ℝ), ∃ K : Set X, IsCompact K ∧ tsupport f ⊆ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ j, tsupport (tests j) ⊆ K ∧
      ∀ x, |tests j x - f x| < ε
theorem dense_continuousMap_uniform_approximation
    (g : ℕ → C(X, ℝ)) (hg : DenseRange g) (f : C(X, ℝ))
    (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ j, ∀ x ∈ K, |g j x - f x| < ε := by
  have hb : (𝓝 f).HasBasis (fun p : Set X × ℝ => IsCompact p.1 ∧ 0 < p.2)
      (fun p => {g : C(X, ℝ) | ∀ x ∈ p.1, dist (g x) (f x) < p.2}) :=
    nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity
  obtain ⟨j, hj⟩ := hg.mem_nhds (hb.mem_of_mem (i := (K, ε)) ⟨hK, hε⟩)
  exact ⟨j, fun x hx => by simpa only [Real.dist_eq] using hj x hx⟩
theorem exists_denseCompactTestFamily [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : Nonempty (DenseCompactTestFamily X) := by
  classical
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq C(X, ℝ)
  let K : CompactExhaustion X := default
  have hcut (N : ℕ) : ∃ u : C_c(X, ℝ), EqOn u 1 (K N) ∧
      tsupport u ⊆ K (N + 1) ∧ ∀ x, u x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨v, hvone, hvcompact, hvsupport, hvbounds⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen (K.isCompact N)
        isOpen_interior (K.subset_interior_succ N)
    exact ⟨⟨v, hvcompact⟩, hvone, hvsupport.trans interior_subset, hvbounds⟩
  choose u huone husupport hubounds using hcut
  let T (N : ℕ) : ℕ → C_c(X, ℝ)
    | 0 => u N
    | j + 1 => g j • u N
  let tests (i : ℕ) := T (Nat.unpair i).1 (Nat.unpair i).2
  have htest0 (N : ℕ) : tests (Nat.pair N 0) = u N := by simp [tests, T]
  have htestsucc (N j : ℕ) : tests (Nat.pair N (j + 1)) = g j • u N := by
    simp [tests, T]
  refine ⟨⟨tests, ?_, ?_⟩⟩
  · intro S hS
    obtain ⟨N, hSN⟩ := K.exists_superset_of_isCompact hS
    refine ⟨Nat.pair N 0, ?_, ?_⟩
    · intro x
      rw [htest0]
      exact (hubounds N x).1
    · intro x hx
      rw [htest0]
      exact (huone N (hSN hx)).ge
  · intro f
    obtain ⟨N, hfN⟩ := K.exists_superset_of_isCompact f.hasCompactSupport
    have hfK : tsupport f ⊆ K (N + 1) := hfN.trans (K.subset (Nat.le_succ N))
    refine ⟨K (N + 1), K.isCompact _, hfK, ?_⟩
    intro ε hε
    obtain ⟨j, hj⟩ := dense_continuousMap_uniform_approximation g hg f.toContinuousMap
      (K (N + 1)) (K.isCompact _) ε hε
    refine ⟨Nat.pair N (j + 1), ?_, ?_⟩
    · rw [htestsucc]
      exact (tsupport_smul_subset_right (g j) (u N)).trans (husupport N)
    · intro x
      rw [htestsucc]
      change |g j x * u N x - f x| < ε
      by_cases hx : x ∈ K (N + 1)
      · have huf : u N x * f x = f x := by
          by_cases hxf : x ∈ tsupport f
          · rw [huone N (hfN hxf), Pi.one_apply, one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hxf, mul_zero]
        have heq : g j x * u N x - f x = u N x * (g j x - f x) := by
          rw [mul_sub, huf, mul_comm]
        rw [heq, abs_mul, abs_of_nonneg (hubounds N x).1]
        calc u N x * |g j x - f x| ≤ 1 * |g j x - f x| :=
            mul_le_mul_of_nonneg_right (hubounds N x).2 (abs_nonneg _)
          _ = |g j x - f x| := one_mul _
          _ < ε := hj x hx
      · have hu0 : u N x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (husupport N h))
        have hf0 : f x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
        simpa only [hu0, hf0, mul_zero, sub_self, abs_zero] using hε
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Metric Topology
open scoped CompactlySupported
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
theorem weaklyConverges_iff_denseCompactTests
    (F : DenseCompactTestFamily X)
    (μ : ℕ → Measure X) (ν : Measure X)
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular) :
    Measure.WeaklyConverges μ ν ↔ ∀ j,
      Tendsto (fun i => ∫ x, F.tests j x ∂μ i) atTop (𝓝 (∫ x, F.tests j x ∂ν)) := by
  constructor
  · exact fun h j => h (F.tests j)
  · intro h f
    letI : ν.Regular := hν
    obtain ⟨K, hK, hfK, happ⟩ := F.approximation f
    obtain ⟨j₀, hnonneg, hone⟩ := F.cutoffs K hK
    let u := F.tests j₀
    let C := (∫ x, u x ∂ν) + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos (integral_nonneg hnonneg) zero_lt_one
    have hbound : ∀ᶠ i in atTop, (∫ x, u x ∂μ i) < C :=
      (h j₀).eventually_lt_const (lt_add_one _)
    have hνbound : (∫ x, u x ∂ν) < C := lt_add_one _
    have estimate (ρ : Measure X) (hρ : ρ.Regular)
        (j : ℕ) (hjK : tsupport (F.tests j) ⊆ K)
        (δ : ℝ) (hδ : 0 ≤ δ) (herr : ∀ x, |F.tests j x - f x| ≤ δ) :
        |(∫ x, F.tests j x ∂ρ) - ∫ x, f x ∂ρ| ≤ δ * ∫ x, u x ∂ρ := by
      letI : ρ.Regular := hρ
      have hdom (x : X) : ‖F.tests j x - f x‖ ≤ δ * u x := by
        by_cases hx : x ∈ K
        · change |F.tests j x - f x| ≤ δ * u x
          calc |F.tests j x - f x| ≤ δ := herr x
            _ = δ * 1 := (mul_one _).symm
            _ ≤ δ * u x := mul_le_mul_of_nonneg_left (hone x hx) hδ
        · have ht0 : F.tests j x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hx' => hx (hjK hx'))
          have hf0 : f x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hx' => hx (hfK hx'))
          rw [ht0, hf0, sub_self, norm_zero]
          exact mul_nonneg hδ (hnonneg x)
      have he := norm_integral_le_of_norm_le (u.integrable.const_mul δ)
        (ae_of_all ρ hdom)
      rw [← integral_sub (F.tests j).integrable f.integrable]
      simpa only [Real.norm_eq_abs, integral_const_mul] using he
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (3 * C)
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hC)
    have hδC : δ * C = ε / 3 := by
      dsimp [δ]
      field_simp [hC.ne']
    obtain ⟨j, hjK, hj⟩ := happ δ hδ
    have hevent := Metric.tendsto_nhds.mp (h j) (ε / 3) (by positivity)
    filter_upwards [hbound, hevent] with i hi hi'
    have hsource : dist (∫ x, f x ∂μ i) (∫ x, F.tests j x ∂μ i) < ε / 3 := by
      rw [dist_comm, Real.dist_eq]
      apply (estimate (μ i) (hμ i) j hjK δ hδ.le (fun x => (hj x).le)).trans_lt
      calc δ * (∫ x, u x ∂μ i) < δ * C := mul_lt_mul_of_pos_left hi hδ
        _ = ε / 3 := hδC
    have htarget : dist (∫ x, F.tests j x ∂ν) (∫ x, f x ∂ν) < ε / 3 := by
      rw [Real.dist_eq]
      apply (estimate ν hν j hjK δ hδ.le (fun x => (hj x).le)).trans_lt
      calc δ * (∫ x, u x ∂ν) < δ * C := mul_lt_mul_of_pos_left hνbound hδ
        _ = ε / 3 := hδC
    calc dist (∫ x, f x ∂μ i) (∫ x, f x ∂ν)
        ≤ dist (∫ x, f x ∂μ i) (∫ x, F.tests j x ∂μ i) +
          dist (∫ x, F.tests j x ∂μ i) (∫ x, f x ∂ν) := dist_triangle _ _ _
      _ ≤ dist (∫ x, f x ∂μ i) (∫ x, F.tests j x ∂μ i) +
          (dist (∫ x, F.tests j x ∂μ i) (∫ x, F.tests j x ∂ν) +
           dist (∫ x, F.tests j x ∂ν) (∫ x, f x ∂ν)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hsource (add_lt_add hi' htarget)
      _ = ε := by ring
theorem measure_eq_of_denseCompactTests
    (F : DenseCompactTestFamily X)
    (μ ν : Measure X) (hμ : μ.Regular) (hν : ν.Regular)
    (h : ∀ j, (∫ x, F.tests j x ∂μ) = ∫ x, F.tests j x ∂ν) : μ = ν := by
  letI : μ.Regular := hμ
  letI : ν.Regular := hν
  have hvague := (weaklyConverges_iff_denseCompactTests F (fun _ => μ) ν
    (fun _ => hμ) hν).mpr (fun j => by rw [h j]; exact tendsto_const_nhds)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique tendsto_const_nhds (hvague f)
end Preiss
end
section
open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported
noncomputable section
namespace Preiss
abbrev RegularEuclideanMeasure (n : ℕ) :=
  {μ : Measure (Euclidean n) // μ.Regular}
def vagueTestDistance {n : ℕ} (f : ℕ → C_c(Euclidean n, ℝ))
    (μ ν : RegularEuclideanMeasure n) : ℝ :=
  ∑' j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) *
    min 1 |(∫ x, f j x ∂μ.val) - ∫ x, f j x ∂ν.val|
structure VagueMetrization (n : ℕ) where
  tests : ℕ → C_c(Euclidean n, ℝ)
  metric : MetricSpace (RegularEuclideanMeasure n)
  distance_eq : letI := metric
    ∀ μ ν, dist μ ν = vagueTestDistance tests μ ν
  cutoffs : ∀ R : ℝ, 0 < R → ∃ j,
    (∀ x, 0 ≤ tests j x) ∧ ∀ x ∈ closedBall (0 : Euclidean n) R, 1 ≤ tests j x
  tendsto_iff : ∀ (μ : ℕ → RegularEuclideanMeasure n) (ν : RegularEuclideanMeasure n),
    letI := metric
    Tendsto μ atTop (𝓝 ν) ↔ Measure.WeaklyConverges (fun i => (μ i).val) ν.val
noncomputable def vagueMetrizationOfDenseCompactTests {n : ℕ}
    (F : DenseCompactTestFamily (Euclidean n)) : VagueMetrization n := by
  let coordinates (j : ℕ) (μ : RegularEuclideanMeasure n) := ∫ x, F.tests j x ∂μ.val
  have hsep (μ ν : RegularEuclideanMeasure n)
      (h : ∀ j, coordinates j μ = coordinates j ν) : μ = ν := by
    apply Subtype.ext
    exact measure_eq_of_denseCompactTests F μ.val ν.val μ.property ν.property h
  refine ⟨F.tests, countableCoordinateMetric coordinates hsep, ?_, ?_, ?_⟩
  · intro μ ν
    exact countableCoordinateMetric_dist coordinates hsep μ ν
  · intro R hR
    exact F.cutoffs (closedBall (0 : Euclidean n) R) (isCompact_closedBall _ _)
  · intro μ ν
    exact (countableCoordinateMetric_tendsto_iff coordinates hsep μ atTop ν).trans
      (weaklyConverges_iff_denseCompactTests F (fun i => (μ i).val) ν.val
        (fun i => (μ i).property) ν.property).symm
theorem exists_vagueMetrization (n : ℕ) : Nonempty (VagueMetrization n) := by
  obtain ⟨F⟩ := exists_denseCompactTestFamily (X := Euclidean n)
  exact ⟨vagueMetrizationOfDenseCompactTests F⟩
theorem vague_diagonal_selection {n : ℕ}
    (μ : ℕ → ℕ → Measure (Euclidean n)) (ν : ℕ → Measure (Euclidean n))
    (ξ : Measure (Euclidean n)) (hμ : ∀ i j, (μ i j).Regular)
    (hν : ∀ i, (ν i).Regular) (hξ : ξ.Regular)
    (hrows : ∀ i, Measure.WeaklyConverges (μ i) (ν i))
    (hlim : Measure.WeaklyConverges ν ξ) (P : ℕ → ℕ → Prop)
    (hP : ∀ i, ∀ᶠ j in atTop, P i j) :
    ∃ j : ℕ → ℕ, (∀ i, i ≤ j i ∧ P i (j i)) ∧
      Measure.WeaklyConverges (fun i => μ i (j i)) ξ := by
  classical
  obtain ⟨M⟩ := exists_vagueMetrization n
  letI := M.metric
  let η (i j : ℕ) : RegularEuclideanMeasure n := ⟨μ i j, hμ i j⟩
  let ζ (i : ℕ) : RegularEuclideanMeasure n := ⟨ν i, hν i⟩
  let ξ' : RegularEuclideanMeasure n := ⟨ξ, hξ⟩
  have hrow (i : ℕ) : Tendsto (η i) atTop (𝓝 (ζ i)) :=
    (M.tendsto_iff (η i) (ζ i)).mpr (hrows i)
  have hseq : Tendsto ζ atTop (𝓝 ξ') := (M.tendsto_iff ζ ξ').mpr hlim
  have hselect (i : ℕ) : ∃ j, i ≤ j ∧ P i j ∧
      dist (ζ i) (η i j) < 1 / ((i : ℝ) + 1) := by
    have hevent := Metric.tendsto_nhds.mp (hrow i) (1 / ((i : ℝ) + 1)) (by positivity)
    have hboth : ∀ᶠ j in atTop, i ≤ j ∧ P i j ∧
        dist (ζ i) (η i j) < 1 / ((i : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop i, hP i, hevent] with j hj hPj hdj
      exact ⟨hj, hPj, by rwa [dist_comm]⟩
    exact hboth.exists
  choose j hjge hjP hjdist using hselect
  have hdist : Tendsto (fun i => dist (ζ i) (η i (j i))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hjdist i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hdiag := hseq.congr_dist hdist
  exact ⟨j, fun i => ⟨hjge i, hjP i⟩,
    (M.tendsto_iff (fun i => η i (j i)) ξ').mp hdiag⟩
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem dimensionalTangent_of_metric_approximation (M : VagueMetrization n)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (a : Euclidean n)
    (η : RegularEuclideanMeasure n) (hη : η.val ≠ 0) :
    letI := M.metric
    (∀ ε > 0, ∀ δ > 0, ∃ (r : ℝ) (hr : 0 < r), r < δ ∧
      dist (⟨dimensionalBlowup m μ a r, regular_dimensionalBlowup μ inferInstance a hr⟩ :
        RegularEuclideanMeasure n) η < ε) → IsDimensionalTangent m μ η.val a := by
  classical
  letI := M.metric
  intro h
  choose r hr hsmall hclose using fun i : ℕ =>
    h (1 / ((i : ℝ) + 1)) (by positivity) (1 / ((i : ℝ) + 1)) (by positivity)
  have hr0 : Tendsto r atTop (𝓝 0) := squeeze_zero (fun i => (hr i).le)
    (fun i => (hsmall i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let τ (i : ℕ) : RegularEuclideanMeasure n :=
    ⟨dimensionalBlowup m μ a (r i), regular_dimensionalBlowup μ inferInstance a (hr i)⟩
  have ht : Tendsto τ atTop (𝓝 η) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (hclose i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨η.property, hη, r, hr, hr0, (M.tendsto_iff τ η).mp ht⟩
theorem exists_metric_separation_of_not_dimensionalTangent (M : VagueMetrization n)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (a : Euclidean n)
    (η : RegularEuclideanMeasure n) (hη : η.val ≠ 0)
    (hnot : ¬ IsDimensionalTangent m μ η.val a) :
    letI := M.metric
    ∃ ε > 0, ∃ δ > 0, ∀ (r : ℝ) (hr : 0 < r), r < δ →
      ε ≤ dist (⟨dimensionalBlowup m μ a r, regular_dimensionalBlowup μ inferInstance a hr⟩ :
        RegularEuclideanMeasure n) η := by
  classical
  letI := M.metric
  have h := mt (dimensionalTangent_of_metric_approximation M μ a η hη) hnot
  push_neg at h
  exact h
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem vague_dimensionalBlowup_moving_center
    (μ ν : Measure (Euclidean n)) (hμ : μ.Regular) (hν : ν.Regular)
    (a : Euclidean n) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (hlim : Measure.WeaklyConverges (fun i => dimensionalBlowup m μ a (r i)) ν)
    (a' : ℕ → Euclidean n) (y : Euclidean n)
    (hcenters : Tendsto (fun i => (r i)⁻¹ • (a' i - a)) atTop (𝓝 y)) :
    Measure.WeaklyConverges (fun i => dimensionalBlowup m μ (a' i) (r i))
      (dimensionalBlowup m ν y 1) := by
  have hconv := vague_dimensionalBlowup_moving (m := m)
    (fun i => dimensionalBlowup m μ a (r i)) ν
    (fun i => regular_dimensionalBlowup μ hμ a (hr i)) hν hlim
    (fun i => (r i)⁻¹ • (a' i - a)) y hcenters (fun _ => 1) 1
    (fun _ => zero_lt_one) zero_lt_one tendsto_const_nhds
  have heq (i : ℕ) : a + r i • ((r i)⁻¹ • (a' i - a)) = a' i := by
    rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
    abel
  simpa only [dimensionalBlowup_comp _ _ _ _ _ (hr _) zero_lt_one, heq, mul_one]
    using hconv
theorem dimensionalBlowup_one_ne_zero_of_mem_support (ν : Measure (Euclidean n))
    (y : Euclidean n) (hy : y ∈ ν.support) : dimensionalBlowup m ν y 1 ≠ 0 := by
  have hs : (0 : Euclidean n) ∈ (dimensionalBlowup m ν y 1).support := by
    rw [dimensionalBlowup_support ν y zero_lt_one]
    exact ⟨y, hy, by simp⟩
  intro hz
  simpa [hz] using hs
end Preiss
end
section
namespace Preiss
variable {A : Type*}
theorem countableCoordinateMetric_secondCountable (f : ℕ → A → ℝ)
    (hsep : ∀ a b, (∀ j, f j a = f j b) → a = b) :
    letI := countableCoordinateMetric f hsep
    SecondCountableTopology A := by
  letI : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  letI := countableCoordinateMetric f hsep
  exact TopologicalSpace.secondCountableTopology_induced A (ℕ → ℝ) (countableCoordinateMap f)
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_secondCountable_vagueMetrization (n : ℕ) :
    ∃ M : VagueMetrization n, letI := M.metric
      SecondCountableTopology (RegularEuclideanMeasure n) := by
  obtain ⟨F⟩ := exists_denseCompactTestFamily (X := Euclidean n)
  refine ⟨vagueMetrizationOfDenseCompactTests F, ?_⟩
  exact countableCoordinateMetric_secondCountable
    (fun j (μ : RegularEuclideanMeasure n) => ∫ x, F.tests j x ∂μ.val)
    (fun μ ν h => Subtype.ext (measure_eq_of_denseCompactTests F μ.val ν.val
      μ.property ν.property h))
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem measure_eq_zero_of_recenter_separation (M : VagueMetrization n)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (D : Set (Euclidean n)) (hDfinite : μ D ≠ ∞)
    (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (q : RegularEuclideanMeasure n) :
    letI := M.metric
    (∀ a ∈ D, ∃ (ν : Measure (Euclidean n)) (y : Euclidean n)
        (η : RegularEuclideanMeasure n),
      IsDimensionalTangent m μ ν a ∧ y ∈ ν.support ∧
      η.val = dimensionalBlowup m ν y 1 ∧ dist η q < ρ ∧
      ∀ (t : ℝ) (ht : 0 < t), t < δ →
        4 * ρ ≤ dist (⟨dimensionalBlowup m μ a t,
          regular_dimensionalBlowup μ inferInstance a ht⟩ : RegularEuclideanMeasure n) η) →
      μ D = 0 := by
  classical
  letI := M.metric
  intro hbad
  by_contra hpos
  obtain ⟨N, hN0, hpoint⟩ := exists_null_of_not_density_point μ inferInstance
    (measurableSet_toMeasurable μ D)
  have hne : (D \ N).Nonempty := by
    by_contra hn
    apply hpos
    apply measure_mono_null ?_ hN0
    intro x hx
    by_contra hxN
    exact hn ⟨x, hx, hxN⟩
  obtain ⟨a, ha, haN⟩ := hne
  have hdens : IsMeasureDensityOnePoint μ (toMeasurable μ D) a :=
    hpoint a ⟨subset_toMeasurable μ D ha, haN⟩
  obtain ⟨ν, y, η, hν, hy, hηeq, hηq, hsep⟩ := hbad a ha
  obtain ⟨r, hr, hr0, hlim⟩ := hν.2.2
  have hdist := dist_set_rescaled_tendsto_zero_of_densityOne μ ν inferInstance hν.1
    D hDfinite a hdens r hr hr0 hlim y hy
  obtain ⟨a', ha', hcenters⟩ := exists_points_rescaled_tendsto_of_infDist D ⟨a, ha⟩ a y r hr hdist
  have hconv := vague_dimensionalBlowup_moving_center μ ν inferInstance hν.1 a r hr hlim a' y hcenters
  rw [← hηeq] at hconv
  let τ (i : ℕ) : RegularEuclideanMeasure n :=
    ⟨dimensionalBlowup m μ (a' i) (r i), regular_dimensionalBlowup μ inferInstance (a' i) (hr i)⟩
  have ht : Tendsto τ atTop (𝓝 η) := (M.tendsto_iff τ η).mpr hconv
  have hclose : ∀ᶠ i in atTop, dist (τ i) η < ρ := Metric.tendsto_nhds.mp ht ρ hρ
  obtain ⟨i, hi, hri⟩ := (hclose.and (hr0.eventually_lt_const hδ)).exists
  obtain ⟨νi, yi, ηi, hνi, hyi, hηieq, hηiq, hsepi⟩ := hbad (a' i) (ha' i)
  have hfar := hsepi (r i) (hr i) hri
  change 4 * ρ ≤ dist (τ i) ηi at hfar
  have hηiq' : dist q ηi < ρ := by rwa [dist_comm]
  have htri₁ := dist_triangle (τ i) η ηi
  have htri₂ := dist_triangle η q ηi
  linarith
theorem ae_recenter_dimensionalTangent_of_locallyFinite (μ : Measure (Euclidean n))
    [IsLocallyFiniteMeasure μ] :
    ∀ᵐ a ∂μ, ∀ ν : Measure (Euclidean n), IsDimensionalTangent m μ ν a →
      ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r →
        IsDimensionalTangent m μ (dimensionalBlowup m ν y r) a := by
  classical
  obtain ⟨M, hM⟩ := exists_secondCountable_vagueMetrization n
  letI := M.metric
  letI : SecondCountableTopology (RegularEuclideanMeasure n) := hM
  letI : Nonempty (RegularEuclideanMeasure n) := ⟨⟨0, inferInstance⟩⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (RegularEuclideanMeasure n)
  let ρ (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
  have hρ (l : ℕ) : 0 < ρ l := by dsimp [ρ]; positivity
  let D (l k j N : ℕ) : Set (Euclidean n) := {a | ‖a‖ ≤ (N : ℝ) ∧
    ∃ (ν : Measure (Euclidean n)) (y : Euclidean n) (η : RegularEuclideanMeasure n),
      IsDimensionalTangent m μ ν a ∧ y ∈ ν.support ∧
      η.val = dimensionalBlowup m ν y 1 ∧ dist η (q j) < ρ l ∧
      ∀ (t : ℝ) (ht : 0 < t), t < ρ k →
        4 * ρ l ≤ dist (⟨dimensionalBlowup m μ a t,
          regular_dimensionalBlowup μ inferInstance a ht⟩ : RegularEuclideanMeasure n) η}
  have hnull (l k j N : ℕ) : μ (D l k j N) = 0 := by
    have hsub : D l k j N ⊆ closedBall (0 : Euclidean n) (N : ℝ) := by
      intro a ha
      simpa only [mem_closedBall, dist_zero_right] using ha.1
    have hfin : μ (D l k j N) ≠ ∞ :=
      ((measure_mono hsub).trans_lt (isCompact_closedBall (0 : Euclidean n) (N : ℝ)).measure_lt_top).ne
    exact measure_eq_zero_of_recenter_separation M μ (D l k j N) hfin
      (ρ l) (ρ k) (hρ l) (hρ k) (q j) (fun a ha => ha.2)
  have hae : ∀ᵐ a ∂μ, ∀ l k j N : ℕ, a ∉ D l k j N := by
    simp only [ae_all_iff]
    intro l k j N
    apply ae_iff.mpr
    simpa only [not_not, setOf_mem_eq] using hnull l k j N
  filter_upwards [hae] with a ha
  intro ν hν y hy s hs
  have hbase : IsDimensionalTangent m μ (dimensionalBlowup m ν y 1) a := by
    let η : RegularEuclideanMeasure n :=
      ⟨dimensionalBlowup m ν y 1, regular_dimensionalBlowup ν hν.1 y zero_lt_one⟩
    by_contra hnot
    obtain ⟨ε, hε, δ, hδ, hsep⟩ := exists_metric_separation_of_not_dimensionalTangent
      M μ a η (dimensionalBlowup_one_ne_zero_of_mem_support ν y hy) hnot
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨j, hj⟩ := hq.mem_nhds (ball_mem_nhds η (hρ l))
    have hηq : dist η (q j) < ρ l := by simpa only [mem_ball, dist_comm] using hj
    obtain ⟨N, hN⟩ := exists_nat_ge ‖a‖
    apply ha l k j N
    refine ⟨hN, ν, y, η, hν, hy, rfl, hηq, ?_⟩
    intro t ht htk
    have htk' : t < δ := htk.trans hk
    have hsmall : 4 * ρ l ≤ ε := by dsimp [ρ]; linarith
    exact hsmall.trans (hsep t ht htk')
  simpa only [dimensionalBlowup_comp _ _ _ _ _ zero_lt_one hs, smul_zero,
    add_zero, one_mul] using hbase.dilate hs
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_dimensional_tangent_subseq_of_ball_bounds
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    {p q R₀ : ℝ} (hp : 0 < p) (hq : 0 < q) (hR₀ : 0 < R₀)
    (hup : ∀ t, 0 < t → t < R₀ → μ (closedBall x t) ≤ ENNReal.ofReal (q * t ^ m))
    (hlo : ∀ t, 0 < t → t < R₀ → ENNReal.ofReal (p * t ^ m) ≤ μ (closedBall x t))
    (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Euclidean n)), StrictMono φ ∧ ν.Regular ∧ ν ≠ 0 ∧
      Measure.WeaklyConverges (fun i => dimensionalBlowup m μ x (r (φ i))) ν ∧
      IsTangentMeasure μ ν x := by
  classical
  let τ (i : ℕ) := dimensionalBlowup m μ x (r i)
  have hreg (i : ℕ) : (τ i).Regular := regular_dimensionalBlowup μ inferInstance x (hr i)
  have hball (i : ℕ) (R : ℝ) : τ i (closedBall 0 R) =
      (ENNReal.ofReal ((r i) ^ m))⁻¹ * μ (closedBall x (r i * R)) := by
    change ((ENNReal.ofReal ((r i) ^ m))⁻¹ • μ.map (blowUpMap x (r i))) _ = _
    rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ x (hr i)]
  have hcancel (i : ℕ) (R b : ℝ) :
      (ENNReal.ofReal ((r i) ^ m))⁻¹ * ENNReal.ofReal (b * (r i * R) ^ m) =
        ENNReal.ofReal (b * R ^ m) := by
    rw [show b * (r i * R) ^ m = (r i) ^ m * (b * R ^ m) by rw [mul_pow]; ring,
      ENNReal.ofReal_mul (pow_nonneg (hr i).le m), ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos (hr i) m)).ne'
        ENNReal.ofReal_ne_top, one_mul]
  have hevent (R : ℝ) (hR : 0 < R) :
      ∀ᶠ i in atTop, τ i (closedBall 0 R) ≤ ENNReal.ofReal (q * R ^ m) := by
    have hsmall : ∀ᶠ i in atTop, r i * R < R₀ :=
      (by simpa using hr0.mul_const R : Tendsto (fun i => r i * R) atTop (𝓝 0)).eventually_lt_const hR₀
    filter_upwards [hsmall] with i hi
    rw [hball, ← hcancel i R q]
    gcongr
    exact hup _ (mul_pos (hr i) hR) hi
  have hbound : ∀ K : Set (Euclidean n), IsCompact K →
      ∃ C : ℝ≥0, ∀ i, τ i K ≤ C := by
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Euclidean n)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hevent R hR)
    have hfin (i : ℕ) : τ i K ≠ ∞ := by
      haveI := hreg i
      exact hK.measure_lt_top.ne
    let B : ℝ≥0 := (Finset.range N).sup (fun i => (τ i K).toNNReal)
    refine ⟨max B (q * R ^ m).toNNReal, fun i => ?_⟩
    by_cases hi : i < N
    · have hb : (τ i K).toNNReal ≤ B :=
        Finset.le_sup (f := fun i => (τ i K).toNNReal) (Finset.mem_range.mpr hi)
      calc τ i K = ((τ i K).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (hfin i)).symm
        _ ≤ (B : ℝ≥0∞) := by exact_mod_cast hb
        _ ≤ ((max B (q * R ^ m).toNNReal : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast le_max_left B (q * R ^ m).toNNReal
    · exact (measure_mono hKR).trans ((hN i (le_of_not_gt hi)).trans (by
        change ((q * R ^ m).toNNReal : ℝ≥0∞) ≤ _
        exact_mod_cast le_max_right B (q * R ^ m).toNNReal))
  obtain ⟨φ, ν, hφ, hν, hlim⟩ := exists_vaguelyConvergent_subseq_of_compact_bounded τ hbound
  have hνne : ν ≠ 0 := by
    have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν
      (fun i => hreg (φ i)) hν).mp hlim
    have hloev : ∀ᶠ i in atTop, ENNReal.ofReal p ≤ τ (φ i) (closedBall 0 1) := by
      filter_upwards [(hr0.comp hφ.tendsto_atTop).eventually_lt_const hR₀] with i hi
      rw [hball, mul_one]
      calc ENNReal.ofReal p = (ENNReal.ofReal ((r (φ i)) ^ m))⁻¹ *
          ENNReal.ofReal (p * (r (φ i)) ^ m) := by simpa using (hcancel (φ i) 1 p).symm
        _ ≤ _ := by gcongr; exact hlo _ (hr (φ i)) hi
    have hmass : ENNReal.ofReal p ≤ ν (closedBall 0 1) :=
      (le_limsup_of_frequently_le hloev.frequently).trans (hb.1 _ (isCompact_closedBall 0 1))
    intro hzero
    exact (ENNReal.ofReal_pos.mpr hp).not_ge (by simpa [hzero] using hmass)
  have hdim : IsDimensionalTangent m μ ν x :=
    ⟨hν, hνne, r ∘ φ, fun i => hr (φ i), hr0.comp hφ.tendsto_atTop, hlim⟩
  exact ⟨φ, ν, hφ, hν, hνne, hlim, hdim.isTangentMeasure⟩
theorem exists_dimensional_tangent_subseq_of_density_bounds
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (h : HasPositiveFiniteDensitiesAt m μ x) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (ν : Measure (Euclidean n)), StrictMono φ ∧ ν.Regular ∧ ν ≠ 0 ∧
      Measure.WeaklyConverges (fun i => dimensionalBlowup m μ x (r (φ i))) ν ∧
      IsTangentMeasure μ ν x := by
  obtain ⟨p, q, R, hp, hq, hR, hup, hlo⟩ := SUniformAux.ball_bounds_of_mem
    (show x ∈ positiveFiniteDensitySet (m : ℝ) μ from
      ⟨h.1, lower_le_upper_density (m : ℝ) x, h.2⟩)
  apply exists_dimensional_tangent_subseq_of_ball_bounds μ x hp hq hR
    (by simpa only [Real.rpow_natCast] using hup)
    (by simpa only [Real.rpow_natCast] using hlo) r hr hr0
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem dimensionalTangent_closed
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (ν : ℕ → Measure (Euclidean n)) (ξ : Measure (Euclidean n))
    (hν : ∀ i, IsDimensionalTangent m μ (ν i) x)
    (hlim : Measure.WeaklyConverges ν ξ) (hξ : ξ.Regular) (hξ0 : ξ ≠ 0) :
    IsDimensionalTangent m μ ξ x := by
  classical
  choose r hr hr0 hrow using fun i => (hν i).2.2
  let P (i j : ℕ) := r i j < 1 / ((i : ℝ) + 1)
  have hP (i : ℕ) : ∀ᶠ j in atTop, P i j :=
    (hr0 i).eventually_lt_const (by positivity)
  obtain ⟨j, hj, hdiag⟩ := vague_diagonal_selection
    (fun i j => dimensionalBlowup m μ x (r i j)) ν ξ
    (fun i j => regular_dimensionalBlowup μ inferInstance x (hr i j))
    (fun i => (hν i).1) hξ hrow hlim P hP
  refine ⟨hξ, hξ0, fun i => r i (j i), fun i => hr i (j i), ?_, hdiag⟩
  exact squeeze_zero (fun i => (hr i (j i)).le) (fun i => (hj i).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat
theorem dimensionalTangent_nonempty_compact_of_ball_bounds
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    {p q R : ℝ} (hp : 0 < p) (hq : 0 < q) (hR : 0 < R)
    (hup : ∀ t, 0 < t → t < R → μ (closedBall x t) ≤ ENNReal.ofReal (q * t ^ m))
    (hlo : ∀ t, 0 < t → t < R → ENNReal.ofReal (p * t ^ m) ≤ μ (closedBall x t)) :
    (∃ ν, IsDimensionalTangent m μ ν x) ∧
    ∀ ν : ℕ → Measure (Euclidean n),
      (∀ i, IsDimensionalTangent m μ (ν i) x) →
      ∃ (φ : ℕ → ℕ) (ξ : Measure (Euclidean n)), StrictMono φ ∧
        IsDimensionalTangent m μ ξ x ∧ Measure.WeaklyConverges (ν ∘ φ) ξ := by
  classical
  constructor
  · obtain ⟨φ, ν, hφ, hν, hν0, hlim, _⟩ :=
      exists_dimensional_tangent_subseq_of_ball_bounds μ x hp hq hR hup hlo
        (fun i => 1 / ((i : ℝ) + 1)) (fun i => by positivity)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨ν, hν, hν0, (fun i => 1 / ((φ i : ℝ) + 1)),
      fun i => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop, hlim⟩
  · intro ν hν
    obtain ⟨M⟩ := exists_vagueMetrization n
    letI := M.metric
    choose r hr hr0 hrow using fun i => (hν i).2.2
    let τ (i j : ℕ) : RegularEuclideanMeasure n :=
      ⟨dimensionalBlowup m μ x (r i j), regular_dimensionalBlowup μ inferInstance x (hr i j)⟩
    let ν' (i : ℕ) : RegularEuclideanMeasure n := ⟨ν i, (hν i).1⟩
    have hrow' (i : ℕ) : Tendsto (τ i) atTop (𝓝 (ν' i)) :=
      (M.tendsto_iff (τ i) (ν' i)).mpr (hrow i)
    have hchoose (i : ℕ) : ∃ j, r i j < 1 / ((i : ℝ) + 1) ∧
        dist (τ i j) (ν' i) < 1 / ((i : ℝ) + 1) := by
      have hrad := (hr0 i).eventually_lt_const (show 0 < 1 / ((i : ℝ) + 1) by positivity)
      have hdist := Metric.tendsto_nhds.mp (hrow' i) (1 / ((i : ℝ) + 1)) (by positivity)
      exact (hrad.and hdist).exists
    choose j hjrad hjdist using hchoose
    have hrad : Tendsto (fun i => r i (j i)) atTop (𝓝 0) :=
      squeeze_zero (fun i => (hr i (j i)).le) (fun i => (hjrad i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hdist : Tendsto (fun i => dist (τ i (j i)) (ν' i)) atTop (𝓝 0) :=
      squeeze_zero (fun i => dist_nonneg) (fun i => (hjdist i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨φ, ξ, hφ, hξ, hξ0, hlim, _⟩ :=
      exists_dimensional_tangent_subseq_of_ball_bounds μ x hp hq hR hup hlo
        (fun i => r i (j i)) (fun i => hr i (j i)) hrad
    let ξ' : RegularEuclideanMeasure n := ⟨ξ, hξ⟩
    have hlim' : Tendsto (fun i => τ (φ i) (j (φ i))) atTop (𝓝 ξ') :=
      (M.tendsto_iff _ ξ').mpr hlim
    have hνlim := hlim'.congr_dist (hdist.comp hφ.tendsto_atTop)
    exact ⟨φ, ξ, hφ, ⟨hξ, hξ0, fun i => r (φ i) (j (φ i)),
      fun i => hr (φ i) (j (φ i)), hrad.comp hφ.tendsto_atTop, hlim⟩,
      (M.tendsto_iff (ν' ∘ φ) ξ').mp hνlim⟩
theorem dimensionalTangent_nonempty_compact
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensityAt m μ x) :
    (∃ ν, IsDimensionalTangent m μ ν x) ∧
    ∀ ν : ℕ → Measure (Euclidean n),
      (∀ i, IsDimensionalTangent m μ (ν i) x) →
      ∃ (φ : ℕ → ℕ) (ξ : Measure (Euclidean n)), StrictMono φ ∧
        IsDimensionalTangent m μ ξ x ∧ Measure.WeaklyConverges (ν ∘ φ) ξ := by
  obtain ⟨p, q, R, hp, hq, hR, hup, hlo⟩ := SUniformAux.ball_bounds_of_mem
    (show x ∈ positiveFiniteDensitySet (m : ℝ) μ from
      ⟨hd.1, lower_le_upper_density (m : ℝ) x, hd.2.2⟩)
  exact dimensionalTangent_nonempty_compact_of_ball_bounds μ x hp hq hR
    (by simpa only [Real.rpow_natCast] using hup)
    (by simpa only [Real.rpow_natCast] using hlo)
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
theorem exists_vague_subsequence_unitUniform (ν : ℕ → Measure (Euclidean n))
    (hν : ∀ i, IsUnitUniform m (ν i)) :
    ∃ (φ : ℕ → ℕ) (ξ : Measure (Euclidean n)), StrictMono φ ∧ IsUnitUniform m ξ ∧
      Measure.WeaklyConverges (fun i ↦ ν (φ i)) ξ := by
  have hbound : ∀ K : Set (Euclidean n), IsCompact K →
      ∃ C : ℝ≥0, ∀ i, ν i K ≤ C := by
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : Euclidean n)
    refine ⟨(R ^ m).toNNReal, fun i => ?_⟩
    calc ν i K ≤ ν i (closedBall 0 R) := measure_mono hKR
      _ = ENNReal.ofReal (R ^ m) := (hν i).2.2 0 (hν i).2.1 R hR
      _ = ((R ^ m).toNNReal : ℝ≥0∞) := rfl
  obtain ⟨φ, ξ, hφ, hξ, hlim⟩ :=
    exists_vaguelyConvergent_subseq_of_compact_bounded ν hbound
  exact ⟨φ, ξ, hφ, isUnitUniform_of_vague _ (fun i => hν (φ i)) ξ hξ hlim, hlim⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_unitUniform_dimensionalTangent (ν : Measure (Euclidean n))
    (hν : IsUnitUniform m ν) (y : Euclidean n) (hy : y ∈ ν.support) :
    ∃ ξ : Measure (Euclidean n), IsDimensionalTangent m ν ξ y ∧ IsUnitUniform m ξ := by
  let r (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, ξ, hφ, hξ, hlim⟩ := exists_vague_subsequence_unitUniform
    (fun i => dimensionalBlowup m ν y (r i))
    (fun i => isUnitUniform_dimensionalBlowup ν hν y hy (hr i))
  have hξ0 : ξ ≠ 0 := by
    intro hz
    simpa [hz] using hξ.2.1
  exact ⟨ξ, ⟨hξ.1, hξ0, r ∘ φ, fun i => hr (φ i), hr0.comp hφ.tendsto_atTop, hlim⟩, hξ⟩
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
theorem outerRegular_map_of_continuous_of_isClosedMap
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f)
    (μ : Measure X) (hμ : μ.OuterRegular) : (μ.map f).OuterRegular := by
  classical
  letI : μ.OuterRegular := hμ
  refine ⟨fun A hA r hr => ?_⟩
  rw [Measure.map_apply hf.measurable hA] at hr
  obtain ⟨U, hAU, hU, hmass⟩ := Set.exists_isOpen_lt_of_lt (f ⁻¹' A) r hr
  have hopen : IsOpen (f '' Uᶜ)ᶜ := (hclosed _ hU.isClosed_compl).isOpen_compl
  have hAV : A ⊆ (f '' Uᶜ)ᶜ := by
    intro y hy
    rintro ⟨x, hx, hxy⟩
    apply hx
    apply hAU
    change f x ∈ A
    simpa only [hxy] using hy
  have hpre : f ⁻¹' (f '' Uᶜ)ᶜ ⊆ U := by
    intro x hx
    by_contra hxU
    exact hx ⟨x, hxU, rfl⟩
  refine ⟨(f '' Uᶜ)ᶜ, hAV, hopen, ?_⟩
  rw [Measure.map_apply hf.measurable hopen.measurableSet]
  exact (measure_mono hpre).trans_lt hmass
theorem regular_map_of_isProperMap [T2Space Y]
    (f : X → Y) (hf : IsProperMap f) (μ : Measure X) (hμ : μ.Regular) :
    (μ.map f).Regular := by
  letI : μ.Regular := hμ
  letI : (μ.map f).OuterRegular :=
    outerRegular_map_of_continuous_of_isClosedMap f hf.continuous hf.isClosedMap μ inferInstance
  letI : IsFiniteMeasureOnCompacts (μ.map f) := by
    constructor
    intro K hK
    rw [Measure.map_apply hf.continuous.measurable hK.measurableSet]
    exact (hf.isCompact_preimage hK).measure_lt_top
  exact ⟨(Measure.Regular.innerRegular (μ := μ)).map hf.continuous.measurable.aemeasurable
    (fun U hU => hU.preimage hf.continuous) (fun K hK => hK.image hf.continuous)
    (fun U hU => hU.measurableSet)⟩
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n k : ℕ}
theorem uniformWithConstant_map_linearIsometry (L : Euclidean k →ₗᵢ[ℝ] Euclidean n)
    (ν : Measure (Euclidean k)) {q : ℝ} (hν : IsUniformWithConstant m q ν) :
    IsUniformWithConstant m q (ν.map L) := by
  have hL := L.isometry.isClosedEmbedding
  have hs := measure_support_map_of_continuous_of_isClosedMap L L.continuous hL.isClosedMap ν hν.1
  refine ⟨regular_map_of_isProperMap L hL.isProperMap ν hν.1, ?_, hν.2.2.1, ?_⟩
  · rw [hs]
    exact hν.2.1.image L
  · intro y hy r hr
    rw [hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Measure.map_apply L.continuous.measurable measurableSet_closedBall,
      L.isometry.preimage_closedBall]
    exact hν.2.2.2 x hx r hr
theorem isUnitUniform_map_linearIsometry (L : Euclidean k →ₗᵢ[ℝ] Euclidean n)
    (ν : Measure (Euclidean k)) (hν : IsUnitUniform m ν) :
    IsUnitUniform m (ν.map L) := by
  apply (isUnitUniform_iff_constant_one _).mpr
  refine ⟨uniformWithConstant_map_linearIsometry L ν
    ((isUnitUniform_iff_constant_one ν).mp hν).1, ?_⟩
  rw [measure_support_map_of_continuous_of_isClosedMap L L.continuous
    L.isometry.isClosedEmbedding.isClosedMap ν hν.1]
  exact ⟨0, hν.2.1, L.map_zero⟩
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
theorem uniform_hyperplane_transport (L : Euclidean k →ₗᵢ[ℝ] Euclidean n)
    (μ : Measure (Euclidean n)) (hμ : IsUnitUniform m μ)
    (hsupp : μ.support ⊆ Set.range L) :
    ∃ ν : Measure (Euclidean k), IsUnitUniform m ν ∧ ν.map L = μ ∧
      L '' ν.support = μ.support ∧
      ∀ (x : Euclidean k) (r : ℝ), 0 < r →
        (dimensionalBlowup m ν x r).map L = dimensionalBlowup m μ (L x) r := by
  obtain ⟨ν, hν, hmap, hs, hblow⟩ := uniformWithConstant_transport L μ
    ((isUnitUniform_iff_constant_one μ).mp hμ).1 hsupp
  refine ⟨ν, (isUnitUniform_iff_constant_one ν).mpr ⟨hν, ?_⟩, hmap, hs, hblow⟩
  have h0 : (0 : Euclidean n) ∈ L '' ν.support := by
    rw [hs]
    exact hμ.2.1
  obtain ⟨x, hx, hx0⟩ := h0
  have hx0' : x = 0 := L.injective (by simpa only [map_zero] using hx0)
  simpa only [hx0'] using hx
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
theorem weaklyConverges_map_cocompact (f : CocompactMap X Y)
    (μ : ℕ → Measure X) (ν : Measure X) (h : Measure.WeaklyConverges μ ν) :
    Measure.WeaklyConverges (fun i => (μ i).map f) (ν.map f) := by
  intro g
  have hmap (ρ : Measure X) : (∫ y, g y ∂ρ.map f) = ∫ x, (g.comp f) x ∂ρ :=
    integral_map f.continuous.measurable.aemeasurable g.continuous.aestronglyMeasurable
  simpa only [hmap] using h (g.comp f)
theorem weaklyConverges_map_of_isProperMap (f : X → Y) (hf : IsProperMap f)
    (μ : ℕ → Measure X) (ν : Measure X) (h : Measure.WeaklyConverges μ ν) :
    Measure.WeaklyConverges (fun i => (μ i).map f) (ν.map f) := by
  let f' : CocompactMap X Y := ⟨⟨f, hf.continuous⟩,
    CocompactMap.tendsto_of_forall_preimage (fun K hK => hf.isCompact_preimage hK)⟩
  exact weaklyConverges_map_cocompact f' μ ν h
end Preiss
end
section
open MeasureTheory Filter Set Topology
namespace Preiss
variable {n m : ℕ}
def IsUniformPseudotangent (m : ℕ) (ν ξ : Measure (Euclidean n)) : Prop :=
  ξ.Regular ∧ ∃ (a : ℕ → Euclidean n) (r : ℕ → ℝ),
    (∀ i, a i ∈ ν.support) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      Measure.WeaklyConverges (fun i => dimensionalBlowup m ν (a i) (r i)) ξ
theorem IsDimensionalTangent.isUniformPseudotangent
    {ν ξ : Measure (Euclidean n)} {y : Euclidean n}
    (h : IsDimensionalTangent m ν ξ y) (hy : y ∈ ν.support) :
    IsUniformPseudotangent m ν ξ := by
  obtain ⟨hreg, hne, r, hr, hr0, hlim⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr0.eventually (eventually_lt_nhds zero_lt_one))
  have hshift : Tendsto (fun i : ℕ => i + N) atTop atTop := tendsto_add_atTop_nat N
  refine ⟨hreg, fun _ => y, fun i => r (i + N), fun _ => hy,
    fun i => ⟨hr _, (hN _ (Nat.le_add_left N i)).le⟩, ?_⟩
  exact fun f => (hlim f).comp hshift
theorem uniformPseudotangent_trans_of_regular (ν ξ ζ : Measure (Euclidean n))
    (hν : ν.Regular) (hξ : IsUniformPseudotangent m ν ξ)
    (hζ : IsUniformPseudotangent m ξ ζ) : IsUniformPseudotangent m ν ζ := by
  classical
  obtain ⟨hξreg, a, r, ha, hr, hfirst⟩ := hξ
  obtain ⟨hζreg, b, s, hb, hs, hsecond⟩ := hζ
  let ν' (j : ℕ) := dimensionalBlowup m ν (a j) (r j)
  have hν'reg (j : ℕ) : (ν' j).Regular := regular_dimensionalBlowup ν hν (a j) (hr j).1
  have hcenters (i : ℕ) : ∃ c : ℕ → Euclidean n,
      (∀ᶠ j in atTop, c j ∈ (ν' j).support) ∧ Tendsto c atTop (𝓝 (b i)) :=
    exists_support_sequence_of_vague ν' ξ hν'reg hξreg hfirst (b i) (hb i)
  choose c hcSupport hcConv using hcenters
  let rows (i j : ℕ) := dimensionalBlowup m ν (a j + r j • c i j) (r j * s i)
  let limits (i : ℕ) := dimensionalBlowup m ξ (b i) (s i)
  have hcomp (i j : ℕ) : dimensionalBlowup m (ν' j) (c i j) (s i) = rows i j :=
    dimensionalBlowup_comp ν (a j) (c i j) (r j) (s i) (hr j).1 (hs i).1
  have hrows (i : ℕ) : Measure.WeaklyConverges (rows i) (limits i) := by
    have h := vague_dimensionalBlowup_moving (m := m) ν' ξ hν'reg hξreg hfirst
      (c i) (b i) (hcConv i) (fun _ => s i) (s i) (fun _ => (hs i).1)
      (hs i).1 tendsto_const_nhds
    simpa only [hcomp] using h
  have hrowsreg (i j : ℕ) : (rows i j).Regular :=
    regular_dimensionalBlowup ν hν _ (mul_pos (hr j).1 (hs i).1)
  have hlimitsreg (i : ℕ) : (limits i).Regular :=
    regular_dimensionalBlowup ξ hξreg (b i) (hs i).1
  obtain ⟨j, hj, hdiag⟩ := vague_diagonal_selection rows limits ζ hrowsreg hlimitsreg
    hζreg hrows hsecond (fun i j => c i j ∈ (ν' j).support) hcSupport
  refine ⟨hζreg, (fun i => a (j i) + r (j i) • c i (j i)),
    (fun i => r (j i) * s i), ?_, ?_, hdiag⟩
  · intro i
    have hi := (hj i).2
    change c i (j i) ∈ (dimensionalBlowup m ν (a (j i)) (r (j i))).support at hi
    rw [dimensionalBlowup_support ν (a (j i)) (hr (j i)).1] at hi
    obtain ⟨y, hy, heq⟩ := hi
    have hcenter : a (j i) + r (j i) • c i (j i) = y := by
      rw [← heq, smul_smul, mul_inv_cancel₀ (hr (j i)).1.ne', one_smul]
      abel
    change a (j i) + r (j i) • c i (j i) ∈ ν.support
    rw [hcenter]
    exact hy
  · intro i
    refine ⟨mul_pos (hr (j i)).1 (hs i).1, ?_⟩
    calc r (j i) * s i ≤ 1 * s i :=
        mul_le_mul_of_nonneg_right (hr (j i)).2 (hs i).1.le
      _ ≤ 1 := by simpa only [one_mul] using (hs i).2
theorem uniformPseudotangent_trans (ν ξ ζ : Measure (Euclidean n))
    (hν : IsUnitUniform m ν) (hξ : IsUniformPseudotangent m ν ξ)
    (hζ : IsUniformPseudotangent m ξ ζ) : IsUniformPseudotangent m ν ζ :=
  uniformPseudotangent_trans_of_regular ν ξ ζ hν.1 hξ hζ
theorem uniformPseudotangent_map_linearIsometry {k : ℕ}
    (L : Euclidean n →ₗᵢ[ℝ] Euclidean k) (ν ξ : Measure (Euclidean n))
    (hν : IsUnitUniform m ν) (hξ : IsUniformPseudotangent m ν ξ) :
    IsUniformPseudotangent m (ν.map L) (ξ.map L) := by
  obtain ⟨hξreg, a, r, ha, hr, hlim⟩ := hξ
  have hL := L.isometry.isClosedEmbedding
  refine ⟨regular_map_of_isProperMap L hL.isProperMap ξ hξreg,
    fun i => L (a i), r, ?_, hr, ?_⟩
  · intro i
    rw [measure_support_map_of_continuous_of_isClosedMap L L.continuous
      hL.isClosedMap ν hν.1]
    exact Set.mem_image_of_mem L (ha i)
  · have hmap := weaklyConverges_map_of_isProperMap L hL.isProperMap _ _ hlim
    have heq (i : ℕ) : dimensionalBlowup m (ν.map L) (L (a i)) (r i) =
        (dimensionalBlowup m ν (a i) (r i)).map L :=
      dimensionalBlowup_map_linearIsometry L ν (a i) (r i) (hr i).1
    simpa only [heq] using hmap
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
theorem isUnitUniform_iff (hm : 0 < m) (ν : Measure (Euclidean n)) :
    IsUnitUniform m ν ↔ IsSUniform (m : ℝ) ν ∧
      (0 : Euclidean n) ∈ ν.support ∧ ν (closedBall 0 1) = 1 := by
  constructor
  · intro hν
    have hne : ν ≠ 0 := by
      intro hz
      have h0 := hν.2.1
      simpa [hz] using h0
    refine ⟨⟨by exact_mod_cast hm, hν.1, hne, 1, zero_lt_one, ?_⟩, hν.2.1, ?_⟩
    · intro x hx r hr
      simpa [Real.rpow_natCast] using hν.2.2 x hx r hr
    · simpa using hν.2.2 0 hν.2.1 1 zero_lt_one
  · rintro ⟨hν, h0, hunit⟩
    obtain ⟨_, hreg, _, q, hq, hball⟩ := hν
    have hq1 : ENNReal.ofReal q = 1 := by
      simpa only [Real.one_rpow, mul_one] using
        (hball 0 h0 1 zero_lt_one).symm.trans hunit
    refine ⟨hreg, h0, ?_⟩
    intro x hx r hr
    rw [hball x hx r hr, ENNReal.ofReal_mul hq.le, hq1, one_mul,
      Real.rpow_natCast]
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_halfSpace_dimensionalTangent (hm : 0 < m)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν)
    (hproper : ν.support ≠ Set.univ) :
    ∃ (y e : Euclidean n) (ξ : Measure (Euclidean n)), y ∈ ν.support ∧ e ≠ 0 ∧
      IsDimensionalTangent m ν ξ y ∧ IsUnitUniform m ξ ∧
      ξ.support ⊆ {z | 0 ≤ inner ℝ z e} := by
  have hreg := hν.1
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 hproper
  have hsptne : ν.support.Nonempty := ⟨0, hν.2.1⟩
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
  obtain ⟨lam, htan, hlam⟩ := exists_unitUniform_dimensionalTangent ν hν y hy
  refine ⟨y, e, lam, hy, he, htan, hlam, ?_⟩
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
    refine SUniformAux.measure_open_eq_zero_of_isTangentMeasure hreg htan.isTangentMeasure isOpen_ball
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
theorem exists_hyperplane_eq_or_dimensionalTangent (hm : 0 < m)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν)
    (e : Euclidean n) (he : e ≠ 0)
    (hhalf : ν.support ⊆ {z | 0 ≤ inner ℝ z e}) :
    ∃ (w : Euclidean n) (ξ : Measure (Euclidean n)), w ≠ 0 ∧
      IsUnitUniform m ξ ∧ ξ.support ⊆ {z | inner ℝ z w = 0} ∧
      (ξ = ν ∨ IsDimensionalTangent m ν ξ 0) := by
  have hu := ((isUnitUniform_iff hm ν).mp hν).1
  letI : ν.Regular := hν.1
  by_cases hA : ∀ r : ℝ, 0 < r → ∫ z in closedBall (0 : Euclidean n) r, z ∂ν = 0
  · refine ⟨e, ν, he, hν, ?_, Or.inl rfl⟩
    apply SUniformAux.support_subset_of_integral_inner_eq_zero hu hhalf
    intro r hr
    have hi : Integrable (fun z ↦ z) (ν.restrict (closedBall 0 r)) :=
      continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have := integral_inner (𝕜 := ℝ) hi e
    simp_rw [real_inner_comm e]
    rw [this, hA r hr, inner_zero_right]
  · push Not at hA
    obtain ⟨r, hr, hw⟩ := hA
    obtain ⟨C, hC, hest⟩ := SUniformAux.abs_inner_integral_le hu hν.2.1 hr
    obtain ⟨ξ, htan, hξ⟩ := exists_unitUniform_dimensionalTangent ν hν 0 hν.2.1
    exact ⟨_, ξ, hw, hξ,
      SUniformAux.support_tangent_subset_of_estimate hu hC hr hest htan.isTangentMeasure,
      Or.inr htan⟩
theorem uniform_dimension_reduction (hm : 0 < m) (hmn : m < n)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν) :
    ∃ (L : Euclidean (n - 1) →ₗᵢ[ℝ] Euclidean n)
      (ξ : Measure (Euclidean (n - 1))), IsUnitUniform m ξ ∧
      IsUniformPseudotangent m ν (ξ.map L) := by
  have hproper : ν.support ≠ Set.univ := by
    apply support_ne_univ_of_lower_growth (s := (m : ℝ)) (by exact_mod_cast hmn)
      ν hν.1 (c := 1) zero_lt_one
    intro x hx r hr
    rw [hν.2.2 x hx r hr, one_mul, Real.rpow_natCast]
  obtain ⟨y, e, κ, hy, he, hκtan, hκ, hhalf⟩ :=
    exists_halfSpace_dimensionalTangent hm ν hν hproper
  obtain ⟨w, ζ, hw, hζ, hhyper, halt⟩ :=
    exists_hyperplane_eq_or_dimensionalTangent hm κ hκ e he hhalf
  have horbit : IsUniformPseudotangent m ν ζ := by
    rcases halt with rfl | htan
    · exact hκtan.isUniformPseudotangent hy
    · exact uniformPseudotangent_trans ν κ ζ hν (hκtan.isUniformPseudotangent hy)
        (htan.isUniformPseudotangent hκ.2.1)
  have hn : 1 ≤ n := by omega
  letI : Fact (Module.finrank ℝ (Euclidean n) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let V : Plane (n - 1) n := ⟨(ℝ ∙ w)ᗮ, Submodule.finrank_orthogonal_span_singleton hw⟩
  obtain ⟨L, hLV⟩ := exists_linearIsometry_range_plane V
  have hsupp : ζ.support ⊆ Set.range L := by
    rw [hLV]
    intro z hz
    change z ∈ (ℝ ∙ w)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hhyper hz
  obtain ⟨ξ, hξ, hmap, _, _⟩ := uniform_hyperplane_transport L ζ hζ hsupp
  exact ⟨L, ξ, hξ, by rwa [hmap]⟩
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
theorem unitUniform_exists_flat_uniformPseudotangent (hm : 0 < m) (hmn : m ≤ n)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν) :
    ∃ V : Plane m n, IsUniformPseudotangent m ν (unitFlat V) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases heq : m = n
    · subst n
      let V : Plane m m := ⟨⊤, by simp [finrank_euclideanSpace_fin]⟩
      have hflat : ν = unitFlat V :=
        unitUniform_eq_flat_of_support_subset_plane hm ν hν V (fun _ _ => trivial)
      refine ⟨V, regular_unitFlat V, fun _ => 0, fun _ => 1,
        fun _ => hν.2.1, fun _ => ⟨zero_lt_one, le_rfl⟩, ?_⟩
      simpa only [dimensionalBlowup, one_pow, ENNReal.ofReal_one, inv_one, smul_zero,
        sub_zero, one_smul, Measure.map_id'] using
        (show Measure.WeaklyConverges (fun _ : ℕ => ν) (unitFlat V) from
          fun f => hflat ▸ tendsto_const_nhds)
    · have hlt : m < n := lt_of_le_of_ne hmn heq
      obtain ⟨L, ξ, hξ, horbit⟩ := uniform_dimension_reduction hm hlt ν hν
      obtain ⟨V, hV⟩ := ih (n - 1) (by omega) (by omega) ξ hξ
      let f : V.1 →ₗ[ℝ] Euclidean n := L.toLinearMap.comp V.1.subtype
      have hf : Function.Injective f := L.injective.comp Subtype.val_injective
      let W : Plane m n := ⟨f.range, by rw [LinearMap.finrank_range_of_inj hf, V.property]⟩
      have hmapunit : IsUnitUniform m ((unitFlat V).map L) :=
        isUnitUniform_map_linearIsometry L (unitFlat V) (isUnitUniform_unitFlat V)
      have hsupp : ((unitFlat V).map L).support ⊆ (W.1 : Set (Euclidean n)) := by
        rw [measure_support_map_of_continuous_of_isClosedMap L L.continuous
          L.isometry.isClosedEmbedding.isClosedMap (unitFlat V) (regular_unitFlat V),
          unitFlat_support]
        rintro z ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
      have hflat := unitUniform_eq_flat_of_support_subset_plane hm _ hmapunit W hsupp
      refine ⟨W, ?_⟩
      rw [← hflat]
      exact uniformPseudotangent_trans ν (ξ.map L) ((unitFlat V).map L) hν horbit
        (uniformPseudotangent_map_linearIsometry L ξ (unitFlat V) hξ hV)
theorem uniform_has_flat_pseudotangent (hm : 0 < m) (hmn : m ≤ n)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν) :
    ∃ (V : Plane m n) (a : ℕ → Euclidean n) (r : ℕ → ℝ),
      (∀ i, a i ∈ ν.support) ∧ (∀ i, 0 < r i ∧ r i ≤ 1) ∧
      Measure.WeaklyConverges (fun i ↦ dimensionalBlowup m ν (a i) (r i)) (unitFlat V) := by
  obtain ⟨V, _, a, r, ha, hr, hlim⟩ := unitUniform_exists_flat_uniformPseudotangent hm hmn ν hν
  exact ⟨V, a, r, ha, hr, hlim⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_flat_dimensionalTangent_of_uniform_recenter
    (hm : 0 < m) (hmn : m ≤ n) (μ : Measure (Euclidean n))
    [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (ν : Measure (Euclidean n)) {q : ℝ} (hν : IsUniformWithConstant m q ν)
    (h0 : (0 : Euclidean n) ∈ ν.support)
    (hrec : ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r →
      IsDimensionalTangent m μ (dimensionalBlowup m ν y r) x) :
    ∃ V : Plane m n, IsDimensionalTangent m μ (ENNReal.ofReal q • unitFlat V) x := by
  let C : ℝ≥0∞ := ENNReal.ofReal q
  have hq : 0 < q := hν.2.2.1
  have hC : 0 < C := ENNReal.ofReal_pos.mpr hq
  have hCfin : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hCinv : C⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hCfin
  let τ : Measure (Euclidean n) := C⁻¹ • ν
  have hτ : IsUnitUniform m τ := by
    apply (isUnitUniform_iff_constant_one τ).mpr
    constructor
    · have hu := uniformWithConstant_smul ν hν (inv_pos.mpr hq)
      simpa only [τ, C, ENNReal.ofReal_inv_of_pos hq, inv_mul_cancel₀ hq.ne'] using hu
    · change (0 : Euclidean n) ∈ (C⁻¹ • ν).support
      rw [measure_support_smul ν hCinv]
      exact h0
  have hback : C • τ = ν := by
    simp only [τ, smul_smul, ENNReal.mul_inv_cancel hC.ne' hCfin, one_smul]
  obtain ⟨V, a, r, ha, hr, hlim⟩ := uniform_has_flat_pseudotangent hm hmn τ hτ
  have haν (i : ℕ) : a i ∈ ν.support := by
    have hi := ha i
    change a i ∈ (C⁻¹ • ν).support at hi
    rwa [measure_support_smul ν hCinv] at hi
  have hseq (i : ℕ) : dimensionalBlowup m ν (a i) (r i) =
      C • dimensionalBlowup m τ (a i) (r i) := by
    rw [← dimensionalBlowup_smul τ (a i) (r i) (hr i).1 C, hback]
  have hscaled : Measure.WeaklyConverges
      (fun i => dimensionalBlowup m ν (a i) (r i)) (C • unitFlat V) := by
    intro f
    simp only [hseq, integral_smul_measure, smul_eq_mul]
    exact tendsto_const_nhds.mul (hlim f)
  letI : (unitFlat V).Regular := regular_unitFlat V
  have hreg : (C • unitFlat V).Regular := Measure.Regular.smul hCfin
  have hne : C • unitFlat V ≠ 0 := by
    intro hz
    have hcancel := congrArg (fun η : Measure (Euclidean n) => C⁻¹ • η) hz
    have hz' : unitFlat V = 0 := by
      simpa only [smul_smul, ENNReal.inv_mul_cancel hC.ne' hCfin, one_smul, smul_zero] using hcancel
    exact unitFlat_ne_zero V hz'
  exact ⟨V, dimensionalTangent_closed μ x _ _
    (fun i => hrec (a i) (haν i) (r i) (hr i).1) hscaled hreg hne⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def planeProjection (V : Plane m n) : Euclidean n →L[ℝ] Euclidean n :=
  V.1.starProjection
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem nonempty_plane_of_le (hmn : m ≤ n) : Nonempty (Plane m n) := by
  have hh : m ≤ Module.finrank ℝ (Euclidean n) := by simpa [Euclidean] using hmn
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hh
  exact ⟨⟨Submodule.span ℝ (Set.range f), by simpa using finrank_span_eq_card hf⟩⟩
def rankProjectionSet (m n : ℕ) : Set (Euclidean n →L[ℝ] Euclidean n) :=
  {P | P.adjoint = P ∧ P.comp P = P ∧ Module.finrank ℝ (LinearMap.range P.toLinearMap) = m}
theorem range_planeProjection :
    Set.range (planeProjection (m := m) (n := n)) = rankProjectionSet m n := by
  ext P
  constructor
  · rintro ⟨V, rfl⟩
    refine ⟨isSelfAdjoint_starProjection V.1, V.1.isIdempotentElem_starProjection, ?_⟩
    change Module.finrank ℝ V.1.starProjection.range = m
    rw [Submodule.range_starProjection]
    exact V.property
  · rintro ⟨hadj, hidem, hrank⟩
    have hp : IsStarProjection P := ⟨hidem, hadj⟩
    obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
    exact ⟨⟨P.range, hrank⟩, hP.symm⟩
theorem isCompact_rankProjectionSet (m n : ℕ) : IsCompact (rankProjectionSet m n) := by
  let tr : (Euclidean n →L[ℝ] Euclidean n) →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ LinearMap.trace ℝ (Euclidean n) P.toLinearMap
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have htrace (P : Euclidean n →L[ℝ] Euclidean n) (hp : IsIdempotentElem P) :
      tr P = (Module.finrank ℝ P.range : ℝ) :=
    (LinearMap.IsIdempotentElem.isProj_range P.toLinearMap
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.mpr hp)).trace
  have hchar : rankProjectionSet m n =
      {P : Euclidean n →L[ℝ] Euclidean n | P.adjoint = P ∧ P * P = P ∧ tr P = (m : ℝ)} := by
    ext P
    constructor
    · rintro ⟨ha, hi, hr⟩
      refine ⟨ha, hi, ?_⟩
      rw [htrace P hi, hr]
    · rintro ⟨ha, hi, ht⟩
      refine ⟨ha, hi, ?_⟩
      exact Nat.cast_injective ((htrace P hi).symm.trans ht)
  have hclosed : IsClosed (rankProjectionSet m n) := by
    rw [hchar]
    exact (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id).inter
      ((isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
        (isClosed_eq tr.continuous_of_finiteDimensional continuous_const))
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨hclosed, (isCompact_closedBall (0 : Euclidean n →L[ℝ] Euclidean n) 1).isBounded.subset ?_⟩
  intro P hP
  have hp : IsStarProjection P := ⟨hP.2.1, hP.1⟩
  obtain ⟨_, hEq⟩ := isStarProjection_iff_eq_starProjection_range.mp hp
  have hn : ‖P‖ ≤ 1 := calc
    ‖P‖ = ‖P.range.starProjection‖ := congrArg norm hEq
    _ ≤ 1 := P.range.starProjection_norm_le
  simpa only [mem_closedBall, dist_zero_right] using hn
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
theorem undo (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) (μ : Measure (Euclidean n)) : (μ.map A).map A.symm = μ := by
  rw [Measure.map_map A.symm.continuous.measurable A.continuous.measurable]
  simpa [Function.comp_def] using (Measure.map_id (μ := μ))
theorem blow_symmetry (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) (μ : Measure (Euclidean n)) (x : (Euclidean n)) (r : ℝ) (c : ℝ≥0∞) :
    (c • μ.map (blowUpMap x r)).map A = c • (μ.map A).map (blowUpMap (A x) r) := by
  rw [Measure.map_smul,
    Measure.map_map A.continuous.measurable (continuous_blowUpMap x r).measurable,
    Measure.map_map (continuous_blowUpMap (A x) r).measurable A.continuous.measurable]
  simp [Function.comp_def, blowUpMap]
theorem dim_symmetry (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) (μ : Measure (Euclidean n)) (x : (Euclidean n)) (r : ℝ) :
    (dimensionalBlowup m μ x r).map A = dimensionalBlowup m (μ.map A) (A x) r :=
  blow_symmetry A μ x r _
theorem tangent_linear (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) {μ ν : Measure (Euclidean n)} {x : (Euclidean n)}
    (h : IsTangentMeasure μ ν x) : IsTangentMeasure (μ.map A) (ν.map A) (A x) := by
  have hp : IsProperMap A := A.toHomeomorph.isProperMap
  obtain ⟨hr,hn,r,c,hrp,hc,hct,hlim,hw⟩ := h
  refine ⟨regular_map_of_isProperMap A hp ν hr, ?_,r,c,hrp,hc,hct,hlim,?_⟩
  · intro he
    exact hn (by rw [← undo A ν, he, Measure.map_zero])
  · simpa only [blow_symmetry] using weaklyConverges_map_of_isProperMap A hp _ ν hw
theorem dim_linear (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) {μ ν : Measure (Euclidean n)} {x : (Euclidean n)}
    (h : IsDimensionalTangent m μ ν x) :
    IsDimensionalTangent m (μ.map A) (ν.map A) (A x) := by
  have hp : IsProperMap A := A.toHomeomorph.isProperMap
  obtain ⟨hr,hn,r,hrp,hlim,hw⟩ := h
  refine ⟨regular_map_of_isProperMap A hp ν hr, ?_,r,hrp,hlim,?_⟩
  · intro he
    exact hn (by rw [← undo A ν, he, Measure.map_zero])
  · simpa only [dim_symmetry] using weaklyConverges_map_of_isProperMap A hp _ ν hw
theorem recenter_linear (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) {μ : Measure (Euclidean n)} {x : (Euclidean n)}
    (hr : ∀ ν, IsDimensionalTangent m μ ν x →
      ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → IsDimensionalTangent m μ (dimensionalBlowup m ν y r) x)
    (ν : Measure (Euclidean n)) (hν : IsDimensionalTangent m (μ.map A) ν (A x)) :
    ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r →
      IsDimensionalTangent m (μ.map A) (dimensionalBlowup m ν y r) (A x) := by
  intro y hy r hpos
  have hb := dim_linear A.symm hν
  rw [undo,A.symm_apply_apply] at hb
  have hs : A.symm y ∈ (ν.map A.symm).support := by
    rw [show (ν.map A.symm).support = A.symm '' ν.support from
      measure_support_map_homeomorph A.symm.toHomeomorph ν]
    exact mem_image_of_mem _ hy
  have ha := dim_linear A (hr _ hb _ hs r hpos)
  rw [dim_symmetry, A.apply_symm_apply, show (ν.map A.symm).map A = ν from undo A.symm ν] at ha
  exact ha
theorem flat_linear (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) {ν : Measure (Euclidean n)} (h : IsFlat m ν) : IsFlat m (ν.map A) := by
  obtain ⟨V,c,hc,hct,rfl⟩ := h
  let B := A.submoduleMap V.1
  let W : Plane m n := ⟨V.1.map (A : (Euclidean n) →ₗ[ℝ] (Euclidean n)), B.toLinearEquiv.finrank_eq.symm.trans V.2⟩
  let μV := (μH[(m : ℝ)] : Measure V.1)
  let μW := (μH[(m : ℝ)] : Measure W.1)
  have hH (P : Plane m n) : Measure.IsAddHaarMeasure (μH[(m : ℝ)] : Measure P.1) := by
    simpa only [P.property] using
      (inferInstance : Measure.IsAddHaarMeasure (μH[(Module.finrank ℝ P.1 : ℝ)] : Measure P.1))
  haveI : μV.IsAddHaarMeasure := hH V
  haveI : μW.IsAddHaarMeasure := hH W
  haveI : (μV.map B).IsAddHaarMeasure := by infer_instance
  let a := Measure.addHaarScalarFactor (μV.map B) μW
  have ha : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hB : μV.map B = (a : ℝ≥0∞) • μW := Measure.isAddLeftInvariant_eq_smul _ _
  rw [Measure.map_smul]
  apply IsFlat.smul _ hc hct
  refine ⟨W,a,ENNReal.coe_pos.mpr ha, ENNReal.coe_lt_top,?_⟩
  rw [← map_hausdorffMeasure_subtype_eq_restrict V, ← map_hausdorffMeasure_subtype_eq_restrict W,
    Measure.map_map A.continuous.measurable continuous_subtype_val.measurable,
    ← Measure.map_smul]
  change μV.map _ = ((a : ℝ≥0∞) • μW).map _
  rw [← hB, Measure.map_map continuous_subtype_val.measurable B.continuous.measurable]
  rfl
theorem first_flat (hm : 0 < m) (hmn : m ≤ n) {μ : Measure (Euclidean n)} [IsFiniteMeasure μ] {x : (Euclidean n)}
    (hr : ∀ ν, IsDimensionalTangent m μ ν x →
      ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → IsDimensionalTangent m μ (dimensionalBlowup m ν y r) x)
    (A : (Euclidean n) ≃L[ℝ] (Euclidean n)) (hd : HasPositiveFiniteDensityAt m (μ.map A) (A x))
    (hu : ∀ ν, IsTangentMeasure (μ.map A) ν (A x) → IsSUniform m ν) :
    ∃ ν, IsTangentMeasure (μ.map A) ν (A x) ∧ IsFlat m ν := by
  obtain ⟨q,hq,hlim⟩ := hd.exists_radiusPowerDensity
  obtain ⟨τ,hτ⟩ := (dimensionalTangent_nonempty_compact _ _ hd).1
  obtain ⟨hball,hzero⟩ := dimensionalTangent_ball_constant hm _ _ hq hlim hu τ hτ
  obtain ⟨V,hV⟩ := exists_flat_dimensionalTangent_of_uniform_recenter hm hmn _ _ τ hball hzero
    (recenter_linear A hr τ hτ)
  exact ⟨_,hV.isTangentMeasure,(isFlat_unitFlat V).smul (ENNReal.ofReal_pos.mpr hq)
    ENNReal.ofReal_lt_top⟩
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
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end Preiss
end
section
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Preiss
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
end Preiss
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology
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
open scoped BigOperators
namespace Preiss
section Symmetrization
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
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
noncomputable def momentKernel (k : ℕ) (z : Euclidean n) : MomentForm n k :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun _ => innerSL ℝ z)
noncomputable def gaussianMass (μ : Measure (Euclidean n)) (s : ℝ) : ℝ :=
  ∫ z, Real.exp (-s * ‖z‖ ^ 2) ∂μ
noncomputable def gaussianMomentForm (μ : Measure (Euclidean n)) (k : ℕ)
    (s : ℝ) : MomentForm n k :=
  ((2 * s) ^ k / (Nat.factorial k : ℝ) * (gaussianMass μ s)⁻¹) •
    ∫ z, Real.exp (-s * ‖z‖ ^ 2) • momentKernel k z ∂μ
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
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set
open scoped ENNReal BigOperators
namespace Preiss
end Preiss
end
section
open Filter Finset
open scoped BigOperators Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric
open scoped BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open Filter Set Asymptotics
open scoped Topology
namespace Preiss
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open Filter Set
open scoped Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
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
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
section Division
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {N : ℕ}
end Division
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}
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
end Approximation
end Preiss
end
section
open Filter Asymptotics
namespace Preiss
variable {α E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G]
end Preiss
end
section
open MeasureTheory
namespace Preiss
end Preiss
end
section
open MeasureTheory
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Preiss
variable {n m q : ℕ}
variable {N : ℕ}
end Preiss
end
section
open Filter Asymptotics
open scoped Topology
namespace Preiss
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set
open scoped BigOperators
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open Filter Set Asymptotics
open scoped Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open Filter Set
open scoped Topology BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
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
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported
namespace Preiss
end Preiss
end
section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set
open scoped BigOperators Topology
variable {n m : ℕ}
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
theorem isFlat_of_dimensionalBlowup_zero (μ : Measure (Euclidean n))
    (r : ℝ) (hr : 0 < r) (h : IsFlat m (dimensionalBlowup m μ 0 r)) :
    IsFlat m μ := by
  obtain ⟨V, c, hc, hctop, heq⟩ := h
  have hcomp : dimensionalBlowup m (dimensionalBlowup m μ 0 r) 0 r⁻¹ = μ := by
    rw [dimensionalBlowup_comp _ _ _ _ _ hr (inv_pos.mpr hr)]
    simp [dimensionalBlowup, hr.ne']
  rw [heq] at hcomp
  change dimensionalBlowup m (flatOn V c) 0 r⁻¹ = μ at hcomp
  rw [dimensionalBlowup_flatOn V c 0 V.1.zero_mem r⁻¹ (inv_pos.mpr hr)] at hcomp
  exact ⟨V, c, hc, hctop, hcomp.symm⟩
end Preiss
end
end
section
open MeasureTheory Metric Set
open scoped ENNReal BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set Asymptotics
open scoped BigOperators Topology
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set Asymptotics
open scoped Topology BigOperators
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
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open InnerProductSpace
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
end Preiss
end
section
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Preiss
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory ProbabilityTheory
namespace Preiss
end Preiss
end
section
open MeasureTheory ProbabilityTheory
namespace Preiss
end Preiss
end
section
open scoped BigOperators
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
end Preiss
end
section
open MeasureTheory
namespace Preiss
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {m n : ℕ}
end Preiss
end
section
open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators
namespace Preiss
variable {n : ℕ}
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators
variable {n m : ℕ}
end Preiss
end
section
namespace Preiss
open MeasureTheory
variable {n m : ℕ}
variable (μ : Measure (Euclidean n)) (hm : 0 < m) (hμ : IsUnitUniform m μ)
  (B : MomentCoefficientFamily n) (hB : IsMomentExpansion μ B)
  (V : Plane m n) (hV : IsTangentAtInfinity m μ (unitFlat V))
end Preiss
end
section
namespace Preiss
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open Filter
open scoped Topology
namespace Preiss
end Preiss
end
section
namespace Preiss
open MeasureTheory Filter Set
open scoped Topology
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory Filter Set
open scoped Topology
namespace Preiss
variable {n m : ℕ}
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
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace Preiss
end Preiss
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace Preiss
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
theorem exists_unitUniform_tangentAtInfinity
    (μ : Measure (Euclidean n)) (hμ : IsUnitUniform m μ) :
    ∃ ν, IsUnitUniform m ν ∧ IsTangentAtInfinity m μ ν := by
  let r : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have hrinf : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, ν, hφ, hν, hlim⟩ := exists_vague_subsequence_unitUniform
    (fun i => dimensionalBlowup m μ 0 (r i))
    (fun i => isUnitUniform_dimensionalBlowup μ hμ 0 hμ.2.1 (hr i))
  exact ⟨ν, hν, hν.1, IsUnitUniform.ne_zero ν hν,
    r ∘ φ, fun i => hr (φ i), hrinf.comp hφ.tendsto_atTop, hlim⟩
end Preiss
end
section
open MeasureTheory
namespace Preiss
variable {n m : ℕ}
end Preiss
end
section
open MeasureTheory Metric Set
open scoped CompactlySupported
namespace Preiss
variable {n : ℕ}
noncomputable def flatnessEnergy {m : ℕ} (φ : C_c(Euclidean n, ℝ))
    (ν : Measure (Euclidean n)) (V : Plane m n) : ℝ :=
  ∫ z, φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂ν
noncomputable def flatness (m : ℕ) (φ : C_c(Euclidean n, ℝ))
    (ν : Measure (Euclidean n)) : ℝ :=
  sInf (Set.range (flatnessEnergy φ ν : Plane m n → ℝ))
end Preiss
end
section
open MeasureTheory Metric Set
open scoped CompactlySupported ENNReal
namespace Preiss
variable {m n : ℕ}
theorem integrable_flatnessEnergy_integrand (φ : C_c(Euclidean n, ℝ))
    (μ : Measure (Euclidean n)) [IsFiniteMeasureOnCompacts μ] (V : Plane m n) :
    Integrable (fun z => φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2) μ := by
  have hc : Continuous (fun z => φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2) :=
    φ.continuous.mul ((continuous_infDist_pt (V.1 : Set (Euclidean n))).pow 2)
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
theorem flatnessEnergy_nonneg (φ : C_c(Euclidean n, ℝ))
    (hφ : ∀ z, 0 ≤ φ z) (μ : Measure (Euclidean n)) (V : Plane m n) :
    0 ≤ flatnessEnergy φ μ V :=
  integral_nonneg (fun z => mul_nonneg (hφ z) (sq_nonneg _))
theorem flatness_nonneg_of_nonneg (m : ℕ) (φ : C_c(Euclidean n, ℝ))
    (hφ : ∀ z, 0 ≤ φ z) (μ : Measure (Euclidean n)) :
    0 ≤ flatness m φ μ := by
  unfold flatness
  by_cases h : (Set.range (flatnessEnergy φ μ : Plane m n → ℝ)).Nonempty
  · apply le_csInf h
    rintro _ ⟨V, rfl⟩
    exact flatnessEnergy_nonneg φ hφ μ V
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
theorem flatnessEnergy_restrict_plane (φ : C_c(Euclidean n, ℝ))
    (V : Plane m n) (c : ℝ≥0∞) :
    flatnessEnergy φ (c • (Measure.hausdorffMeasure (m : ℝ)).restrict
      (V.1 : Set (Euclidean n))) V = 0 := by
  unfold flatnessEnergy
  rw [integral_smul_measure]
  have hzero : (∫ z in (V.1 : Set (Euclidean n)),
      φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2
        ∂(Measure.hausdorffMeasure (m : ℝ))) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem V.1.closed_of_finiteDimensional.measurableSet] with z hz
    simp only [infDist_zero_of_mem hz, zero_pow (by decide : 2 ≠ 0), mul_zero, Pi.zero_apply]
  rw [hzero, smul_zero]
theorem flatness_eq_zero_of_isFlat_of_nonneg (φ : C_c(Euclidean n, ℝ))
    (hφ : ∀ z, 0 ≤ φ z) (μ : Measure (Euclidean n)) (hμ : IsFlat m μ) :
    flatness m φ μ = 0 := by
  obtain ⟨V, c, _, _, rfl⟩ := hμ
  apply le_antisymm ?_ (flatness_nonneg_of_nonneg m φ hφ _)
  have hb : BddBelow (Set.range (flatnessEnergy φ
      (c • (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))) :
        Plane m n → ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact flatnessEnergy_nonneg φ hφ _ W
  exact (csInf_le hb (Set.mem_range_self V)).trans_eq
    (flatnessEnergy_restrict_plane φ V c)
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem flatnessEnergy_eq_integral_projection (φ : C_c(Euclidean n, ℝ))
    (μ : Measure (Euclidean n)) (V : Plane m n) :
    flatnessEnergy φ μ V = ∫ z, φ z * ‖z - planeProjection V z‖ ^ 2 ∂μ := by
  have h (z : Euclidean n) : infDist z (V.1 : Set (Euclidean n)) =
      ‖z - V.1.starProjection z‖ := by
    rw [Submodule.starProjection_minimal, infDist_eq_iInf]
    rfl
  unfold flatnessEnergy planeProjection
  apply integral_congr_ae
  filter_upwards [] with z
  rw [h]
theorem continuous_integral_projectionEnergy (φ : C_c(Euclidean n, ℝ))
    (μ : Measure (Euclidean n)) [IsFiniteMeasureOnCompacts μ] :
    Continuous (fun P : Euclidean n →L[ℝ] Euclidean n =>
      ∫ z, φ z * ‖z - P z‖ ^ 2 ∂μ) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (k := tsupport φ) φ.hasCompactSupport
  · fun_prop
  · intro P z _ hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
theorem flatness_exists_minimizer_of_finite_on_compacts (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (μ : Measure (Euclidean n))
    [IsFiniteMeasureOnCompacts μ] :
    ∃ V : Plane m n, flatness m φ μ = flatnessEnergy φ μ V ∧
      ∀ W : Plane m n, flatness m φ μ ≤ flatnessEnergy φ μ W := by
  obtain ⟨V₀⟩ := nonempty_plane_of_le hmn
  have hne : (rankProjectionSet m n).Nonempty := by
    rw [← range_planeProjection]
    exact ⟨planeProjection V₀, Set.mem_range_self V₀⟩
  obtain ⟨P, hP, hmin⟩ := (isCompact_rankProjectionSet m n).exists_isMinOn hne
    (continuous_integral_projectionEnergy φ μ).continuousOn
  rw [← range_planeProjection] at hP
  obtain ⟨V, rfl⟩ := hP
  have hV (W : Plane m n) : flatnessEnergy φ μ V ≤ flatnessEnergy φ μ W := by
    rw [flatnessEnergy_eq_integral_projection, flatnessEnergy_eq_integral_projection]
    exact hmin (by rw [← range_planeProjection]; exact Set.mem_range_self W)
  have heq : flatness m φ μ = flatnessEnergy φ μ V := by
    apply IsLeast.csInf_eq
    refine ⟨Set.mem_range_self V, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact hV W
  refine ⟨V, heq, ?_⟩
  intro W
  rw [heq]
  exact hV W
end Preiss
end
end
section
open Filter Metric Topology
namespace Preiss
theorem tendsto_of_subsequence_subsequence {X : Type*} [PseudoMetricSpace X]
    (f : ℕ → X) (x : X)
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      Tendsto (f ∘ ψ ∘ ρ) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hnot
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  obtain ⟨ρ, hρ, hconv⟩ := h ψ hψ
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp hconv ε hε).exists
  exact hbad (ρ i) hi
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem vague_integral_projectionEnergy_moving
    (φ : C_c(Euclidean n, ℝ)) (μ : ℕ → Measure (Euclidean n))
    (ν : Measure (Euclidean n)) (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν)
    (P : ℕ → (Euclidean n →L[ℝ] Euclidean n)) (Q : Euclidean n →L[ℝ] Euclidean n)
    (hPQ : Tendsto P atTop (𝓝 Q)) :
    Tendsto (fun i => ∫ z, φ z * ‖z - P i z‖ ^ 2 ∂μ i) atTop
      (𝓝 (∫ z, φ z * ‖z - Q z‖ ^ 2 ∂ν)) := by
  let F (T : Euclidean n →L[ℝ] Euclidean n) (z : Euclidean n) := φ z * ‖z - T z‖ ^ 2
  let g (T : Euclidean n →L[ℝ] Euclidean n) : C_c(Euclidean n, ℝ) :=
    { toContinuousMap := ⟨F T, by dsimp [F]; fun_prop⟩
      hasCompactSupport' := φ.hasCompactSupport.mul_right }
  let K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hzero (T : Euclidean n →L[ℝ] Euclidean n) (z : Euclidean n) (hz : z ∉ K) :
      g T z = 0 := by
    change φ z * ‖z - T z‖ ^ 2 = 0
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hF : Continuous (fun w : (Euclidean n →L[ℝ] Euclidean n) × K => F w.1 w.2) := by
    dsimp [F]
    fun_prop
  have hunif : ∀ ε > 0, ∀ᶠ i in atTop, ∀ z, |g (P i) z - g Q z| < ε := by
    intro ε hε
    have hlocal := Metric.tendstoUniformly_iff.mp
      (Continuous.tendstoUniformly (fun T => fun z : K => F T z) hF Q) ε hε
    filter_upwards [hPQ.eventually hlocal] with i hi
    intro z
    by_cases hz : z ∈ K
    · change |F (P i) z - F Q z| < ε
      simpa only [Real.dist_eq, abs_sub_comm] using hi (⟨z, hz⟩ : K)
    · rw [hzero (P i) z hz, hzero Q z hz, sub_self, abs_zero]
      exact hε
  exact vague_integral_moving_compact_test μ ν hμ hν hlim K hK (fun i => g (P i))
    (g Q) (fun i => hzero (P i)) (hzero Q) hunif
end Preiss
end
end
section
open MeasureTheory Metric Set Filter Topology
open scoped CompactlySupported ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem flatness_tendsto_of_vague (hmn : m ≤ n) (φ : C_c(Euclidean n, ℝ))
    (μ : ℕ → Measure (Euclidean n)) (ν : Measure (Euclidean n))
    (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν) :
    Tendsto (fun i => flatness m φ (μ i)) atTop (𝓝 (flatness m φ ν)) := by
  have hex (i : ℕ) : ∃ V : Plane m n,
      flatness m φ (μ i) = flatnessEnergy φ (μ i) V ∧
        ∀ W : Plane m n, flatness m φ (μ i) ≤ flatnessEnergy φ (μ i) W := by
    letI : (μ i).Regular := hμ i
    exact flatness_exists_minimizer_of_finite_on_compacts hmn φ (μ i)
  choose V heq hmin using hex
  letI : ν.Regular := hν
  obtain ⟨V₀, hνeq, hνmin⟩ := flatness_exists_minimizer_of_finite_on_compacts hmn φ ν
  apply tendsto_of_subsequence_subsequence
  intro ψ hψ
  obtain ⟨Q, hQ, ρ, hρ, hPQ⟩ := (isCompact_rankProjectionSet m n).tendsto_subseq
    (x := fun i => planeProjection (V (ψ i))) (fun i => by
      rw [← range_planeProjection]
      exact Set.mem_range_self _)
  rw [← range_planeProjection] at hQ
  obtain ⟨W, rfl⟩ := hQ
  have hsub : Measure.WeaklyConverges (fun i => μ (ψ (ρ i))) ν :=
    fun f => (hlim f).comp (hψ.comp hρ).tendsto_atTop
  have henergy : Tendsto (fun i => flatnessEnergy φ (μ (ψ (ρ i))) (V (ψ (ρ i))))
      atTop (𝓝 (flatnessEnergy φ ν W)) := by
    simpa only [flatnessEnergy_eq_integral_projection, Function.comp_def] using
      vague_integral_projectionEnergy_moving φ (fun i => μ (ψ (ρ i))) ν
        (fun i => hμ _) hν hsub (fun i => planeProjection (V (ψ (ρ i))))
        (planeProjection W) hPQ
  have hfixed : Tendsto (fun i => flatnessEnergy φ (μ (ψ (ρ i))) V₀)
      atTop (𝓝 (flatnessEnergy φ ν V₀)) := by
    simpa only [flatnessEnergy_eq_integral_projection] using
      vague_integral_projectionEnergy_moving φ (fun i => μ (ψ (ρ i))) ν
        (fun i => hμ _) hν hsub (fun _ => planeProjection V₀) (planeProjection V₀)
        tendsto_const_nhds
  have hupper : flatnessEnergy φ ν W ≤ flatnessEnergy φ ν V₀ :=
    le_of_tendsto_of_tendsto henergy hfixed (Filter.Eventually.of_forall fun i =>
      (heq _).symm.le.trans (hmin _ V₀))
  have hE : flatnessEnergy φ ν W = flatness m φ ν := by
    apply le_antisymm ?_ (hνmin W)
    exact hupper.trans_eq hνeq.symm
  refine ⟨ρ, hρ, ?_⟩
  change Tendsto (fun i => flatness m φ (μ (ψ (ρ i)))) atTop (𝓝 (flatness m φ ν))
  have hseq : (fun i => flatness m φ (μ (ψ (ρ i)))) =
      (fun i => flatnessEnergy φ (μ (ψ (ρ i))) (V (ψ (ρ i)))) :=
    funext fun i => heq _
  rw [hseq]
  rwa [hE] at henergy
end Preiss
end
end
section
open MeasureTheory Metric Set Filter
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
def IsFlatnessCutoff (φ : C_c(Euclidean n, ℝ)) : Prop :=
  (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
  (∀ z, ‖z‖ ≤ 1 → φ z = 1) ∧ tsupport φ ⊆ ball 0 2
theorem exists_flatnessCutoff (n : ℕ) :
    ∃ φ : C_c(Euclidean n, ℝ), IsFlatnessCutoff φ := by
  obtain ⟨f, hone, hcompact, hsupp, hbounds⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_closedBall (0 : Euclidean n) 1) isOpen_ball
      (closedBall_subset_ball (one_lt_two : (1 : ℝ) < 2))
  refine ⟨⟨f, hcompact⟩, hbounds, ?_, hsupp⟩
  intro z hz
  change f z = 1
  exact hone (by simpa only [mem_closedBall, dist_zero_right] using hz)
theorem flatness_exists_minimizer (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) :
    ∃ V : Plane m n, flatness m φ μ = flatnessEnergy φ μ V ∧
      ∀ W : Plane m n, flatness m φ μ ≤ flatnessEnergy φ μ W := by
  letI : μ.Regular := hμ
  exact flatness_exists_minimizer_of_finite_on_compacts hmn φ μ
theorem flatness_eq_zero_of_isFlat (φ : C_c(Euclidean n, ℝ))
    (hφ : IsFlatnessCutoff φ) (μ : Measure (Euclidean n)) (hμ : IsFlat m μ) :
    flatness m φ μ = 0 := by
  exact flatness_eq_zero_of_isFlat_of_nonneg φ (fun z => (hφ.1 z).1) μ hμ
theorem exists_plane_ball_energy_le_of_flatness_le
    (hmn : m ≤ n) (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) (ε : ℝ) (hε : flatness m φ μ ≤ ε) :
    ∃ V : Plane m n,
      (∫ z in ball 0 1, (infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂μ) ≤ ε := by
  letI : μ.Regular := hμ
  obtain ⟨V, hV, _⟩ := flatness_exists_minimizer hmn φ hφ μ hμ
  refine ⟨V, ?_⟩
  calc
    (∫ z in ball 0 1, (infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂μ) =
        ∫ z in ball 0 1, φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂μ := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      change (infDist z (V.1 : Set (Euclidean n))) ^ 2 =
        φ z * (infDist z (V.1 : Set (Euclidean n))) ^ 2
      rw [hφ.2.1 z (by simpa only [dist_zero_right] using (mem_ball.mp hz).le), one_mul]
    _ ≤ flatnessEnergy φ μ V :=
      setIntegral_le_integral (integrable_flatnessEnergy_integrand φ μ V)
        (Filter.Eventually.of_forall fun z => mul_nonneg (hφ.1 z).1 (sq_nonneg _))
    _ = flatness m φ μ := hV.symm
    _ ≤ ε := hε
theorem flatness_continuous (hmn : m ≤ n) (φ : C_c(Euclidean n, ℝ))
    (hφ : IsFlatnessCutoff φ) (μ : ℕ → Measure (Euclidean n))
    (ν : Measure (Euclidean n)) (hμ : ∀ i, (μ i).Regular) (hν : ν.Regular)
    (hlim : Measure.WeaklyConverges μ ν) :
    Tendsto (fun i => flatness m φ (μ i)) atTop (𝓝 (flatness m φ ν)) := by
  exact flatness_tendsto_of_vague hmn φ μ ν hμ hν hlim
end Preiss
end
section
open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {n m : ℕ}
theorem continuousOn_flatness_dimensionalBlowup (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) (x : Euclidean n) :
    ContinuousOn (fun r => flatness m φ (dimensionalBlowup m μ x r)) (Ioi 0) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro r s hrs
  have hrs' : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 (s : ℝ)) :=
    (continuous_subtype_val.tendsto s).comp hrs
  have hblow := vague_dimensionalBlowup_moving (m := m) (fun _ => μ) μ
    (fun _ => hμ) hμ (fun _ => tendsto_const_nhds) (fun _ => x) x tendsto_const_nhds
    (fun i => (r i : ℝ)) (s : ℝ) (fun i => (r i).property) s.property hrs'
  change Tendsto (fun i => flatness m φ (dimensionalBlowup m μ x (r i : ℝ)))
    atTop (𝓝 (flatness m φ (dimensionalBlowup m μ x (s : ℝ))))
  exact flatness_tendsto_of_vague hmn φ _ _
    (fun i => regular_dimensionalBlowup μ hμ x (r i).property)
    (regular_dimensionalBlowup μ hμ x s.property) hblow
end Preiss
end
section
open Set
namespace Preiss
theorem exists_greatest_crossing (f : ℝ → ℝ) (a b ε : ℝ)
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : ε < f a) (hb : f b < ε) :
    ∃ c ∈ Ioo a b, f c = ε ∧ ∀ t ∈ Icc c b, f t ≤ ε := by
  let S := Icc a b ∩ f ⁻¹' {ε}
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : S.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab.le hf ⟨hb.le, ha.le⟩
    exact ⟨x, hx, hfx⟩
  obtain ⟨c, hc, hmax⟩ := hcompact.exists_isGreatest hne
  have hfc : f c = ε := hc.2
  have hac : a < c := lt_of_le_of_ne hc.1.1 (by
    intro h; subst c; exact ha.ne' hfc)
  have hcb : c < b := lt_of_le_of_ne hc.1.2 (by
    intro h; subst c; exact hb.ne hfc)
  refine ⟨c, ⟨hac,hcb⟩, hfc, ?_⟩
  intro t ht
  by_contra hnot
  have hft : ε < f t := lt_of_not_ge hnot
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc (hac.le.trans ht.1) le_rfl
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc' ht.2 (hf.mono hsub) ⟨hb.le,hft.le⟩
  have htu : t < u := lt_of_le_of_ne hu.1 (by
    intro h; subst u; exact hft.ne' hfu)
  have huc : u ≤ c := hmax ⟨hsub hu, hfu⟩
  exact (not_lt_of_ge huc) (lt_of_le_of_lt ht.1 htu)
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
theorem vague_limit_unique
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (ν ξ : Measure X)
    (hν : ν.Regular) (hξ : ξ.Regular)
    (hμν : Measure.WeaklyConverges μ ν) (hμξ : Measure.WeaklyConverges μ ξ) : ν = ξ := by
  letI : ν.Regular := hν
  letI : ξ.Regular := hξ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique (hμν f) (hμξ f)
end Preiss
end
section
open MeasureTheory Set Filter
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
def IsFlatnessGap (m : ℕ) (φ : C_c(Euclidean n, ℝ)) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ ν : Measure (Euclidean n), IsUnitUniform m ν → IsConical m ν →
    flatness m φ ν ≤ ε → IsFlat m ν
theorem exists_flatnessGap (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure (Euclidean n), IsUnitUniform m ν →
      IsConical m ν → (∃ V : Plane m n,
        (∫ z in Metric.ball 0 1, (Metric.infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂ν) ≤ ε) →
      IsFlat m ν)
    (hm : 0 < m) (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ) :
    ∃ ε : ℝ, IsFlatnessGap m φ ε := by
  obtain ⟨ε, hε, hflat⟩ := hgap
  refine ⟨ε, hε, ?_⟩
  intro ν hν hc hf
  exact hflat ν hν hc (exists_plane_ball_energy_le_of_flatness_le hmn φ hφ ν hν.1 ε hf)
def FirstCrossingData (m : ℕ) (μ : Measure (Euclidean n)) (x : Euclidean n)
    (φ : C_c(Euclidean n, ℝ)) (ε : ℝ) (α ξ : Measure (Euclidean n))
    (r σ : ℕ → ℝ) : Prop :=
  (∀ i, 0 < σ i ∧ σ i ≤ r i) ∧ Tendsto r atTop (𝓝 0) ∧
  Measure.WeaklyConverges (fun i => dimensionalBlowup m μ x (r i)) α ∧
  Measure.WeaklyConverges (fun i => dimensionalBlowup m μ x (σ i)) ξ ∧
  flatness m φ ξ = ε ∧
  (∀ i, flatness m φ (dimensionalBlowup m μ x (σ i)) = ε) ∧
  ∀ i t, t ∈ Icc (σ i) (r i) → flatness m φ (dimensionalBlowup m μ x t) ≤ ε
theorem first_crossing_ratio_tendsto_atTop (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ) (ε : ℝ) (hε : 0 < ε)
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) (x : Euclidean n)
    (α ξ : Measure (Euclidean n)) (hα : IsFlat m α) (hξ : IsUnitUniform m ξ)
    (r σ : ℕ → ℝ) (hcross : FirstCrossingData m μ x φ ε α ξ r σ) :
    Tendsto (fun i => r i / σ i) atTop atTop := by
  classical
  obtain ⟨hσ, hr0, hrα, hσξ, hξflat, hσflat, hinterval⟩ := hcross
  have hratio1 (i : ℕ) : 1 ≤ r i / σ i :=
    (le_div_iff₀ (hσ i).1).mpr (by simpa only [one_mul] using (hσ i).2)
  have hratioPos (i : ℕ) : 0 < r i / σ i := lt_of_lt_of_le zero_lt_one (hratio1 i)
  apply Filter.tendsto_atTop.mpr
  intro M
  by_contra hnot
  have hfreq : ∃ᶠ i in atTop, r i / σ i ∈ Icc 1 M := by
    apply (not_eventually.mp hnot).mono
    intro i hi
    exact ⟨hratio1 i, (lt_of_not_ge hi).le⟩
  obtain ⟨s, hs, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq' hfreq
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
  have hconv := vague_dimensionalBlowup_moving (m := m)
    (fun i => dimensionalBlowup m μ x (σ (τ i))) ξ
    (fun i => regular_dimensionalBlowup μ hμ x (hσ (τ i)).1) hξ.1
    (fun f => (hσξ f).comp hτ.tendsto_atTop) (fun _ => 0) 0 tendsto_const_nhds
    (fun i => r (τ i) / σ (τ i)) s (fun i => hratioPos (τ i)) hspos hlim
  have hcomp (i : ℕ) :
      dimensionalBlowup m (dimensionalBlowup m μ x (σ (τ i))) 0
        (r (τ i) / σ (τ i)) = dimensionalBlowup m μ x (r (τ i)) := by
    rw [dimensionalBlowup_comp _ _ _ _ _ (hσ (τ i)).1 (hratioPos (τ i)), smul_zero, add_zero]
    congr 1
    field_simp [(hσ (τ i)).1.ne']
  simp_rw [hcomp] at hconv
  have hαreg : α.Regular := by
    obtain ⟨V, c, hc, hctop, rfl⟩ := hα
    exact regular_flatOn V hctop.ne
  have heq : dimensionalBlowup m ξ 0 s = α :=
    vague_limit_unique _ _ _ (regular_dimensionalBlowup ξ hξ.1 0 hspos) hαreg hconv
      (fun f => (hrα f).comp hτ.tendsto_atTop)
  have hflat : IsFlat m ξ := isFlat_of_dimensionalBlowup_zero ξ s hspos (by rw [heq]; exact hα)
  have hz := flatness_eq_zero_of_isFlat φ hφ ξ hflat
  exact hε.ne' (hz.symm.trans hξflat).symm
theorem first_crossing_limit_flat_at_infinity (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hm : 0 < m) (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (ε : ℝ) (hε : IsFlatnessGap m φ ε)
    (μ : Measure (Euclidean n)) (hμ : μ.Regular) (x : Euclidean n)
    (α ξ : Measure (Euclidean n)) (hξ : IsUnitUniform m ξ)
    (r σ : ℕ → ℝ) (hcross : FirstCrossingData m μ x φ ε α ξ r σ)
    (hratio : Tendsto (fun i => r i / σ i) atTop atTop) :
    (∀ R ≥ 1, flatness m φ (dimensionalBlowup m ξ 0 R) ≤ ε) ∧
    ∀ ψ, IsTangentAtInfinity m ξ ψ → IsFlat m ψ := by
  obtain ⟨hσ, hr0, hrα, hσξ, hξflat, hσflat, hinterval⟩ := hcross
  have hscale (R : ℝ) (hR : 1 ≤ R) : flatness m φ (dimensionalBlowup m ξ 0 R) ≤ ε := by
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hconv := vague_dimensionalBlowup_moving (m := m)
      (fun i => dimensionalBlowup m μ x (σ i)) ξ
      (fun i => regular_dimensionalBlowup μ hμ x (hσ i).1) hξ.1 hσξ
      (fun _ => 0) 0 tendsto_const_nhds (fun _ => R) R
      (fun _ => hRpos) hRpos tendsto_const_nhds
    have hcomp (i : ℕ) : dimensionalBlowup m (dimensionalBlowup m μ x (σ i)) 0 R =
        dimensionalBlowup m μ x (σ i * R) := by
      simpa only [smul_zero, add_zero] using
        dimensionalBlowup_comp μ x 0 (σ i) R (hσ i).1 hRpos
    have ht := flatness_continuous hmn φ hφ _ _
      (fun i => regular_dimensionalBlowup _
        (regular_dimensionalBlowup μ hμ x (hσ i).1) 0 hRpos)
      (regular_dimensionalBlowup ξ hξ.1 0 hRpos) hconv
    apply le_of_tendsto ht
    filter_upwards [hratio.eventually (eventually_ge_atTop R)] with i hi
    rw [hcomp]
    apply hinterval i (σ i * R)
    refine ⟨?_, ?_⟩
    · nlinarith [(hσ i).1]
    · have hh := (le_div_iff₀ (hσ i).1).mp hi
      simpa only [mul_comm] using hh
  refine ⟨hscale, ?_⟩
  intro ψ hψ
  have huψ := isUnitUniform_of_tangentAtInfinity ξ ψ hξ hψ
  apply hε.2 ψ huψ ((hrig ξ ψ hξ hψ).1)
  obtain ⟨hψreg, hψne, R, hRpos, hRtop, hlim⟩ := hψ
  have ht := flatness_continuous hmn φ hφ _ _
    (fun i => regular_dimensionalBlowup ξ hξ.1 0 (hRpos i)) hψreg hlim
  apply le_of_tendsto ht
  filter_upwards [hRtop.eventually (eventually_ge_atTop 1)] with i hi
  exact hscale (R i) hi
theorem exists_first_crossing_sequences_of_flatness_gt
    (hmn : m ≤ n) (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (ε : ℝ) (hε : 0 < ε)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensityAt m μ x)
    (hu : ∀ ν, IsDimensionalTangent m μ ν x → IsUnitUniform m ν)
    (α ζ : Measure (Euclidean n)) (hα : IsDimensionalTangent m μ α x)
    (hαflat : IsFlat m α) (hζ : IsDimensionalTangent m μ ζ x)
    (hζgt : ε < flatness m φ ζ) :
    ∃ (ξ : Measure (Euclidean n)) (r σ : ℕ → ℝ), IsUnitUniform m ξ ∧
      IsDimensionalTangent m μ ξ x ∧ FirstCrossingData m μ x φ ε α ξ r σ := by
  classical
  let f : ℝ → ℝ := fun t => flatness m φ (dimensionalBlowup m μ x t)
  have hμ : μ.Regular := inferInstance
  have hcont : ContinuousOn f (Ioi 0) :=
    continuousOn_flatness_dimensionalBlowup hmn φ hφ μ hμ x
  obtain ⟨r₀, hr₀pos, hr₀zero, hr₀lim⟩ := hα.2.2
  obtain ⟨t, htpos, htzero, htlim⟩ := hζ.2.2
  have hrf : Tendsto (fun i => f (r₀ i)) atTop (𝓝 0) := by
    have hh := flatness_continuous hmn φ hφ _ _
      (fun i => regular_dimensionalBlowup μ hμ x (hr₀pos i)) hα.1 hr₀lim
    simpa only [flatness_eq_zero_of_isFlat φ hφ α hαflat] using hh
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrf.eventually_lt_const hε)
  let r (i : ℕ) := r₀ (i + N)
  have hrpos (i : ℕ) : 0 < r i := hr₀pos (i+N)
  have hrzero : Tendsto r atTop (𝓝 0) := hr₀zero.comp (tendsto_add_atTop_nat N)
  have hrlim : Measure.WeaklyConverges (fun i => dimensionalBlowup m μ x (r i)) α :=
    fun g => (hr₀lim g).comp (tendsto_add_atTop_nat N)
  have hrsmall (i : ℕ) : f (r i) < ε := hN (i+N) (by omega)
  have htf : Tendsto (fun i => f (t i)) atTop (𝓝 (flatness m φ ζ)) :=
    flatness_continuous hmn φ hφ _ _
      (fun i => regular_dimensionalBlowup μ hμ x (htpos i)) hζ.1 htlim
  have hchoose (i : ℕ) : ∃ j, t j < r i ∧ ε < f (t j) :=
    ((htzero.eventually_lt_const (hrpos i)).and (Filter.Tendsto.eventually_const_lt hζgt htf)).exists
  choose j hjrad hjlarge using hchoose
  have hcross (i : ℕ) : ∃ c ∈ Ioo (t (j i)) (r i), f c = ε ∧
      ∀ u ∈ Icc c (r i), f u ≤ ε :=
    exists_greatest_crossing f (t (j i)) (r i) ε (hjrad i)
      (hcont.mono (fun u hu => lt_of_lt_of_le (htpos (j i)) hu.1))
      (hjlarge i) (hrsmall i)
  choose σ hσmem hσeq hσinterval using hcross
  have hσpos (i : ℕ) : 0 < σ i := (htpos (j i)).trans (hσmem i).1
  have hσle (i : ℕ) : σ i ≤ r i := (hσmem i).2.le
  have hσzero : Tendsto σ atTop (𝓝 0) :=
    squeeze_zero (fun i => (hσpos i).le) hσle hrzero
  obtain ⟨τ, ξ, hτ, hξreg, hξne, hξlim, _⟩ :=
    exists_dimensional_tangent_subseq_of_density_bounds μ x hd.densities σ hσpos hσzero
  have hξdim : IsDimensionalTangent m μ ξ x :=
    ⟨hξreg, hξne, σ ∘ τ, fun i => hσpos (τ i), hσzero.comp hτ.tendsto_atTop, hξlim⟩
  have hξflat : flatness m φ ξ = ε := by
    have hh := flatness_continuous hmn φ hφ _ _
      (fun i => regular_dimensionalBlowup μ hμ x (hσpos (τ i))) hξreg hξlim
    have heq : (fun i => flatness m φ (dimensionalBlowup m μ x (σ (τ i)))) =
        (fun _ : ℕ => ε) := by
      funext i
      exact hσeq (τ i)
    rw [heq] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  refine ⟨ξ, r ∘ τ, σ ∘ τ, hu ξ hξdim, hξdim, ?_⟩
  refine ⟨fun i => ⟨hσpos (τ i), hσle (τ i)⟩, hrzero.comp hτ.tendsto_atTop,
    fun g => (hrlim g).comp hτ.tendsto_atTop, hξlim, hξflat, ?_, ?_⟩
  · intro i
    exact hσeq (τ i)
  · intro i u hu
    exact hσinterval (τ i) u hu
theorem exists_dilate_flatness_gt_of_unitUniform_not_flat
    (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hm : 0 < m) (hmn : m ≤ n) (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (ε : ℝ) (hε : IsFlatnessGap m φ ε)
    (ν : Measure (Euclidean n)) (hν : IsUnitUniform m ν) (hnot : ¬ IsFlat m ν) :
    ∃ R > 0, ε < flatness m φ (dimensionalBlowup m ν 0 R) := by
  by_contra hbad
  push_neg at hbad
  obtain ⟨ψ, hψu, hψ⟩ := exists_unitUniform_tangentAtInfinity ν hν
  have hψflat : IsFlat m ψ := by
    apply hε.2 ψ hψu ((hrig ν ψ hν hψ).1)
    obtain ⟨hψreg, hψne, R, hR, hRtop, hlim⟩ := hψ
    apply le_of_tendsto (flatness_continuous hmn φ hφ _ _
      (fun i => regular_dimensionalBlowup ν hν.1 0 (hR i)) hψreg hlim)
    exact Filter.Eventually.of_forall (fun i => hbad (R i) (hR i))
  exact hnot ((hrig ν ψ hν hψ).2 hψflat)
theorem exists_first_crossing_sequences (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hm : 0 < m) (hmn : m ≤ n)
    (φ : C_c(Euclidean n, ℝ)) (hφ : IsFlatnessCutoff φ)
    (ε : ℝ) (hε : IsFlatnessGap m φ ε)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensityAt m μ x)
    (hu : ∀ ν, IsDimensionalTangent m μ ν x → IsUnitUniform m ν)
    (α ζ : Measure (Euclidean n)) (hα : IsDimensionalTangent m μ α x)
    (hαflat : IsFlat m α) (hζ : IsDimensionalTangent m μ ζ x) (hζnotflat : ¬ IsFlat m ζ) :
    ∃ (ξ : Measure (Euclidean n)) (r σ : ℕ → ℝ), IsUnitUniform m ξ ∧
      IsDimensionalTangent m μ ξ x ∧ FirstCrossingData m μ x φ ε α ξ r σ := by
  obtain ⟨R, hR, hRlarge⟩ := exists_dilate_flatness_gt_of_unitUniform_not_flat hrig
    hm hmn φ hφ ε hε ζ (hu ζ hζ) hζnotflat
  exact exists_first_crossing_sequences_of_flatness_gt hmn φ hφ ε hε.1 μ x hd hu
    α (dimensionalBlowup m ζ 0 R) hα hαflat (hζ.dilate hR) hRlarge
end Preiss
end
section
open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported
namespace Preiss
theorem exists_pos_smul_of_vague_and_scaled_vague
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (ν ξ : Measure X)
    (hν : ν.Regular) (hξ : ξ.Regular) (hν0 : ν ≠ 0) (hξ0 : ξ ≠ 0)
    (c : ℕ → ℝ≥0∞) (hlim : Measure.WeaklyConverges μ ν)
    (hscaled : Measure.WeaklyConverges (fun i => c i • μ i) ξ) :
    ∃ a : ℝ≥0∞, 0 < a ∧ a < ∞ ∧ ξ = a • ν := by
  classical
  haveI : ν.Regular := hν
  haveI : ξ.Regular := hξ
  obtain ⟨f, hf⟩ : ∃ f : C_c(X, ℝ), (∫ x, f x ∂ν) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hν0
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    simpa using h f
  let a : ℝ := (∫ x, f x ∂ξ) / (∫ x, f x ∂ν)
  have hcoef : Tendsto (fun i => (c i).toReal) atTop (𝓝 a) := by
    have hevent : ∀ᶠ i in atTop, (∫ x, f x ∂μ i) ≠ 0 :=
      (hlim f).eventually_ne hf
    have hdiv := (hscaled f).div (hlim f) hf
    apply hdiv.congr'
    filter_upwards [hevent] with i hi
    simp [integral_smul_measure, smul_eq_mul, hi]
  have ha : 0 ≤ a := ge_of_tendsto' hcoef (fun i => ENNReal.toReal_nonneg)
  haveI : (ENNReal.ofReal a • ν).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  have heq : ξ = ENNReal.ofReal a • ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hmul := hcoef.mul (hlim g)
    have hleft := hscaled g
    simp only [integral_smul_measure, smul_eq_mul] at hleft ⊢
    rw [ENNReal.toReal_ofReal ha]
    exact tendsto_nhds_unique hleft hmul
  have hapos : 0 < a := lt_of_le_of_ne ha (by
    intro hzero
    apply hξ0
    simpa [← hzero] using heq)
  exact ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr hapos, ENNReal.ofReal_lt_top, heq⟩
end Preiss
end
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
theorem tangent_iff_dimensional_ray_of_ball_bounds
    (μ ν : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    {p q R : ℝ} (hp : 0 < p) (hq : 0 < q) (hR : 0 < R)
    (hup : ∀ t, 0 < t → t < R → μ (closedBall x t) ≤ ENNReal.ofReal (q * t ^ m))
    (hlo : ∀ t, 0 < t → t < R → ENNReal.ofReal (p * t ^ m) ≤ μ (closedBall x t)) :
    IsTangentMeasure μ ν x ↔ ∃ ξ : Measure (Euclidean n),
      IsDimensionalTangent m μ ξ x ∧
        ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ν = c • ξ := by
  constructor
  · rintro ⟨hνreg, hνne, r, c, hr, hc, hctop, hr0, hlim⟩
    obtain ⟨φ, ξ, hφ, hξreg, hξne, hξlim, _⟩ :=
      exists_dimensional_tangent_subseq_of_ball_bounds μ x hp hq hR hup hlo r hr hr0
    have heq (i : ℕ) :
        (c (φ i) * ENNReal.ofReal ((r (φ i)) ^ m)) • dimensionalBlowup m μ x (r (φ i)) =
          c (φ i) • μ.map (blowUpMap x (r (φ i))) := by
      unfold dimensionalBlowup
      rw [smul_smul, mul_assoc, ENNReal.mul_inv_cancel
        (ENNReal.ofReal_pos.mpr (pow_pos (hr (φ i)) m)).ne' ENNReal.ofReal_ne_top, mul_one]
      rfl
    have hscaled : Measure.WeaklyConverges
        (fun i => (c (φ i) * ENNReal.ofReal ((r (φ i)) ^ m)) •
          dimensionalBlowup m μ x (r (φ i))) ν := by
      simp only [heq]
      exact hlim.comp hφ.tendsto_atTop
    obtain ⟨a, ha, hatop, heqa⟩ := exists_pos_smul_of_vague_and_scaled_vague
      (fun i => dimensionalBlowup m μ x (r (φ i))) ξ ν hξreg hνreg hξne hνne
      (fun i => c (φ i) * ENNReal.ofReal ((r (φ i)) ^ m)) hξlim hscaled
    exact ⟨ξ, ⟨hξreg, hξne, r ∘ φ, fun i => hr (φ i), hr0.comp hφ.tendsto_atTop, hξlim⟩,
      a, ha, hatop, heqa⟩
  · rintro ⟨ξ, hξ, c, hc, hctop, rfl⟩
    exact isTangentMeasure_smul hξ.isTangentMeasure hc hctop
theorem tangent_iff_dimensional_ray_of_density_bounds
    (μ ν : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (h : HasPositiveFiniteDensitiesAt m μ x) :
    IsTangentMeasure μ ν x ↔ ∃ ξ : Measure (Euclidean n),
      IsDimensionalTangent m μ ξ x ∧
        ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ν = c • ξ := by
  obtain ⟨p, q, R, hp, hq, hR, hup, hlo⟩ := SUniformAux.ball_bounds_of_mem
    (show x ∈ positiveFiniteDensitySet (m : ℝ) μ from
      ⟨h.1, lower_le_upper_density (m : ℝ) x, h.2⟩)
  exact tangent_iff_dimensional_ray_of_ball_bounds μ ν x hp hq hR
    (by simpa only [Real.rpow_natCast] using hup)
    (by simpa only [Real.rpow_natCast] using hlo)
end Preiss
end
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_flat_dimensionalTangent_of_flat_tangent
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensitiesAt m μ x)
    (ν : Measure (Euclidean n)) (hν : IsTangentMeasure μ ν x) (hflat : IsFlat m ν) :
    ∃ ξ, IsDimensionalTangent m μ ξ x ∧ IsFlat m ξ := by
  obtain ⟨ξ, hξ, c, hc, hctop, rfl⟩ :=
    (tangent_iff_dimensional_ray_of_density_bounds μ ν x hd).mp hν
  exact ⟨ξ, hξ, (isFlat_smul_iff ξ hc hctop).mp hflat⟩
theorem all_tangents_flat_of_dimensionalTangents
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensitiesAt m μ x)
    (hflat : ∀ ξ, IsDimensionalTangent m μ ξ x → IsFlat m ξ) :
    ∀ ν, IsTangentMeasure μ ν x → IsFlat m ν := by
  intro ν hν
  obtain ⟨ξ, hξ, c, hc, hctop, rfl⟩ :=
    (tangent_iff_dimensional_ray_of_density_bounds μ ν x hd).mp hν
  exact (hflat ξ hξ).smul hc hctop
theorem all_dimensionalTangents_flat_of_smul
    (μ : Measure (Euclidean n)) (x : Euclidean n)
    (c : ℝ≥0∞) (hc : 0 < c) (hctop : c < ∞)
    (hflat : ∀ ξ, IsDimensionalTangent m (c • μ) ξ x → IsFlat m ξ) :
    ∀ ν, IsDimensionalTangent m μ ν x → IsFlat m ν := by
  intro ν hν
  exact (isFlat_smul_iff ν hc hctop).mp (hflat (c • ν) (hν.smul hc hctop))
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
theorem all_dimensionalTangents_flat_of_one
    (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure (Euclidean n), IsUnitUniform m ν →
      IsConical m ν → (∃ V : Plane m n,
        (∫ z in Metric.ball 0 1, (Metric.infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂ν) ≤ ε) →
      IsFlat m ν)
    (hm : 0 < m) (hmn : m ≤ n)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensityAt m μ x)
    (hu : ∀ ν, IsDimensionalTangent m μ ν x → IsUnitUniform m ν)
    (hf : ∃ ν, IsDimensionalTangent m μ ν x ∧ IsFlat m ν) :
    ∀ ν, IsDimensionalTangent m μ ν x → IsFlat m ν := by
  classical
  obtain ⟨φ, hφ⟩ := exists_flatnessCutoff n
  obtain ⟨ε, hε⟩ := exists_flatnessGap hgap hm hmn φ hφ
  obtain ⟨α, hα, hαflat⟩ := hf
  intro ζ hζ
  by_contra hζnotflat
  obtain ⟨ξ, r, σ, hξ, hξdim, hcross⟩ := exists_first_crossing_sequences hrig
    hm hmn φ hφ ε hε μ x hd hu α ζ hα hαflat hζ hζnotflat
  have hμ : μ.Regular := inferInstance
  have hratio := first_crossing_ratio_tendsto_atTop hmn φ hφ ε hε.1 μ hμ x
    α ξ hαflat hξ r σ hcross
  have hInfinityFlat := (first_crossing_limit_flat_at_infinity hrig hm hmn φ hφ ε hε μ hμ x
    α ξ hξ r σ hcross hratio).2
  obtain ⟨ψ, hψu, hψ⟩ := exists_unitUniform_tangentAtInfinity ξ hξ
  have hflat := (hrig ξ ψ hξ hψ).2 (hInfinityFlat ψ hψ)
  have hz := flatness_eq_zero_of_isFlat φ hφ ξ hflat
  have hvalue : flatness m φ ξ = ε := hcross.2.2.2.2.1
  exact hε.1.ne' (hz.symm.trans hvalue).symm
theorem all_tangents_flat_of_one (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure (Euclidean n), IsUnitUniform m ν →
      IsConical m ν → (∃ V : Plane m n,
        (∫ z in Metric.ball 0 1, (Metric.infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂ν) ≤ ε) →
      IsFlat m ν)
    (hm : 0 < m) (hmn : m ≤ n)
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensityAt m μ x)
    (hu : ∀ ν, IsTangentMeasure μ ν x → IsSUniform (m : ℝ) ν)
    (hf : ∃ ν, IsTangentMeasure μ ν x ∧ IsFlat m ν) :
    ∀ ν, IsTangentMeasure μ ν x → IsFlat m ν := by
  obtain ⟨q, hq, hqden⟩ := hd.exists_radiusPowerDensity
  let C : ℝ≥0∞ := ENNReal.ofReal q
  have hC : 0 < C := ENNReal.ofReal_pos.mpr hq
  have hCtop : C < ∞ := ENNReal.ofReal_lt_top
  have hCi : 0 < C⁻¹ := ENNReal.inv_pos.mpr hCtop.ne
  have hCitop : C⁻¹ < ∞ := lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hC.ne')
  let μ' := C⁻¹ • μ
  haveI : μ.Regular := inferInstance
  haveI : μ'.Regular := Measure.Regular.smul hCitop.ne
  haveI : IsLocallyFiniteMeasure μ' := inferInstance
  have hd' : HasPositiveFiniteDensityAt m μ' x := hd.smul hCi hCitop
  have hu' : ∀ ν, IsDimensionalTangent m μ' ν x → IsUnitUniform m ν :=
    (density_normalization_unitUniform hm μ x hq hqden hu).2.1
  obtain ⟨ν, hν, hνflat⟩ := hf
  obtain ⟨ξ, hξ, hξflat⟩ := exists_flat_dimensionalTangent_of_flat_tangent μ x hd.densities ν hν hνflat
  have hflat' : ∀ ν, IsDimensionalTangent m μ' ν x → IsFlat m ν :=
    all_dimensionalTangents_flat_of_one hrig hgap hm hmn μ' x hd' hu'
      ⟨C⁻¹ • ξ, hξ.smul hCi hCitop, hξflat.smul hCi hCitop⟩
  apply all_tangents_flat_of_dimensionalTangents μ x hd.densities
  exact all_dimensionalTangents_flat_of_smul μ x C⁻¹ hCi hCitop hflat'
end Preiss
end
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Preiss
theorem adapted_flat {n m : ℕ} (hrig : ∀ μ ν : Measure (Euclidean n), IsUnitUniform m μ → IsTangentAtInfinity m μ ν →
      IsConical m ν ∧ (IsFlat m ν → IsFlat m μ))
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure (Euclidean n), IsUnitUniform m ν →
      IsConical m ν → (∃ V : Plane m n,
        (∫ z in Metric.ball 0 1, (Metric.infDist z (V.1 : Set (Euclidean n))) ^ 2 ∂ν) ≤ ε) →
      IsFlat m ν)
    (hm : 0 < m) (hmn : m ≤ n)
    (μ : Measure (Euclidean n)) [IsFiniteMeasure μ]
    (h : ∀ᵐ x ∂μ, ∃ A : Euclidean n ≃L[ℝ] Euclidean n,
      HasPositiveFiniteDensityAt m (μ.map A) (A x) ∧
      ∀ ξ, IsTangentMeasure (μ.map A) ξ (A x) → IsSUniform (m : ℝ) ξ) :
    ∀ᵐ x ∂μ, ∀ ξ, IsTangentMeasure μ ξ x → IsFlat m ξ := by
  filter_upwards [h, ae_recenter_dimensionalTangent_of_locallyFinite (m := m) μ] with x hx hr
  obtain ⟨A,ha,hu⟩ := hx
  intro ξ hξ
  have hfst := first_flat hm hmn hr A ha hu
  have hflat := all_tangents_flat_of_one hrig hgap hm hmn _ _ ha hu hfst _ (tangent_linear A hξ)
  simpa only [undo] using flat_linear A.symm hflat
end Preiss

open Preiss
theorem OMA.solution : OMA.R_mo_377580_R1_H3_R1.H3 := by
  intro n m hm hmn
  exact fun hrig hgap => @adapted_flat n m hrig hgap hm hmn
