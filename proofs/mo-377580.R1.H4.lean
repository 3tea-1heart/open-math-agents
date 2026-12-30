import OMAReductions.R_mo_377580_R1

section

/-
Copyright (c) 2026 FormalizingGMT contributors. All rights reserved.
Released under Apache 2.0 license.
https://github.com/uw-math-ai/FormalizingGMT (c14a8d07)
以下摘取并修改了有关弱收敛、切测度及 Marstrand 定理的证明，合并模块并适配本题的 Mathlib。
-/

-- FormalizingGMT.RadonMeasures.Basic
section
open scoped BigOperators Real Nat Pointwise
open MeasureTheory MeasureTheory.Measure Metric Set Filter Topology ENNReal
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] {μ : Measure X}
end

-- FormalizingGMT.WeakConvergence.Basic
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

-- FormalizingGMT.WeakConvergence.CompactnessCriterion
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

-- FormalizingGMT.Densities.Basic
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
lemma lower_le_upper_density (s : ℝ) (x : X) :
    dimensional_lower_density μ s x ≤ dimensional_upper_density μ s x :=
  Filter.liminf_le_limsup
    (⟨⊤, by simp⟩)
    (⟨0, Filter.eventually_map.2 <| Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ _ => bot_le⟩)
lemma eventually_gt_of_lower_density_gt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : α < dimensional_lower_density μ s x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), α < dimensional_density_ratio μ s x r :=
  Filter.eventually_lt_of_lt_liminf h
lemma eventually_lt_of_upper_density_lt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : dimensional_upper_density μ s x < α) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), dimensional_density_ratio μ s x r < α :=
  Filter.eventually_lt_of_limsup_lt h
lemma frequently_gt_of_upper_density_gt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : α < dimensional_upper_density μ s x) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), α < dimensional_density_ratio μ s x r :=
  Filter.frequently_lt_of_lt_limsup ⟨0, fun _ _ => bot_le⟩ h
section PseudoMetric
variable {Y : Type*} [PseudoMetricSpace Y]
lemma dimensional_density_ratio_closedBall (ν : OuterMeasure Y) (s : ℝ) (x : Y) {r : ℝ}
    (hr : 0 ≤ r) :
    dimensional_density_ratio ν s x r
      = ν (Metric.closedBall x r) / ENNReal.ofReal ((2 * r) ^ s) := by
  rw [dimensional_density_ratio, Metric.closedEBall_ofReal hr]
end PseudoMetric
end

-- FormalizingGMT.TangentMeasures.Basic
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
lemma Measure.WeaklyConverges.congr_seq
    {F G : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hFG : ∀ i, F i = G i)
    (h : Measure.WeaklyConverges G ν) :
    Measure.WeaklyConverges F ν := by
  rw [funext hFG]
  exact h
end WeakConvergenceFacts
end MeasureTheory
section BlowUp
variable {n : ℕ}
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

-- FormalizingGMT.TangentMeasures.Doubling
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
section Doubling
variable {n : ℕ}
end Doubling
section Normalization
variable {n : ℕ}
end Normalization
end
end

-- FormalizingGMT.TangentMeasures.DensityIneqToTangentsLemmas1
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
lemma dimensional_upper_density_toOuterMeasure_eq {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) :
    dimensional_upper_density μ.toOuterMeasure s a =
      limsup (fun r : ℝ ↦ μ (closedBall a r) / ENNReal.ofReal ((2 * r) ^ s)) (𝓝[>] (0 : ℝ)) := by
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [dimensional_density_ratio_closedBall _ _ _ (le_of_lt (Set.mem_Ioi.mp hr))]
  rfl
lemma dimensional_lower_density_toOuterMeasure_eq {n : ℕ} (s : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n)) :
    dimensional_lower_density μ.toOuterMeasure s a =
      liminf (fun r : ℝ ↦ μ (closedBall a r) / ENNReal.ofReal ((2 * r) ^ s)) (𝓝[>] (0 : ℝ)) := by
  refine liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [dimensional_density_ratio_closedBall _ _ _ (le_of_lt (Set.mem_Ioi.mp hr))]
  rfl
def positiveFiniteDensitySet {n : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {a | 0 < dimensional_lower_density μ.toOuterMeasure s a ∧
    dimensional_lower_density μ.toOuterMeasure s a ≤ dimensional_upper_density μ.toOuterMeasure s a ∧
    dimensional_upper_density μ.toOuterMeasure s a < ∞}
noncomputable def RatioOfDensities {n : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  dimensional_lower_density μ.toOuterMeasure s a / dimensional_upper_density μ.toOuterMeasure s a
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
variable {n : ℕ}
namespace MattilaSupportGrowth
end MattilaSupportGrowth
variable {n : ℕ}
section Engine
variable {s d t r₀ : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)} {rs : ℕ → ℝ} {cs : ℕ → ℝ≥0∞} {lam : ℝ≥0∞}
end Engine
section Doubling
variable {s d t r₀ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)}
end Doubling
section DensityPoint
variable {s p q r₀ : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
  {a : EuclideanSpace ℝ (Fin n)} {rs : ℕ → ℝ} {cs : ℕ → ℝ≥0∞}
  {B : Set (EuclideanSpace ℝ (Fin n))}
end DensityPoint
end
end

-- FormalizingGMT.TangentMeasures.DensityIneqToTangentsLemmas2
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
def goodSet (s p q : ℝ) (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ ρ : ℝ, 0 < ρ → ρ < 1 / (m + 1) →
    ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall z ρ) ∧
      μ (closedBall z ρ) ≤ ENNReal.ofReal (q * ρ ^ s)}
lemma goodSet_subset {s p q p' q' : ℝ} {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hp : p' ≤ p) (hq : q ≤ q') :
    goodSet s p q m μ ⊆ goodSet s p' q' m μ := by
  intro z hz ρ hρ hρm
  obtain ⟨h1, h2⟩ := hz ρ hρ hρm
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h1,
    le_trans h2 (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hρ.le s)
  · exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hρ.le s)
lemma isClosed_goodSet (s p q : ℝ) (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : IsClosed (goodSet s p q m μ) := by
  refine isClosed_of_closure_subset fun z hz ρ hρ hρm ↦ ⟨?_, ?_⟩
  · 
    have hbase : ContinuousAt (fun δ : ℝ ↦ ρ - δ) 0 := by fun_prop
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ s) (ρ - 0) := by
      simpa using Real.continuousAt_rpow_const ρ s (Or.inl hρ.ne')
    have h1 : ContinuousAt (fun δ : ℝ ↦ p * (ρ - δ) ^ s) 0 :=
      continuousAt_const.mul (hrpow.comp hbase)
    have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (p * (ρ - δ) ^ s)) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (p * ρ ^ s))) := by
      have h2 := (ENNReal.continuous_ofReal.continuousAt.comp h1).tendsto
      simp only [Function.comp_def, sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hρ)] with δ hδ hδρ
    have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
    obtain ⟨y, hyB, hdist⟩ := Metric.mem_closure_iff.mp hz δ hδ0
    have hsub : closedBall y (ρ - δ) ⊆ closedBall z ρ := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      calc dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
        _ ≤ (ρ - δ) + δ := by
            gcongr
            rw [dist_comm]
            exact hdist.le
        _ = ρ := by ring
    exact le_trans (hyB (ρ - δ) (by linarith) (by linarith)).1 (measure_mono hsub)
  · 
    have hbase : ContinuousAt (fun δ : ℝ ↦ ρ + δ) 0 := by fun_prop
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ s) (ρ + 0) := by
      simpa using Real.continuousAt_rpow_const ρ s (Or.inl hρ.ne')
    have h1 : ContinuousAt (fun δ : ℝ ↦ q * (ρ + δ) ^ s) 0 :=
      continuousAt_const.mul (hrpow.comp hbase)
    have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (q * (ρ + δ) ^ s)) (𝓝[>] (0 : ℝ))
        (𝓝 (ENNReal.ofReal (q * ρ ^ s))) := by
      have h2 := (ENNReal.continuous_ofReal.continuousAt.comp h1).tendsto
      simp only [Function.comp_def, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / (m + 1) - ρ by linarith))]
      with δ hδ hδρ
    have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
    obtain ⟨y, hyB, hdist⟩ := Metric.mem_closure_iff.mp hz δ hδ0
    have hsub : closedBall z ρ ⊆ closedBall y (ρ + δ) := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      calc dist w y ≤ dist w z + dist z y := dist_triangle _ _ _
        _ ≤ ρ + δ := by gcongr
    exact le_trans (measure_mono hsub) (hyB (ρ + δ) (by linarith) (by linarith)).2
lemma exists_goodSet_mem {s : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ positiveFiniteDensitySet s μ)
    {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : ENNReal.ofReal θ < RatioOfDensities s μ a) :
    ∃ (p q : ℚ) (m : ℕ), 0 < (p : ℝ) ∧ 0 < (q : ℝ) ∧ θ * (q : ℝ) ≤ (p : ℝ) ∧
      dimensional_upper_density μ.toOuterMeasure s a * ENNReal.ofReal ((2 : ℝ) ^ s) <
        ENNReal.ofReal (q : ℝ) ∧
      a ∈ goodSet s (p : ℝ) (q : ℝ) m μ := by
  obtain ⟨hl, hlu, hu⟩ := ha
  set l := dimensional_lower_density μ.toOuterMeasure s a with hldef
  set u := dimensional_upper_density μ.toOuterMeasure s a with hudef
  have hupos : 0 < u := lt_of_lt_of_le hl hlu
  have hltop : l ≠ ∞ := ne_top_of_le_ne_top hu.ne hlu
  set L := l.toReal with hLdef
  set U := u.toReal with hUdef
  have hLpos : 0 < L := ENNReal.toReal_pos hl.ne' hltop
  have hUpos : 0 < U := ENNReal.toReal_pos hupos.ne' hu.ne
  have hLl : ENNReal.ofReal L = l := ENNReal.ofReal_toReal hltop
  have hUu : ENNReal.ofReal U = u := ENNReal.ofReal_toReal hu.ne
  have hθLU : θ * U < L := by
    have h1 : ENNReal.ofReal θ < ENNReal.ofReal (L / U) := by
      rw [ENNReal.ofReal_div_of_pos hUpos, hLl, hUu]
      exact hθ
    have h2 : θ < L / U := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    rwa [lt_div_iff₀ hUpos] at h2
  set D := L - θ * U with hD
  have hDpos : 0 < D := by simp only [hD]; linarith
  set η := min (L / 2) (D / (2 * (1 + θ))) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hηL : η ≤ L / 2 := min_le_left _ _
  have hηD : η ≤ D / (2 * (1 + θ)) := min_le_right _ _
  have hLη : 0 < L - η := by linarith
  have hη2 : η * (2 * (1 + θ)) ≤ D := (le_div_iff₀ (by positivity)).mp hηD
  have hkey : θ * (U + η) < L - η := by
    have h3 : η * (1 + θ) < D := by nlinarith
    simp only [hD] at h3
    nlinarith
  set c2 : ℝ := (2 : ℝ) ^ s with hc2
  have hc2pos : 0 < c2 := Real.rpow_pos_of_pos (by norm_num) s
  set p₀ := c2 * (L - η) with hp₀def
  set q₀ := c2 * (U + η) with hq₀def
  have hp₀ : 0 < p₀ := mul_pos hc2pos hLη
  have hq₀ : 0 < q₀ := mul_pos hc2pos (by linarith)
  have hθq : θ * q₀ < p₀ := by
    simp only [hp₀def, hq₀def]
    nlinarith
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (L - η) < μ (closedBall a r) / ENNReal.ofReal ((2 * r) ^ s) := by
    refine eventually_lt_of_lt_liminf ?_
    have h' : ENNReal.ofReal (L - η) < l := by
      rw [← hLl]
      exact (ENNReal.ofReal_lt_ofReal_iff hLpos).mpr (by linarith)
    rwa [hldef, dimensional_lower_density_toOuterMeasure_eq] at h'
  have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (closedBall a r) / ENNReal.ofReal ((2 * r) ^ s) < ENNReal.ofReal (U + η) := by
    refine eventually_lt_of_limsup_lt ?_
    have h' : u < ENNReal.ofReal (U + η) := by
      rw [← hUu]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rwa [hudef, dimensional_upper_density_toOuterMeasure_eq] at h'
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (p₀ * r ^ s) ≤ μ (closedBall a r) ∧
        μ (closedBall a r) ≤ ENNReal.ofReal (q₀ * r ^ s) := by
    filter_upwards [hev1, hev2, self_mem_nhdsWithin] with r h1 h2 hr0
    have hr : 0 < r := Set.mem_Ioi.mp hr0
    have hrs : (0 : ℝ) < (2 * r) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have hden_ne : ENNReal.ofReal ((2 * r) ^ s) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hrs
    have hprod : ∀ v : ℝ, 0 ≤ v →
        ENNReal.ofReal v * ENNReal.ofReal ((2 * r) ^ s)
          = ENNReal.ofReal (c2 * v * r ^ s) := by
      intro v hv
      rw [← ENNReal.ofReal_mul hv, Real.mul_rpow (by norm_num) hr.le]
      congr 1
      simp only [hc2]
      ring
    constructor
    · have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hden_ne)
        (Or.inl ENNReal.ofReal_ne_top)).mp h1
      refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) hmul)
      rw [hprod (L - η) hLη.le, hp₀def]
    · have hmul := (ENNReal.div_lt_iff (Or.inl hden_ne)
        (Or.inl ENNReal.ofReal_ne_top)).mp h2
      refine le_of_lt (lt_of_lt_of_le hmul (le_of_eq ?_))
      rw [hprod (U + η) (by linarith), hq₀def]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hh⟩ := hev
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hmem : a ∈ goodSet s p₀ q₀ m μ := by
    intro ρ hρ hρm
    refine hh (show dist ρ 0 < ε from ?_) (Set.mem_Ioi.mpr hρ)
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    exact lt_trans hρm hm
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show (θ * q₀ + p₀) / 2 < p₀ by linarith)
  have hppos : 0 < (p : ℝ) := by nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show q₀ < (p : ℝ) / θ by rw [lt_div_iff₀ hθ0]; nlinarith)
  have hqpos : 0 < (q : ℝ) := lt_trans hq₀ hq1
  have hθqp : θ * (q : ℝ) ≤ (p : ℝ) := by
    have h := (lt_div_iff₀ hθ0).mp hq2
    nlinarith
  have hqsup : dimensional_upper_density μ.toOuterMeasure s a * ENNReal.ofReal ((2 : ℝ) ^ s) <
      ENNReal.ofReal (q : ℝ) := by
    rw [← hudef, ← hUu, ← ENNReal.ofReal_mul hUpos.le]
    refine (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr ?_
    have : q₀ < (q : ℝ) := hq1
    simp only [hq₀def, hc2] at this
    nlinarith
  exact ⟨p, q, m, hppos, hqpos, hθqp, hqsup, goodSet_subset hp2.le hq1.le hmem⟩
def goodBallSet (s q : ℝ) (m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ (y : EuclideanSpace ℝ (Fin n)) (w : ℝ), 0 < w → w < 1 / (m + 1) →
    z ∈ closedBall y w → μ (closedBall y w) ≤ ENNReal.ofReal (q * w ^ s)}
lemma isClosed_goodBallSet (s q : ℝ) (m : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : IsClosed (goodBallSet s q m μ) := by
  refine isClosed_of_closure_subset fun z hz y w hw hwm hmem ↦ ?_
  have hbase : ContinuousAt (fun δ : ℝ ↦ w + δ) 0 := by fun_prop
  have hrpow : ContinuousAt (fun v : ℝ ↦ v ^ s) (w + 0) := by
    simpa using Real.continuousAt_rpow_const w s (Or.inl hw.ne')
  have h1 : ContinuousAt (fun δ : ℝ ↦ q * (w + δ) ^ s) 0 :=
    continuousAt_const.mul (hrpow.comp hbase)
  have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (q * (w + δ) ^ s)) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (q * w ^ s))) := by
    have h2 := (ENNReal.continuous_ofReal.continuousAt.comp h1).tendsto
    simp only [Function.comp_def, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / (m + 1) - w by linarith))]
    with δ hδ hδw
  have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
  obtain ⟨z', hz'B, hdist⟩ := Metric.mem_closure_iff.mp hz δ hδ0
  have hz'mem : z' ∈ closedBall y (w + δ) := by
    rw [mem_closedBall] at hmem ⊢
    calc dist z' y ≤ dist z' z + dist z y := dist_triangle _ _ _
      _ ≤ δ + w := by
          gcongr
          rw [dist_comm]
          exact hdist.le
      _ = w + δ := by ring
  have hsub : closedBall y w ⊆ closedBall y (w + δ) :=
    closedBall_subset_closedBall (by linarith)
  exact le_trans (measure_mono hsub) (hz'B y (w + δ) (by linarith) (by linarith) hz'mem)
end
end

-- FormalizingGMT.TangentMeasures.DensityIneqToTangents
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
end
end

-- FormalizingGMT.MarstrandTheorem
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
namespace SUniformAux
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
end
end

-- FormalizingGMT.RadonMeasures.RestrictionFiniteMeasure
section
open scoped BigOperators ENNReal
open MeasureTheory Set
section MeasureRestrict
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] {μ : Measure X}
theorem BorelRegularOuterMeasure.restrict_isRadon
    [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
    (E : Set X) (hE_fin : μ E < ⊤) :
    (μ.restrict E).Regular := by
  let _ : IsFiniteMeasure (μ.restrict E) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ]; simpa using hE_fin⟩
  let _ : TopologicalSpace.MetrizableSpace X :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  infer_instance
end MeasureRestrict
section MeasureApproximation
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
theorem closed_approx_of_isBorelRegular
    (μ : Measure X) (E : Set X) (hE : μ.toOuterMeasure.IsCaratheodory E)
    (hEfin : μ E < ∞) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ F : Set X, IsClosed F ∧ F ⊆ E ∧ μ (E \ F) < ε := by
  obtain ⟨B, hEB, hB_meas, hB_eq⟩ := exists_measurable_superset μ E
  have hBE_null : μ (B \ E) = 0 := by
    have hcar := hE B
    simp only [Measure.toOuterMeasure_apply] at hcar
    rw [Set.inter_eq_self_of_subset_right hEB, hB_eq] at hcar
    exact ((ENNReal.add_right_inj hEfin.ne).1 (by simpa using hcar)).symm
  obtain ⟨N, hBEN, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hBE_null
  set A : Set X := B \ N with hA_def
  have hA_meas : MeasurableSet A := hB_meas.diff hN_meas
  have hAE : A ⊆ E := by
    rintro x ⟨hxB, hxN⟩
    by_contra hxE
    exact hxN (hBEN ⟨hxB, hxE⟩)
  have hB_fin : μ B < ⊤ := hB_eq ▸ hEfin
  let _ : (μ.restrict B).Regular := BorelRegularOuterMeasure.restrict_isRadon B hB_fin
  have hA_restrict_ne_top : (μ.restrict B) A ≠ ⊤ := by
    rw [Measure.restrict_apply hA_meas]
    exact ne_top_of_le_ne_top hB_fin.ne (measure_mono Set.inter_subset_right)
  obtain ⟨F, hFA, hF_closed, hF_lt⟩ :=
    hA_meas.exists_isClosed_sdiff_lt (μ := μ.restrict B) hA_restrict_ne_top hε.ne'
  refine ⟨F, hF_closed, hFA.trans hAE, ?_⟩
  have hAF : μ (A \ F) < ε := by
    have hmeas : MeasurableSet (A \ F) := hA_meas.diff hF_closed.measurableSet
    rwa [Measure.restrict_apply hmeas,
      Set.inter_eq_self_of_subset_left (Set.sdiff_subset.trans Set.sdiff_subset)] at hF_lt
  have hsub : E \ F ⊆ (A \ F) ∪ N := by
    rintro x ⟨hxE, hxF⟩
    by_cases hxN : x ∈ N
    · exact Or.inr hxN
    · exact Or.inl ⟨⟨hEB hxE, hxN⟩, hxF⟩
  calc μ (E \ F) ≤ μ ((A \ F) ∪ N) := measure_mono hsub
    _ ≤ μ (A \ F) + μ N := measure_union_le _ _
    _ < ε := by rw [hN_null, add_zero]; exact hAF
end MeasureApproximation
end

-- FormalizingGMT.Densities.HausdorffUpperDensityOutsideLemmas
section
open MeasureTheory Measure Metric Set Filter ENNReal
open scoped NNReal Topology
variable {X : Type*} [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
noncomputable abbrev Hs_outer (s : ℝ) : OuterMeasure X :=
  OuterMeasure.mkMetric (fun r : ℝ≥0∞ => r ^ s)
noncomputable abbrev Hs_restrict (s : ℝ) (E : Set X) : OuterMeasure X :=
  OuterMeasure.restrict E (Hs_outer s)
def A_set (s : ℝ) (E : Set X) (t : ℝ≥0∞) : Set X :=
  {x ∈ Eᶜ | dimensional_upper_density (Hs_restrict s E) s x > t}
omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
lemma A_set_subset_compl {s : ℝ} {E : Set X} {t : ℝ≥0∞} :
    A_set s E t ⊆ Eᶜ :=
  fun _ hx => hx.1
omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma hausdorff_measure_eq_outer (s : ℝ) (S : Set X) :
    μH[s] S = (Hs_outer (X := X) s) S := by
  change (MeasureTheory.Measure.hausdorffMeasure s).toOuterMeasure S = _
  rw [MeasureTheory.Measure.hausdorffMeasure,
    MeasureTheory.Measure.mkMetric_toOuterMeasure]
lemma approx_by_closed_inside
    {s : ℝ} (_hs : 0 ≤ s) {E : Set X}
    (hE_meas : MeasurableSet[(Hs_outer (X := X) s).caratheodory] E)
    (hE_fin : (Hs_outer (X := X) s) E < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set X, IsClosed K ∧ K ⊆ E ∧ (Hs_outer s) (E \ K) < ε := by
  have hOM : ∀ S : Set X, (μH[s] : Measure X).toOuterMeasure S = (Hs_outer (X := X) s) S :=
    fun S => hausdorff_measure_eq_outer s S
  have hE_cara : (μH[s] : Measure X).toOuterMeasure.IsCaratheodory E := by
    intro t
    simpa only [hOM] using hE_meas t
  have hE_fin' : μH[s] E < ∞ := by
    rw [show μH[s] E = (μH[s] : Measure X).toOuterMeasure E from rfl, hOM]
    exact hE_fin
  obtain ⟨K, hK_closed, hK_sub, hK_lt⟩ :=
    closed_approx_of_isBorelRegular (μH[s] : Measure X) E hE_cara hE_fin' ε hε
  refine ⟨K, hK_closed, hK_sub, ?_⟩
  rw [← hOM (E \ K)]
  exact hK_lt
lemma A_subset_compl_K {s : ℝ} {E : Set X} {t : ℝ≥0∞}
    {K : Set X} (hK : K ⊆ E) :
    A_set s E t ⊆ Kᶜ :=
  fun x hx => mt (@hK x) (A_set_subset_compl hx)
omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
lemma fine_cover_of_mem_A_set
    {s : ℝ} {E : Set X} {t : ℝ≥0∞}
    {x : X} (hx : x ∈ A_set s E t) :
    ∀ δ > 0, ∃ ρ ∈ Ioo (0 : ℝ) δ,
      (Hs_restrict s E) (closedBall x ρ) >
        t * ENNReal.ofReal ((2 * ρ) ^ s) := by
  intro δ δ_pos;
  by_contra h_contra;
  convert hx.2.not_ge ?_ using 1
  generalize_proofs at *; (
  refine' csInf_le _ _ <;> norm_num;
  filter_upwards [ Ioo_mem_nhdsGT δ_pos ] with ρ hρ using by
    rw [ dimensional_density_ratio_closedBall _ _ _ hρ.1.le ]
    exact ENNReal.div_le_of_le_mul <| by aesop;)
lemma fine_cover_in_open
    {s : ℝ} {E : Set X} {t : ℝ≥0∞}
    {x : X} (hx : x ∈ A_set s E t)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∀ δ > 0, ∃ ρ ∈ Ioo (0 : ℝ) δ,
      closedBall x ρ ⊆ U ∧
      (Hs_restrict s E) (closedBall x ρ) >
        t * ENNReal.ofReal ((2 * ρ) ^ s) := by
  obtain ⟨ δ₁, hδ₁, hδ₁' ⟩ := Metric.mem_nhds_iff.1 ( hU.mem_nhds hxU );
  intro δ hδ_pos
  obtain ⟨ ρ, hρ₁, hρ₂ ⟩ := fine_cover_of_mem_A_set hx (Min.min δ₁ δ) (lt_min hδ₁ hδ_pos)
  use ρ
  simp [hρ₁, hρ₂];
  exact ⟨ ⟨ hρ₁.1, hρ₁.2.trans_le ( min_le_right _ _ ) ⟩, fun y hy => hδ₁' <| Metric.mem_ball.2 <| lt_of_le_of_lt ( Metric.mem_closedBall.1 hy ) <| hρ₁.2.trans_le ( min_le_left _ _ ), by simpa [ Hs_restrict ] using hρ₂ ⟩
omit [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma countable_of_pairwise_disjoint_balls
    {ι : Type*} {s : Set ι} {x : ι → X} {r : ι → ℝ}
    (hr_pos : ∀ i ∈ s, 0 < r i)
    (hpd : s.PairwiseDisjoint (fun i => closedBall (x i) (r i))) :
    s.Countable := by
  have h_countable : Set.Countable (Set.image (fun i => closedBall (x i) (r i)) s) := by
    have h_countable : Set.Countable {B : Set X | ∃ i ∈ s, B = closedBall (x i) (r i)} := by
      have h_disjoint : Set.PairwiseDisjoint {B : Set X | ∃ i ∈ s, B = closedBall (x i) (r i)} (fun B => interior B) := by
        intro B hB C hC hBC;
        obtain ⟨ i, hi, rfl ⟩ := hB; obtain ⟨ j, hj, rfl ⟩ := hC; exact Disjoint.mono ( interior_subset ) ( interior_subset ) ( hpd hi hj ( by aesop ) ) ;
      convert Set.PairwiseDisjoint.countable_of_nonempty_interior h_disjoint _;
      simp +decide [ interior_closedBall, hr_pos ];
      exact fun B i hi hB => hB.symm ▸ ⟨ x i, mem_interior_iff_mem_nhds.mpr ( Metric.closedBall_mem_nhds _ ( hr_pos i hi ) ) ⟩;
    exact h_countable.mono fun B hB => by obtain ⟨ i, hi, rfl ⟩ := hB; exact ⟨ i, hi, rfl ⟩ ;
  have h_inj : Set.InjOn (fun i => closedBall (x i) (r i)) s := by
    intro i hi j hj hij; have := hpd hi hj; simp_all +decide [ Set.disjoint_left ] ;
    contrapose! this;
    exact ⟨ this, x j, by simp +decide [ hr_pos j hj |> le_of_lt ] ⟩;
  exact countable_of_injective_of_countable_image h_inj h_countable
lemma gauge_factor_five (s : ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    ENNReal.ofReal ((2 * (5 * ρ)) ^ s) =
    ENNReal.ofReal ((5 : ℝ) ^ s) * ENNReal.ofReal ((2 * ρ) ^ s) := by
  rw [ ← ENNReal.ofReal_mul ( by positivity ), ← Real.mul_rpow ( by positivity ) ( by positivity ), mul_comm ] ; ring
lemma density_bound_inv {t : ℝ≥0∞} (ht : 0 < t) (ht_top : t ≠ ⊤)
    {a b : ℝ≥0∞} (h : t * a < b) :
    a ≤ t⁻¹ * b := by
  rw [ ← ENNReal.mul_le_mul_iff_right ( show t ≠ 0 by exact ne_of_gt ht ) ( by aesop ) ];
  rw [ ← mul_assoc, ENNReal.mul_inv_cancel ht.ne' ht_top, one_mul ] ; exact le_of_lt h
lemma tsum_restrict_le_of_disjoint (s : ℝ)
    {E : Set X}
    (_hE_car : MeasurableSet[(Hs_outer (X := X) s).caratheodory] E)
    {K : Set X} (_hK_sub : K ⊆ E)
    {u : Set X} (hu_count : u.Countable)
    (ρ : X → ℝ)
    (_hρ_pos : ∀ x ∈ u, 0 < ρ x)
    (hρ_ball : ∀ x ∈ u, closedBall x (ρ x) ⊆ Kᶜ)
    (hρ_disj : u.PairwiseDisjoint (fun x => closedBall x (ρ x))) :
    ∑' x : u, (Hs_outer s) (E ∩ closedBall (↑x) (ρ ↑x)) ≤ (Hs_outer s) (E \ K) := by
  have _ := hu_count.to_subtype
  have h_measure_iUnion : (MeasureTheory.Measure.restrict (MeasureTheory.Measure.hausdorffMeasure s) E) (⋃ x : u, closedBall (x : X) (ρ x)) = ∑' x : u, (MeasureTheory.Measure.restrict (MeasureTheory.Measure.hausdorffMeasure s) E) (closedBall (x : X) (ρ x)) := by
    rw [ MeasureTheory.measure_iUnion ];
    · exact fun x y hxy => hρ_disj x.2 y.2 ( Subtype.coe_injective.ne hxy );
    · exact fun x => measurableSet_closedBall;
  calc
    ∑' x : u, (Hs_outer s) (E ∩ closedBall (x : X) (ρ x)) =
        ∑' x : u, (MeasureTheory.Measure.restrict
          (MeasureTheory.Measure.hausdorffMeasure s) E) (closedBall (x : X) (ρ x)) := by
      apply tsum_congr
      intro x
      rw [MeasureTheory.Measure.restrict_apply measurableSet_closedBall,
        Set.inter_comm, hausdorff_measure_eq_outer]
    _ = (MeasureTheory.Measure.restrict
          (MeasureTheory.Measure.hausdorffMeasure s) E)
          (⋃ x : u, closedBall (x : X) (ρ x)) := h_measure_iUnion.symm
    _ = MeasureTheory.Measure.hausdorffMeasure s
          ((⋃ x : u, closedBall (x : X) (ρ x)) ∩ E) := by
      rw [MeasureTheory.Measure.restrict_apply]
      exact MeasurableSet.iUnion fun x => measurableSet_closedBall
    _ ≤ MeasureTheory.Measure.hausdorffMeasure s (E \ K) := by
      apply MeasureTheory.measure_mono
      intro z hz
      refine ⟨hz.2, ?_⟩
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz.1
      exact hρ_ball x x.2 hx
    _ = (Hs_outer s) (E \ K) := hausdorff_measure_eq_outer s (E \ K)
lemma vitali_cover_at_scale (s : ℝ) (_hs : 0 ≤ s)
    {E : Set X}
    (hE_meas : MeasurableSet[(Hs_outer (X := X) s).caratheodory] E)
    {t : ℝ≥0∞} (ht : 0 < t) (ht_top : t ≠ ⊤)
    {K : Set X} (hK_closed : IsClosed K) (hK_sub : K ⊆ E)
    (k : ℕ) :
    ∃ (T : Set X) (_ : T.Countable) (r : X → ℝ),
      A_set s E t ⊆ ⋃ x ∈ T, closedBall x (r x) ∧
      (∀ x ∈ T, r x ∈ Ioo (0 : ℝ) (1 / (↑k + 1))) ∧
      ∑' x : T, ENNReal.ofReal ((2 * r ↑x) ^ s) ≤
        ENNReal.ofReal ((5 : ℝ) ^ s) * t⁻¹ * (Hs_outer s) (E \ K) := by
  have h_fine : ∀ x ∈ A_set s E t, ∃ ρ ∈ Ioo (0 : ℝ) (1 / (5 * ((k : ℝ) + 1))),
      closedBall x ρ ⊆ Kᶜ ∧
      (Hs_restrict s E) (closedBall x ρ) > t * ENNReal.ofReal ((2 * ρ) ^ s) := by
    intro x hx
    exact fine_cover_in_open hx hK_closed.isOpen_compl (A_subset_compl_K hK_sub hx) _ (by positivity)
  choose! ρ hρ_range hρ_ball hρ_dens using h_fine
  obtain ⟨u, hu_sub, hu_disj, hu_cover⟩ :=
    @Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall X X _
      (A_set s E t) id ρ (1 / (5 * ((k : ℝ) + 1)))
      (fun a ha => le_of_lt (hρ_range a ha).2) 5 (by norm_num : (3 : ℝ) < 5)
  have hu_count : u.Countable :=
    countable_of_pairwise_disjoint_balls (fun x hx => (hρ_range x (hu_sub hx)).1) hu_disj
  refine ⟨u, hu_count, fun x => 5 * ρ x, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy_mem, hy_sub⟩ := hu_cover x hx
    exact mem_iUnion₂.2 ⟨y, hy_mem, hy_sub (mem_closedBall_self (hρ_range x hx).1.le)⟩
  · intro x hx
    have hρx := hρ_range x (hu_sub hx)
    exact ⟨mul_pos (by norm_num : (0:ℝ) < 5) hρx.1,
           calc 5 * ρ x < 5 * (1 / (5 * ((k : ℝ) + 1))) :=
                    mul_lt_mul_of_pos_left hρx.2 (by norm_num)
                _ = 1 / ((k : ℝ) + 1) := by field_simp⟩
  · 
    have h_factor : ∀ x : u, ENNReal.ofReal ((2 * (5 * ρ ↑x)) ^ s) =
        ENNReal.ofReal ((5 : ℝ) ^ s) * ENNReal.ofReal ((2 * ρ ↑x) ^ s) := by
      intro x; exact gauge_factor_five s (ρ ↑x) (hρ_range ↑x (hu_sub x.2)).1
    simp_rw [h_factor]
    rw [ENNReal.tsum_mul_left]
    have h_dens_bound : ∑' x : u, ENNReal.ofReal ((2 * ρ ↑x) ^ s) ≤
        t⁻¹ * ∑' x : u, (Hs_outer s) (E ∩ closedBall (↑x) (ρ ↑x)) := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun x =>
        density_bound_inv ht ht_top (by
          have := hρ_dens ↑x (hu_sub x.2)
          simp only [Hs_restrict, OuterMeasure.restrict_apply, Set.inter_comm] at this
          exact this)
    have h_disj_bound : ∑' x : u, (Hs_outer s) (E ∩ closedBall (↑x) (ρ ↑x)) ≤
        (Hs_outer s) (E \ K) := by
      exact tsum_restrict_le_of_disjoint s hE_meas hK_sub hu_count ρ
        (fun x hx => (hρ_range x (hu_sub hx)).1) (fun x hx => hρ_ball x (hu_sub hx)) hu_disj
    calc ENNReal.ofReal ((5 : ℝ) ^ s) * ∑' x : u, ENNReal.ofReal ((2 * ρ ↑x) ^ s)
        ≤ ENNReal.ofReal ((5 : ℝ) ^ s) * (t⁻¹ * ∑' x : u, (Hs_outer s) (E ∩ closedBall (↑x) (ρ ↑x))) :=
          mul_le_mul_right h_dens_bound _
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ s) * (t⁻¹ * (Hs_outer s) (E \ K)) :=
          mul_le_mul_right (mul_le_mul_right h_disj_bound _) _
      _ = ENNReal.ofReal ((5 : ℝ) ^ s) * t⁻¹ * (Hs_outer s) (E \ K) := by ring
omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma hausdorffMeasure_le_of_scale_covers {d : ℝ} (hd : 0 ≤ d)
    {S : Set X} (bound : ℝ≥0∞)
    (h : ∀ k : ℕ,
      ∃ (T : Set X) (_ : T.Countable)
        (r : X → ℝ),
        S ⊆ ⋃ x ∈ T, closedBall x (r x) ∧
        (∀ x ∈ T, r x ∈ Ioo (0 : ℝ) (1 / (↑k + 1))) ∧
        ∑' x : T, ENNReal.ofReal ((2 * r ↑x) ^ d) ≤ bound) :
    μH[d] S ≤ bound := by
  have := @hausdorffMeasure_le_liminf_tsum;
  contrapose! this;
  choose T hT r hr₁ hr₂ hr₃ using h;
  refine' ⟨ X, inferInstance, inferInstance, inferInstance, ℕ, fun k => T k, _, d, S, Filter.atTop, fun k => ENNReal.ofReal ( 2 / ( k + 1 ) ), _, _ ⟩ <;> simp_all +decide [ div_eq_mul_inv ];
  · have h_inv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h_ofReal : Tendsto
        (fun k : ℕ => ENNReal.ofReal (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h_inv
    have h_scaled := ENNReal.Tendsto.const_mul h_ofReal
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    simpa only [div_eq_mul_inv, mul_zero] using h_scaled
  · refine' ⟨ fun k x => Metric.closedBall x ( r k x ), _, _, _ ⟩;
    · refine' ⟨ 0, fun k hk x hx => _ ⟩;
      refine' le_trans ( Metric.ediam_le_of_forall_dist_le _ ) _;
      exact 2 * r k x;
      · exact fun y hy z hz => le_trans ( dist_triangle_right _ _ _ ) ( by linarith [ Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hz ] );
      · rw [ ENNReal.ofReal_le_iff_le_toReal ] <;> norm_num;
        · rw [ ENNReal.toReal_ofReal ( by positivity ) ] ; linarith [ hr₂ k x hx ];
        · exact ENNReal.mul_ne_top ENNReal.coe_ne_top ( ENNReal.ofReal_ne_top );
    · exact ⟨ 0, fun k hk => by simpa using hr₁ k ⟩;
    · refine' lt_of_le_of_lt ( Filter.liminf_le_of_frequently_le _ _ ) this;
      · refine' Filter.Eventually.frequently _;
        filter_upwards [ Filter.eventually_gt_atTop 0 ] with k hk;
        refine' le_trans _ ( hr₃ k );
        refine' ENNReal.tsum_le_tsum fun x => _;
        refine' le_trans ( ENNReal.rpow_le_rpow ( show ediam ( closedBall ( x : X ) ( r k x ) ) ≤ ENNReal.ofReal ( 2 * r k x ) from _ ) hd ) _;
        · refine' ediam_le _;
          intro y hy z hz; rw [ edist_dist ] ; exact ENNReal.ofReal_le_ofReal ( by linarith [ dist_triangle_right y z x, Metric.mem_closedBall.mp hy, Metric.mem_closedBall.mp hz ] ) ;
        · rw [ ENNReal.ofReal_rpow_of_pos ( mul_pos zero_lt_two ( hr₂ k x x.2 |>.1 ) ) ];
      · refine' ⟨ 0, Filter.Eventually.of_forall fun n => _ ⟩;
        exact bot_le
theorem A_t_null (s : ℝ) (hs : 0 ≤ s)
    {E : Set X}
    (hE_meas : MeasurableSet[(Hs_outer (X := X) s).caratheodory] E)
    (hE_fin : (Hs_outer (X := X) s) E < ⊤)
    {t : ℝ≥0∞} (ht : 0 < t) (ht_top : t ≠ ⊤) :
    μH[s] (A_set (X := X) s E t) = 0 := by
  refine' le_antisymm _ _;
  · have h_bound : ∀ ε > 0, μH[s] (A_set s E t) ≤ ENNReal.ofReal ((5 : ℝ) ^ s) * t⁻¹ * ε := by
      intro ε ε_pos
      obtain ⟨K, hK_closed, hK_sub, hK_fin⟩ : ∃ K : Set X, IsClosed K ∧ K ⊆ E ∧ (Hs_outer s) (E \ K) < ε := by
        exact approx_by_closed_inside hs hE_meas hE_fin ε_pos
      refine' hausdorffMeasure_le_of_scale_covers hs _ _;
      intro k
      obtain ⟨T, hT_countable, r, hT_cover, hT_radius, hT_gauge⟩ := vitali_cover_at_scale s hs hE_meas ht ht_top hK_closed hK_sub k
      use T, hT_countable, r
      exact ⟨hT_cover, hT_radius, by
        exact hT_gauge.trans (mul_le_mul_right hK_fin.le _)⟩;
    have h_zero : Filter.Tendsto (fun ε : ℝ≥0∞ => ENNReal.ofReal ((5 : ℝ) ^ s) * t⁻¹ * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hconst : ENNReal.ofReal ((5 : ℝ) ^ s) * t⁻¹ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr ht.ne')
      have hid : Tendsto (fun ε : ℝ≥0∞ => ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        Filter.tendsto_id.mono_left inf_le_left
      simpa using ENNReal.Tendsto.const_mul hid (Or.inr hconst)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds h_zero ( Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h_bound ε hε );
  · exact bot_le
end

-- FormalizingGMT.Densities.HausdorffUpperDensityOutside
section
open MeasureTheory Measure Metric Set Filter ENNReal
open scoped NNReal Topology
variable {X : Type*} [MetricSpace X]
  [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem hausdorffMeasure_upperDensity_eq_zero_ae_notMem
    {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (hE_meas : MeasurableSet[(Hs_outer (X := X) s).caratheodory] E)
    (hE_fin : (Hs_outer (X := X) s) E < ⊤) :
    μH[s] {x | x ∉ E ∧
      dimensional_upper_density (Hs_restrict s E) s x ≠ 0} = 0 := by
  refine' MeasureTheory.measure_mono_null _ _;
  exact ⋃ n : ℕ, A_set s E ( 1 / ( n + 1 ) );
  · intro x hx; simp_all +decide [ A_set ] ;
    rcases ENNReal.exists_inv_nat_lt hx.2 with ⟨ n, hn ⟩;
    exact ⟨ n, lt_of_le_of_lt ( by simp ) hn ⟩;
  · refine' MeasureTheory.measure_iUnion_null fun n => A_t_null s hs hE_meas hE_fin _ _;
    · exact ENNReal.div_pos_iff.mpr ⟨ by norm_num, by norm_num ⟩;
    · simp +decide
end
/-
Local research adaptation of tdwag123/PreissFormalization
https://github.com/tdwag123/PreissFormalization
Sources preserved in refs/pr.  Not cleared for redistribution.
-/

-- Preiss.Geometry.Euclidean
section
namespace Preiss
abbrev Euclidean (n : Nat) := EuclideanSpace Real (Fin n)
end Preiss
end

-- Preiss.Density.Defs
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
def HasPositiveFiniteDensitiesAt (m : ℕ) (μ : Measure X) (x : X) : Prop :=
  0 < dimensional_lower_density μ.toOuterMeasure (m : ℝ) x ∧
    dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞
end Preiss
end

-- Preiss.Density.RadiusPower
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
end Preiss
end

-- Preiss.Tangent.Blowup
section
open MeasureTheory
namespace Preiss
variable {n : Nat}
noncomputable def dimensionalBlowup (m : ℕ) (μ : Measure (Euclidean n))
    (x : Euclidean n) (r : ℝ) : Measure (Euclidean n) :=
  (ENNReal.ofReal (r ^ m))⁻¹ • μ.map (fun y => r⁻¹ • (y - x))
end Preiss
end

-- Preiss.Tangent.Defs
section
open MeasureTheory Filter Topology
namespace Preiss
variable {n : Nat}
def IsDimensionalTangent (m : ℕ) (μ ν : Measure (Euclidean n))
    (x : Euclidean n) : Prop :=
  ν.Regular ∧ ν ≠ 0 ∧ ∃ r : ℕ → ℝ,
    (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      Measure.WeaklyConverges (fun i ↦ dimensionalBlowup m μ x (r i)) ν
end Preiss
end

-- Preiss.Analysis.MeasureSupport
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
end Preiss
end

-- Preiss.Tangent.BlowupSupport
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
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

-- Preiss.Tangent.DensityBallLaw
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.Defs
section
open MeasureTheory Metric
namespace Preiss
variable {n : Nat}
end Preiss
end

-- Preiss.Tangent.Algebra
section
open MeasureTheory
open scoped ENNReal
namespace Preiss
variable {n m : ℕ}
theorem dimensionalBlowup_smul (μ : Measure (Euclidean n)) (a : Euclidean n)
    (r : ℝ) (hr : 0 < r) (c : ℝ≥0∞) :
    dimensionalBlowup m (c • μ) a r = c • dimensionalBlowup m μ a r := by
  have hmap : Measurable (fun y : Euclidean n => r⁻¹ • (y - a)) :=
    ((continuous_id.sub continuous_const).const_smul r⁻¹).measurable
  unfold dimensionalBlowup
  rw [Measure.map_smul, smul_comm]
end Preiss
end

-- Preiss.Uniform.Scaling
section
open MeasureTheory Metric Set Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Analysis.Vague.CompactTests
section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported
namespace Preiss
variable {n : ℕ}
end Preiss
end

-- Preiss.Tangent.Continuity
section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported
namespace Preiss
variable {n m : ℕ}
end Preiss
end

-- Preiss.Tangent.Basic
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
end Preiss
end

-- Preiss.Geometry.Planes
section
namespace Preiss
abbrev Plane (m n : ℕ) := {V : Submodule ℝ (Euclidean n) // Module.finrank ℝ V = m}
end Preiss
end

-- Preiss.Geometry.FlatMeasure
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

-- Preiss.Geometry.FlatScalar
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

-- Preiss.Uniform.TangentNormalization
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Geometry.RescaledDistance
section
open Metric Set Filter Topology
namespace Preiss
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Preiss
end

-- Preiss.Analysis.MeasureHull
section
open MeasureTheory Set
open scoped ENNReal
namespace Preiss
end Preiss
end

-- Preiss.Tangent.SupportApproximation
section
open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
namespace Preiss
variable {n m : ℕ}
end Preiss
end

-- Preiss.Analysis.CountableCoordinateMetric
section
open Filter Topology
open scoped PiCountable
namespace Preiss
variable {A B : Type*}
end Preiss
end

-- Preiss.Analysis.DenseCompactTests
section
open Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {X : Type*} [TopologicalSpace X]
end Preiss
end

-- Preiss.Analysis.Vague.DeterminingTests
section
namespace Preiss
open MeasureTheory Filter Set Metric Topology
open scoped CompactlySupported
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
end Preiss
end

-- Preiss.Analysis.Vague.Metrization
section
open MeasureTheory Filter Set Metric
open scoped Topology CompactlySupported
noncomputable section
namespace Preiss
end Preiss
end
end

-- Preiss.Tangent.MetricApproximation
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Tangent.MovingCenters
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Analysis.CountableCoordinateTopology
section
namespace Preiss
variable {A : Type*}
end Preiss
end

-- Preiss.Analysis.Vague.SecondCountable
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Tangent.Recentering
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Tangent.Extraction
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

-- Preiss.Tangent.Compactness
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
end Preiss
end
end

-- Preiss.Uniform.Compactness
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.TangentExistence
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Geometry.PlaneEmbedding
section
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Analysis.ProperMeasureTransport
section
open MeasureTheory Set Filter Topology
namespace Preiss
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
end Preiss
end

-- Preiss.Uniform.Transport
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n k : ℕ}
end Preiss
end

-- Preiss.Analysis.Vague.Support
section
open MeasureTheory Filter Metric Set
open scoped Topology ENNReal
namespace Preiss
variable {n : ℕ}
end Preiss
end

-- Preiss.Analysis.Vague.Map
section
open MeasureTheory Set Filter Topology
open scoped CompactlySupported
namespace Preiss
variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
end Preiss
end

-- Preiss.Tangent.ScalingOrbit
section
open MeasureTheory Filter Set Topology
namespace Preiss
variable {n m : ℕ}
end Preiss
end

-- Preiss.Uniform.GMTAdapters
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.DimensionReduction
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.FullDimension
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Geometry.PlaneMeasure
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def flatOn (V : Plane m n) (c : ℝ≥0∞) : Measure (Euclidean n) :=
  c • ((Measure.hausdorffMeasure (m : ℝ))).restrict (V.1 : Set (Euclidean n))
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
theorem planeMeasure_ball_and_sphere (V : Plane m n) (hm : 0 < m) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : Euclidean n, x ∈ V.1 → ∀ r : ℝ, 0 < r →
      (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n)) (ball x r) =
        ENNReal.ofReal (b * r ^ m) ∧
      (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n)) (sphere x r) = 0 := by
  let μV : Measure V.1 := Measure.hausdorffMeasure (m : ℝ)
  haveI : Measure.IsAddHaarMeasure μV := by
    dsimp [μV]
    simpa only [V.property] using
      (inferInstance : Measure.IsAddHaarMeasure
        (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1))
  have hval : Measurable (fun v : V.1 ↦ (v : Euclidean n)) := continuous_subtype_val.measurable
  have hpos : 0 < μV (ball 0 1) := measure_ball_pos μV (0 : V.1) zero_lt_one
  have hfin : μV (ball 0 1) < ∞ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : V.1) 1).measure_lt_top
  refine ⟨(μV (ball 0 1)).toReal, ENNReal.toReal_pos hpos.ne' hfin.ne, ?_⟩
  intro x hx r hr
  have hball : (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))
      (ball x r) = μV (ball (⟨x, hx⟩ : V.1) r) := by
    rw [← map_hausdorffMeasure_subtype_eq_restrict V,
      Measure.map_apply hval measurableSet_ball]
    rfl
  have hsphere : (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n))
      (sphere x r) = μV (sphere (⟨x, hx⟩ : V.1) r) := by
    rw [← map_hausdorffMeasure_subtype_eq_restrict V,
      Measure.map_apply hval isClosed_sphere.measurableSet]
    rfl
  constructor
  · rw [hball, Measure.addHaar_ball_of_pos μV (⟨x, hx⟩ : V.1) hr, V.property,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne, mul_comm]
  · rw [hsphere]
    exact Measure.addHaar_sphere_of_ne_zero μV (⟨x, hx⟩ : V.1) hr.ne'
end Preiss
end
end

-- Preiss.Geometry.PlaneRegularity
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

-- Preiss.Geometry.UnitFlat
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.FlatMeasure
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.Classification
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Uniform.FlatPseudotangent
section
open MeasureTheory Metric Set Filter Topology
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Tangent.FlatFromUniform
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
end Preiss
end

-- Preiss.Geometry.Projections
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def proj (V : Plane m n) (x : Euclidean n) : Euclidean n :=
  V.1.orthogonalProjectionOnto x
def planeProjection (V : Plane m n) : Euclidean n →L[ℝ] Euclidean n :=
  V.1.starProjection
theorem infDist_submodule_eq_norm_sub_starProjection
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] (x : E) :
    infDist x (V : Set E) = ‖x - V.starProjection x‖ := by
  rw [Submodule.starProjection_minimal, infDist_eq_iInf]
  change (⨅ y : V, dist x y) = ⨅ y : V, ‖x - y‖
  simp only [dist_eq_norm]
end Preiss
end
end

-- Preiss.Geometry.PlaneTopology
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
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
theorem exists_tendsto_planeProjection_subseq (V : ℕ → Plane m n) :
    ∃ W : Plane m n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ planeProjection (V (φ i))) atTop (𝓝 (planeProjection W)) := by
  have hmem (i : ℕ) : planeProjection (V i) ∈ rankProjectionSet m n := by
    rw [← range_planeProjection]
    exact mem_range_self (V i)
  obtain ⟨P, hP, φ, hφ, ht⟩ := (isCompact_rankProjectionSet m n).tendsto_subseq hmem
  rw [← range_planeProjection] at hP
  obtain ⟨W, rfl⟩ := hP
  exact ⟨W, φ, hφ, ht⟩
end Preiss
end
end

-- Preiss.Geometry.PlaneDistance
section
open MeasureTheory Metric Set
namespace Preiss
variable {m n : ℕ}
theorem infDist_smul_plane (V : Plane m n) (z : Euclidean n) (c : ℝ) :
    infDist (c • z) (V.1 : Set (Euclidean n)) =
      ‖c‖ * infDist z (V.1 : Set (Euclidean n)) := by
  rw [infDist_submodule_eq_norm_sub_starProjection,
    infDist_submodule_eq_norm_sub_starProjection, map_smul, ← smul_sub, norm_smul]
end Preiss
end

end

section
/-
Local research adaptation of tdwag123/PreissFormalization
https://github.com/tdwag123/PreissFormalization
Sources preserved in refs/pr.  Not cleared for redistribution.
-/
/-
Copyright (c) 2026 FormalizingGMT contributors. All rights reserved.
Released under Apache 2.0 license.
https://github.com/uw-math-ai/FormalizingGMT (c14a8d07)
此处合并了有关切测度、密度与覆盖的辅助引理。
-/

-- FormalizingGMT.TangentMeasures.MatchingTangents
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
section TangentAux
variable {n : ℕ}
lemma tendsto_nhdsGT_zero_of_pos {u : ℕ → ℝ} (hpos : ∀ i, 0 < u i)
    (h0 : Tendsto u atTop (𝓝 0)) : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 (Eventually.of_forall hpos)
lemma norm_integral_cc_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (M : Measure X) (f : CompactlySupportedContinuousMap X ℝ) {K : Set X}
    (hK : tsupport f ⊆ K) (hfin : M K < ∞) :
    ‖∫ x, f x ∂M‖ ≤ ‖f.toBoundedContinuousFunction‖ * (M K).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
    (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hK h)))]
  simpa [Measure.real] using
    norm_setIntegral_le_of_norm_le_const (μ := M) (s := K) hfin
      (fun x _ ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x)
lemma weaklyConverges_of_tendsto_integral_sub
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {F G : ℕ → Measure X} {ν : Measure X}
    (h : Measure.WeaklyConverges F ν)
    (hd : ∀ f : CompactlySupportedContinuousMap X ℝ,
      Tendsto (fun i ↦ (∫ x, f x ∂G i) - ∫ x, f x ∂F i) atTop (𝓝 0)) :
    Measure.WeaklyConverges G ν := by
  intro f
  simpa using (hd f).add (h f)
lemma eventually_smul_measure_closedBall_le
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)}
    {r : ℕ → ℝ} {c : ℕ → ℝ≥0∞} (hr : ∀ i, 0 < r i)
    {hseq : ∀ i, (c i • μ.map (blowUpMap a (r i))).Regular} {hν : ν.Regular}
    (hconv : Measure.WeaklyConverges (fun i ↦ c i • μ.map (blowUpMap a (r i))) ν)
    (S : ℝ) :
    ∀ᶠ i in atTop, c i * μ (closedBall a (r i * S)) ≤ ν (closedBall 0 S) + 1 := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have h1 := hb.1 (closedBall 0 S) (isCompact_closedBall _ _)
  have heq : ∀ i, (c i • μ.map (blowUpMap a (r i))) (closedBall 0 S)
      = c i * μ (closedBall a (r i * S)) := by
    intro i
    rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ a (hr i)]
  have hfin : ν (closedBall 0 S) ≠ ∞ := (regular_measure_closedBall_lt_top hν 0 S).ne
  have hlt : limsup (fun i ↦ c i * μ (closedBall a (r i * S))) atTop
      < ν (closedBall 0 S) + 1 := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hfin one_ne_zero)
    simpa only [heq] using h1
  exact (eventually_lt_of_limsup_lt hlt).mono fun i hi ↦ hi.le
lemma tendsto_mul_measure_diff_zero
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ.Regular)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ μ.support)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hdens : Tendsto (fun s : ℝ ↦ μ (ball a s \ B) / μ (ball a s)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0))
    {c : ℕ → ℝ≥0∞} {t : ℝ} (ht : 0 < t) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hbd : ∀ᶠ i in atTop, c i * μ (closedBall a (2 * (r i * t))) ≤ M) :
    Tendsto (fun i ↦ c i * μ (closedBall a (r i * t) \ B)) atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun i ↦ 2 * (r i * t) with hs
  have hspos : ∀ i, 0 < s i := fun i ↦ by
    have := mul_pos (hr i) ht
    simp only [hs]
    linarith
  have hs0 : Tendsto s atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsGT_zero_of_pos hspos ?_
    have : Tendsto (fun i ↦ 2 * (r i * t)) atTop (𝓝 (2 * (0 * t))) :=
      (hr0.mul_const t).const_mul 2
    simpa using this
  have heps : Tendsto (fun i ↦ μ (ball a (s i) \ B) / μ (ball a (s i))) atTop (𝓝 0) :=
    hdens.comp hs0
  have hlim : Tendsto (fun i ↦ (μ (ball a (s i) \ B) / μ (ball a (s i))) * M)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const heps (Or.inr hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hbd] with i hi
  have hpos : μ (ball a (s i)) ≠ 0 := (measure_ball_pos_of_mem_support ha (hspos i)).ne'
  have hfin : μ (ball a (s i)) ≠ ∞ := (regular_measure_ball_lt_top hμ a (s i)).ne
  have hsub : closedBall a (r i * t) \ B ⊆ ball a (s i) \ B := by
    refine sdiff_subset_sdiff_left (closedBall_subset_ball ?_)
    have := mul_pos (hr i) ht
    simp only [hs]
    linarith
  calc c i * μ (closedBall a (r i * t) \ B) ≤ c i * μ (ball a (s i) \ B) := by gcongr
    _ = (μ (ball a (s i) \ B) / μ (ball a (s i))) * (c i * μ (ball a (s i))) := by
        rw [show (μ (ball a (s i) \ B) / μ (ball a (s i))) * (c i * μ (ball a (s i)))
            = c i * (μ (ball a (s i) \ B) / μ (ball a (s i)) * μ (ball a (s i))) from by
              ring,
          ENNReal.div_mul_cancel hpos hfin]
    _ ≤ (μ (ball a (s i) \ B) / μ (ball a (s i))) * M := by
        gcongr
        exact le_trans (by gcongr; exact ball_subset_closedBall) hi
lemma eventually_measure_ball_le_two_mul_inter
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ.Regular)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ μ.support)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (hdens : Tendsto (fun s : ℝ ↦ μ (ball a s \ B) / μ (ball a s)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), μ (ball a s) ≤ 2 * μ (ball a s ∩ B) := by
  have hhalf : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), μ (ball a s \ B) / μ (ball a s) < 1 / 2 :=
    hdens (Iio_mem_nhds hhalf)
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hspos'
  have hspos : 0 < s := hspos'
  have hy0 : μ (ball a s) ≠ 0 := (measure_ball_pos_of_mem_support ha hspos).ne'
  have hytop : μ (ball a s) ≠ ∞ := (regular_measure_ball_lt_top hμ a s).ne
  have hsplit : μ (ball a s) = μ (ball a s ∩ B) + μ (ball a s \ B) := by
    exact (measure_inter_add_sdiff (μ := μ) (ball a s) hB).symm
  have hx : μ (ball a s \ B) < μ (ball a s) / 2 := by
    rw [ENNReal.div_lt_iff (Or.inl hy0) (Or.inl hytop)] at hs
    have heq : (1 : ℝ≥0∞) / 2 * μ (ball a s) = μ (ball a s) / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
    rwa [heq] at hs
  have hhalffin : μ (ball a s) / 2 ≠ ∞ := by simp [ENNReal.div_eq_top, hytop]
  have hkey : μ (ball a s) / 2 ≤ μ (ball a s ∩ B) := by
    have h1 : μ (ball a s) / 2 + μ (ball a s) / 2
        ≤ μ (ball a s ∩ B) + μ (ball a s) / 2 := by
      rw [ENNReal.add_halves]
      calc μ (ball a s) = μ (ball a s ∩ B) + μ (ball a s \ B) := hsplit
        _ ≤ μ (ball a s ∩ B) + μ (ball a s) / 2 := add_le_add le_rfl hx.le
    exact (ENNReal.add_le_add_iff_right hhalffin).mp h1
  calc μ (ball a s) = μ (ball a s) / 2 + μ (ball a s) / 2 := (ENNReal.add_halves _).symm
    _ ≤ μ (ball a s ∩ B) + μ (ball a s ∩ B) := add_le_add hkey hkey
    _ = 2 * μ (ball a s ∩ B) := (two_mul _).symm
lemma tendsto_integral_sub_restrict
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B)
    (a : EuclideanSpace ℝ (Fin n)) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) {c : ℕ → ℝ≥0∞}
    (hcfin : ∀ i, c i ≠ ∞)
    (hF : ∀ i, (c i • μ.map (blowUpMap a (r i))).Regular)
    (hdiff : ∀ t : ℝ, 0 < t →
      Tendsto (fun i ↦ c i * μ (closedBall a (r i * t) \ B)) atTop (𝓝 0))
    (f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    Tendsto (fun i ↦
        (∫ x, f x ∂(c i • (μ.restrict B).map (blowUpMap a (r i))))
          - ∫ x, f x ∂(c i • μ.map (blowUpMap a (r i)))) atTop (𝓝 0) := by
  obtain ⟨t, ht, htsup⟩ : ∃ t : ℝ, 0 < t ∧ tsupport f ⊆ closedBall 0 t := by
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
    exact ⟨max 1 R, lt_of_lt_of_le one_pos (le_max_left _ _),
      hR.trans (closedBall_subset_closedBall (le_max_right _ _))⟩
  have key : ∀ i, ‖(∫ x, f x ∂(c i • (μ.restrict B).map (blowUpMap a (r i))))
          - ∫ x, f x ∂(c i • μ.map (blowUpMap a (r i)))‖
      ≤ ‖f.toBoundedContinuousFunction‖ * (c i * μ (closedBall a (r i * t) \ B)).toReal := by
    intro i
    have hmeas : Measurable (blowUpMap a (r i)) := measurable_blowUpMap a (r i)
    set D : Measure (EuclideanSpace ℝ (Fin n)) :=
      c i • (μ.restrict Bᶜ).map (blowUpMap a (r i)) with hD
    have hdec : c i • μ.map (blowUpMap a (r i))
        = c i • (μ.restrict B).map (blowUpMap a (r i)) + D := by
      rw [hD, ← smul_add, ← Measure.map_add _ _ hmeas,
        Measure.restrict_add_restrict_compl hB]
    have _ : (c i • μ.map (blowUpMap a (r i))).Regular := hF i
    have hintF : Integrable f (c i • μ.map (blowUpMap a (r i))) :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hleG : c i • (μ.restrict B).map (blowUpMap a (r i))
        ≤ c i • μ.map (blowUpMap a (r i)) := by
      rw [hdec]
      exact Measure.le_add_right le_rfl
    have hleD : D ≤ c i • μ.map (blowUpMap a (r i)) := by
      rw [hdec]
      exact Measure.le_add_left le_rfl
    have hintG := hintF.mono_measure hleG
    have hintD := hintF.mono_measure hleD
    have hsplit : (∫ x, f x ∂(c i • μ.map (blowUpMap a (r i))))
        = (∫ x, f x ∂(c i • (μ.restrict B).map (blowUpMap a (r i))))
          + ∫ x, f x ∂D := by
      rw [hdec, integral_add_measure hintG hintD]
    have hDK : D (closedBall 0 t) = c i * μ (closedBall a (r i * t) \ B) := by
      rw [hD, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hmeas measurableSet_closedBall,
        blowUpMap_preimage_closedBall a (hr i), Measure.restrict_apply measurableSet_closedBall,
        ← Set.sdiff_eq]
    have hDfin : D (closedBall 0 t) < ∞ := by
      rw [hDK]
      exact ENNReal.mul_lt_top (hcfin i).lt_top
        (lt_of_le_of_lt (measure_mono sdiff_subset) (regular_measure_closedBall_lt_top hμ a _))
    rw [hsplit]
    have hbound : ‖-∫ x, f x ∂D‖
        ≤ ‖f.toBoundedContinuousFunction‖ * (D (closedBall 0 t)).toReal := by
      rw [norm_neg]
      exact norm_integral_cc_le D f htsup hDfin
    rw [hDK] at hbound
    simpa using hbound
  refine squeeze_zero_norm key ?_
  have h0 : Tendsto (fun i ↦ (c i * μ (closedBall a (r i * t) \ B)).toReal)
      atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp (hdiff t ht)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using this
  simpa using h0.const_mul ‖f.toBoundedContinuousFunction‖
end TangentAux
theorem isTangentMeasure_restrict_iff
    {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (B : Set (EuclideanSpace ℝ (Fin n))) (hB : MeasurableSet B)
    (hμB : (μ.restrict B).Regular) (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support)
    (hdens : Tendsto (fun r : ℝ ↦ μ (ball a r \ B) / μ (ball a r))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsTangentMeasure μ ν a ↔ IsTangentMeasure (μ.restrict B) ν a := by
  constructor
  · rintro ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0, hconv⟩
    have hseq : ∀ i, (c i • μ.map (blowUpMap a (r i))).Regular := fun i ↦
      regular_smul_map_blowUp hμ a (hr i).ne' (hcfin i)
    have hdiff : ∀ t : ℝ, 0 < t →
        Tendsto (fun i ↦ c i * μ (closedBall a (r i * t) \ B)) atTop (𝓝 0) := by
      intro t ht
      have hbd := eventually_smul_measure_closedBall_le (hseq := hseq) (hν := hν) hr hconv (2 * t)
      refine tendsto_mul_measure_diff_zero hμ ha hdens hr hr0 ht
        (M := ν (closedBall 0 (2 * t)) + 1)
        (by simp [ENNReal.add_eq_top, (regular_measure_closedBall_lt_top hν 0 (2 * t)).ne]) ?_
      filter_upwards [hbd] with i hi
      have hrw : r i * (2 * t) = 2 * (r i * t) := by ring
      rwa [hrw] at hi
    exact ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0,
      weaklyConverges_of_tendsto_integral_sub hconv
        (tendsto_integral_sub_restrict μ hμ hB a hr hcfin hseq hdiff)⟩
  · rintro ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0, hconvB⟩
    have hseq : ∀ i, (c i • μ.map (blowUpMap a (r i))).Regular := fun i ↦
      regular_smul_map_blowUp hμ a (hr i).ne' (hcfin i)
    have hseqB : ∀ i, (c i • (μ.restrict B).map (blowUpMap a (r i))).Regular := fun i ↦
      regular_smul_map_blowUp hμB a (hr i).ne' (hcfin i)
    have hdiff : ∀ t : ℝ, 0 < t →
        Tendsto (fun i ↦ c i * μ (closedBall a (r i * t) \ B)) atTop (𝓝 0) := by
      intro t ht
      have hbd := eventually_smul_measure_closedBall_le (hseq := hseqB) (hν := hν)
        hr hconvB (4 * t)
      have hballs : ∀ᶠ i in atTop,
          μ (ball a (4 * (r i * t))) ≤ 2 * μ (ball a (4 * (r i * t)) ∩ B) := by
        have hu : Tendsto (fun i ↦ 4 * (r i * t)) atTop (𝓝[>] (0 : ℝ)) := by
          refine tendsto_nhdsGT_zero_of_pos
            (fun i ↦ by have := mul_pos (hr i) ht; linarith) ?_
          have h4 : Tendsto (fun i ↦ 4 * (r i * t)) atTop (𝓝 (4 * (0 * t))) :=
            (hr0.mul_const t).const_mul 4
          simpa using h4
        exact hu.eventually (eventually_measure_ball_le_two_mul_inter hμ ha hB hdens)
      refine tendsto_mul_measure_diff_zero hμ ha hdens hr hr0 ht
        (M := 2 * (ν (closedBall 0 (4 * t)) + 1))
        (by simp [ENNReal.mul_eq_top, ENNReal.add_eq_top,
          (regular_measure_closedBall_lt_top hν 0 (4 * t)).ne]) ?_
      filter_upwards [hbd, hballs] with i h1 h2
      have hrt : 0 < r i * t := mul_pos (hr i) ht
      calc c i * μ (closedBall a (2 * (r i * t)))
          ≤ c i * μ (ball a (4 * (r i * t))) := by
            gcongr
            exact closedBall_subset_ball (by linarith)
        _ ≤ c i * (2 * μ (ball a (4 * (r i * t)) ∩ B)) := by gcongr
        _ = 2 * (c i * μ (ball a (4 * (r i * t)) ∩ B)) := by ring
        _ ≤ 2 * (c i * (μ.restrict B) (closedBall a (r i * (4 * t)))) := by
            have hres : μ (ball a (4 * (r i * t)) ∩ B)
                ≤ (μ.restrict B) (closedBall a (r i * (4 * t))) := by
              rw [Measure.restrict_apply measurableSet_closedBall]
              exact measure_mono (inter_subset_inter_left B
                (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
            gcongr
        _ ≤ 2 * (ν (closedBall 0 (4 * t)) + 1) := by gcongr
    have hkey := tendsto_integral_sub_restrict μ hμ hB a hr hcfin hseq hdiff
    exact ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0,
      weaklyConverges_of_tendsto_integral_sub hconvB (fun f ↦ by simpa using (hkey f).neg)⟩
section DensityAux
variable {n : ℕ}
lemma measure_ext_of_bounded {m₁ m₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B → Bornology.IsBounded B →
      m₁ B = m₂ B) : m₁ = m₂ := by
  ext B hB
  have hcover : B = ⋃ k : ℕ, B ∩ closedBall 0 k := by
    ext y
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_ge (dist y 0)
      exact ⟨k, hy, hk⟩
    · rintro ⟨k, hy, -⟩
      exact hy
  have hdir : Directed (· ⊆ ·)
      (fun k : ℕ ↦ B ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) k) := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩ <;>
      exact inter_subset_inter_right _ (closedBall_subset_closedBall (by
        simp only [Nat.cast_le]
        omega))
  rw [hcover, hdir.measure_iUnion, hdir.measure_iUnion]
  exact iSup_congr fun k ↦ h _ (hB.inter measurableSet_closedBall)
    (Metric.isBounded_closedBall.subset inter_subset_right)
lemma measure_eq_withDensity
    (μ L : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_loc : LocallyIntegrable φ μ)
    (hL_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      L B = ENNReal.ofReal (∫ x in B, φ x ∂μ)) :
    L = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)) := by
  refine measure_ext_of_bounded fun B hB hBb ↦ ?_
  obtain ⟨R, hR⟩ := hBb.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hint : IntegrableOn φ B μ :=
    (hφ_loc.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set hR
  rw [hL_eq B hB, withDensity_apply _ hB,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hφ_nonneg)]
lemma ae_tendsto_setAverage_norm_sub (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : μ.Regular) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_loc : LocallyIntegrable φ μ) :
    ∀ᵐ a ∂μ, Tendsto (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let _ : μ.Regular := hμ
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hφ_loc] with a ha
  exact ha.comp (Besicovitch.tendsto_filterAt μ a)
lemma integral_blowUp_smul (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) (c : ℝ≥0∞)
    (f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    (∫ x, f x ∂(c • μ.map (blowUpMap a r)))
      = c.toReal * ∫ x, f (blowUpMap a r x) ∂μ := by
  have hmeas : Measurable (blowUpMap a r) := measurable_blowUpMap a r
  rw [integral_smul_measure,
    integral_map (f := fun y ↦ f y) hmeas.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), smul_eq_mul]
lemma integral_withDensity_real (m : Measure (EuclideanSpace ℝ (Fin n)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, g x ∂(m.withDensity fun x ↦ ENNReal.ofReal (φ x)) = ∫ x, φ x * g x ∂m := by
  rw [integral_withDensity_eq_integral_toReal_smul hφ_meas.ennreal_ofReal
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hφ_nonneg _), smul_eq_mul]
lemma norm_integral_blowUp_density_sub_le
    (μ L : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_loc : LocallyIntegrable φ μ)
    (hLm : L = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (a : EuclideanSpace ℝ (Fin n)) (hφa : 0 < φ a) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞}
    (f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ) {t : ℝ}
    (htsup : tsupport f ⊆ closedBall 0 t) :
    ‖(∫ x, f x ∂((c / ENNReal.ofReal (φ a)) • L.map (blowUpMap a r)))
        - ∫ x, f x ∂(c • μ.map (blowUpMap a r))‖
      ≤ (c.toReal / φ a) * ‖f.toBoundedContinuousFunction‖
          * ∫ y in closedBall a (r * t), ‖φ y - φ a‖ ∂μ := by
  set T := blowUpMap a r with hT
  set C := ‖f.toBoundedContinuousFunction‖ with hC
  set K := closedBall a (r * t) with hK
  have hCnn : (0 : ℝ) ≤ C := norm_nonneg _
  have hfbd : ∀ x, ‖f x‖ ≤ C := fun x ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x
  have hTcont : Continuous T := continuous_blowUpMap a r
  have hpre : T ⁻¹' (closedBall 0 t) = K := blowUpMap_preimage_closedBall a hr t
  have hzero : ∀ x, x ∉ K → f (T x) = 0 := by
    intro x hx
    refine image_eq_zero_of_notMem_tsupport fun h ↦ hx ?_
    rw [← hpre]
    exact mem_preimage.2 (htsup h)
  let _ : μ.Regular := hμ
  have hKcompact : IsCompact K := isCompact_closedBall _ _
  have hmfin : μ K < ∞ := hKcompact.measure_lt_top
  have hφB : IntegrableOn φ K μ := hφ_loc.integrableOn_isCompact hKcompact
  have hg1 : Integrable (fun x ↦ f (T x)) μ := by
    refine Continuous.integrable_of_hasCompactSupport (f.continuous.comp hTcont) ?_
    exact HasCompactSupport.intro hKcompact hzero
  have hg2 : Integrable (fun x ↦ φ x * f (T x)) μ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (s := K) (hφB.mul_bdd ?_ (Eventually.of_forall fun x ↦ hfbd (T x))) ?_
    · exact (f.continuous.comp hTcont).aestronglyMeasurable
    · intro x hx
      simp [hzero x hx]
  have hg3 : Integrable (fun x ↦ (φ x - φ a) * f (T x)) μ := by
    have : (fun x ↦ (φ x - φ a) * f (T x))
        = fun x ↦ φ x * f (T x) - φ a * f (T x) := by
      ext x
      ring
    rw [this]
    exact hg2.sub (hg1.const_mul (φ a))
  rw [integral_blowUp_smul μ a r c f,
    integral_blowUp_smul L a r (c / ENNReal.ofReal (φ a)) f, hLm,
    integral_withDensity_real μ hφ_meas hφ_nonneg,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hφa.le]
  have hsplit : c.toReal / φ a * (∫ x, φ x * f (T x) ∂μ)
      - c.toReal * ∫ x, f (T x) ∂μ
      = (c.toReal / φ a) * ∫ x, (φ x - φ a) * f (T x) ∂μ := by
    have hcongr : (fun x ↦ (φ x - φ a) * f (T x))
        = fun x ↦ φ x * f (T x) - φ a * f (T x) := by
      ext x
      ring
    rw [hcongr, integral_sub hg2 (hg1.const_mul (φ a)), integral_const_mul]
    field_simp
  rw [hsplit, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ c.toReal / φ a), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ x, (φ x - φ a) * f (T x) ∂μ‖
        ≤ ∫ x, ‖(φ x - φ a) * f (T x)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x in K, ‖(φ x - φ a) * f (T x)‖ ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
        intro x hx
        simp [hzero x hx]
    _ ≤ ∫ x in K, C * ‖φ x - φ a‖ ∂μ := by
        refine integral_mono ?_ ?_ ?_
        · exact hg3.norm.integrableOn
        · exact ((hφB.sub (integrableOn_const hmfin.ne)).norm.const_mul C)
        · intro x
          change ‖(φ x - φ a) * f (T x)‖ ≤ C * ‖φ x - φ a‖
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hfbd (T x)) (norm_nonneg _)
    _ = C * ∫ x in K, ‖φ x - φ a‖ ∂μ := integral_const_mul _ _
lemma tendsto_mul_setIntegral_norm_sub_zero
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hleb : Tendsto (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t)
    {c : ℕ → ℝ≥0∞} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hbdd : ∀ᶠ i in atTop, c i * μ (closedBall a (r i * t)) ≤ M) :
    Tendsto (fun i ↦ (c i).toReal * ∫ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ)
      atTop (𝓝 0) := by
  let _ : μ.Regular := hμ
  have hs : Tendsto (fun i ↦ r i * t) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsGT_zero_of_pos (fun i ↦ mul_pos (hr i) ht) (by simpa using hr0.mul_const t)
  have heps : Tendsto (fun i ↦ ⨍ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ)
      atTop (𝓝 0) := hleb.comp hs
  have hlim : Tendsto
      (fun i ↦ M.toReal * ⨍ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ)
      atTop (𝓝 0) := by
    simpa using heps.const_mul M.toReal
  refine squeeze_zero' (Eventually.of_forall fun i ↦ ?_) ?_ hlim
  · exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun y ↦ norm_nonneg _)
  filter_upwards [hbdd] with i hi
  have hmpos : 0 < μ (closedBall a (r i * t)) :=
    lt_of_lt_of_le (measure_ball_pos_of_mem_support ha (mul_pos (hr i) ht))
      (measure_mono ball_subset_closedBall)
  have hmfin : μ (closedBall a (r i * t)) < ∞ := (isCompact_closedBall _ _).measure_lt_top
  have hmreal : (μ (closedBall a (r i * t))).toReal ≠ 0 := by
    simp [ENNReal.toReal_eq_zero_iff, hmpos.ne', hmfin.ne]
  have hint : (∫ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ)
      = (μ (closedBall a (r i * t))).toReal
        * ⨍ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, measureReal_def,
      mul_inv_cancel₀ hmreal, one_mul]
  have hle : (c i * μ (closedBall a (r i * t))).toReal ≤ M.toReal :=
    ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hM hi) hM |>.2 hi
  calc (c i).toReal * ∫ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ
      = (c i * μ (closedBall a (r i * t))).toReal
        * ⨍ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ := by
        rw [hint, ENNReal.toReal_mul, mul_assoc]
    _ ≤ M.toReal * ⨍ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ := by
        refine mul_le_mul_of_nonneg_right hle ?_
        rw [setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (integral_nonneg fun y ↦ norm_nonneg _)
lemma eventually_ofReal_mul_measure_closedBall_le
    (μ L : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_loc : LocallyIntegrable φ μ)
    (hL_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      L B = ENNReal.ofReal (∫ x in B, φ x ∂μ))
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support) (hφa : 0 < φ a)
    (hleb : Tendsto (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (φ a / 2) * μ (closedBall a s) ≤ L (closedBall a s) := by
  let _ : μ.Regular := hμ
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ < φ a / 2 :=
    hleb (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hspos'
  have hspos : 0 < s := hspos'
  have hmfin : μ (closedBall a s) < ∞ := (isCompact_closedBall _ _).measure_lt_top
  have hmpos : 0 < μ (closedBall a s) :=
    lt_of_lt_of_le (measure_ball_pos_of_mem_support ha hspos)
      (measure_mono ball_subset_closedBall)
  have hmreal : (0 : ℝ) < (μ (closedBall a s)).toReal := by
    simpa [ENNReal.toReal_pos_iff] using ⟨hmpos, hmfin⟩
  have hint : IntegrableOn φ (closedBall a s) μ :=
    hφ_loc.integrableOn_isCompact (isCompact_closedBall _ _)
  have hI : (∫ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      = (μ (closedBall a s)).toReal * ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, measureReal_def,
      mul_inv_cancel₀ hmreal.ne', one_mul]
  have hIle : (∫ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      ≤ (φ a / 2) * (μ (closedBall a s)).toReal := by
    rw [hI, mul_comm]
    exact mul_le_mul_of_nonneg_right hs.le hmreal.le
  have hlow : (φ a / 2) * (μ (closedBall a s)).toReal
      ≤ ∫ y in closedBall a s, φ y ∂μ := by
    have hconst : (∫ _y in closedBall a s, φ a ∂μ)
        = (μ (closedBall a s)).toReal * φ a := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]
    have h1 : (∫ y in closedBall a s, (φ y - φ a) ∂μ)
        = (∫ y in closedBall a s, φ y ∂μ) - (μ (closedBall a s)).toReal * φ a := by
      rw [integral_sub hint (integrableOn_const hmfin.ne), hconst]
    have h2 : |∫ y in closedBall a s, (φ y - φ a) ∂μ|
        ≤ ∫ y in closedBall a s, ‖φ y - φ a‖ ∂μ := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ.restrict (closedBall a s))
          (f := fun y ↦ φ y - φ a)
    have h3 := (abs_le.mp (h2.trans hIle)).1
    have harith : (μ (closedBall a s)).toReal * φ a
        - (φ a / 2) * (μ (closedBall a s)).toReal
        = (φ a / 2) * (μ (closedBall a s)).toReal := by ring
    linarith [h1, h3, harith]
  rw [hL_eq _ measurableSet_closedBall]
  calc ENNReal.ofReal (φ a / 2) * μ (closedBall a s)
      = ENNReal.ofReal ((φ a / 2) * (μ (closedBall a s)).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hmfin.ne]
    _ ≤ ENNReal.ofReal (∫ y in closedBall a s, φ y ∂μ) := ENNReal.ofReal_le_ofReal hlow
lemma tendsto_integral_sub_density
    (μ L : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_loc : LocallyIntegrable φ μ)
    (hLm : L = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (a : EuclideanSpace ℝ (Fin n)) (hφa : 0 < φ a) (ha : a ∈ μ.support)
    (hleb : Tendsto (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) {c : ℕ → ℝ≥0∞}
    (hbdd : ∀ t : ℝ, 0 < t → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
      ∀ᶠ i in atTop, c i * μ (closedBall a (r i * t)) ≤ M)
    (f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    Tendsto (fun i ↦
        (∫ x, f x ∂((c i / ENNReal.ofReal (φ a)) • L.map (blowUpMap a (r i))))
          - ∫ x, f x ∂(c i • μ.map (blowUpMap a (r i)))) atTop (𝓝 0) := by
  set C := ‖f.toBoundedContinuousFunction‖ with hC
  obtain ⟨t, ht, htsup⟩ : ∃ t : ℝ, 0 < t ∧ tsupport f ⊆ closedBall 0 t := by
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
    exact ⟨max 1 R, lt_of_lt_of_le one_pos (le_max_left _ _),
      hR.trans (closedBall_subset_closedBall (le_max_right _ _))⟩
  obtain ⟨M, hM, hbd⟩ := hbdd t ht
  have hlim := tendsto_mul_setIntegral_norm_sub_zero μ hμ a ha φ hleb hr hr0 ht hM hbd
  refine squeeze_zero_norm (fun i ↦ ?_) (by simpa using hlim.const_mul (C / φ a))
  calc ‖(∫ x, f x ∂((c i / ENNReal.ofReal (φ a)) • L.map (blowUpMap a (r i))))
        - ∫ x, f x ∂(c i • μ.map (blowUpMap a (r i)))‖
      ≤ ((c i).toReal / φ a) * C
          * ∫ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ :=
        norm_integral_blowUp_density_sub_le μ L hμ φ hφ_meas hφ_nonneg hφ_loc
          hLm a hφa (hr i) f htsup
    _ = C / φ a * ((c i).toReal
        * ∫ y in closedBall a (r i * t), ‖φ y - φ a‖ ∂μ) := by ring
lemma isTangentMeasure_iff_of_lebesgue_point
    (μ L : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular) (hL : L.Regular)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_meas : Measurable φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_loc : LocallyIntegrable φ μ)
    (hL_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      L B = ENNReal.ofReal (∫ x in B, φ x ∂μ))
    (hLm : L = μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
    (a : EuclideanSpace ℝ (Fin n)) (hφa : 0 < φ a) (ha : a ∈ μ.support)
    (hleb : Tendsto (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖φ y - φ a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsTangentMeasure μ ν a ↔ IsTangentMeasure L ν a := by
  have hofR0 : ENNReal.ofReal (φ a) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, hφa]
  have hofRtop : ENNReal.ofReal (φ a) ≠ ∞ := ENNReal.ofReal_ne_top
  have hhalf0 : ENNReal.ofReal (φ a / 2) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, hφa]
  constructor
  · rintro ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0, hconv⟩
    have hseq : ∀ i, (c i • μ.map (blowUpMap a (r i))).Regular := fun i ↦
      regular_smul_map_blowUp hμ a (hr i).ne' (hcfin i)
    have hcfin' : ∀ i, c i / ENNReal.ofReal (φ a) ≠ ∞ :=
      fun i ↦ (ENNReal.div_lt_top (hcfin i) hofR0).ne
    refine ⟨hν, hν0, r, fun i ↦ c i / ENNReal.ofReal (φ a), hr,
      fun i ↦ ENNReal.div_pos (hcpos i).ne' hofRtop, hcfin', hr0, ?_⟩
    refine weaklyConverges_of_tendsto_integral_sub hconv fun f ↦ ?_
    refine tendsto_integral_sub_density μ L hμ φ hφ_meas hφ_nonneg hφ_loc hLm
      a hφa ha hleb hr hr0 ?_ f
    intro t ht
    exact ⟨ν (closedBall 0 t) + 1,
      by simp [ENNReal.add_eq_top, (regular_measure_closedBall_lt_top hν 0 t).ne],
      eventually_smul_measure_closedBall_le (hseq := hseq) (hν := hν) hr hconv t⟩
  · rintro ⟨hν, hν0, r, cL, hr, hcpos, hcfin, hr0, hconvL⟩
    set c : ℕ → ℝ≥0∞ := fun i ↦ cL i * ENNReal.ofReal (φ a) with hc
    have hcancel : ∀ i, c i / ENNReal.ofReal (φ a) = cL i := fun i ↦
      ENNReal.mul_div_cancel_right hofR0 hofRtop
    have hcpos' : ∀ i, 0 < c i := fun i ↦ ENNReal.mul_pos (hcpos i).ne' hofR0
    have hcfin' : ∀ i, c i ≠ ∞ := fun i ↦ ENNReal.mul_ne_top (hcfin i) hofRtop
    have hseqL : ∀ i, (cL i • L.map (blowUpMap a (r i))).Regular := fun i ↦
      regular_smul_map_blowUp hL a (hr i).ne' (hcfin i)
    have hconvL' : Measure.WeaklyConverges
        (fun i ↦ (c i / ENNReal.ofReal (φ a)) • L.map (blowUpMap a (r i))) ν :=
      Measure.WeaklyConverges.congr_seq (fun i ↦ by rw [hcancel i]) hconvL
    have hbdd : ∀ t : ℝ, 0 < t → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        ∀ᶠ i in atTop, c i * μ (closedBall a (r i * t)) ≤ M := by
      intro t ht
      have hb0 := eventually_smul_measure_closedBall_le (hseq := hseqL) (hν := hν)
        hr hconvL t
      have hb1 : ∀ᶠ i in atTop, ENNReal.ofReal (φ a / 2) * μ (closedBall a (r i * t))
          ≤ L (closedBall a (r i * t)) := by
        have hu : Tendsto (fun i ↦ r i * t) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsGT_zero_of_pos (fun i ↦ mul_pos (hr i) ht)
            (by simpa using hr0.mul_const t)
        exact hu.eventually
          (eventually_ofReal_mul_measure_closedBall_le μ L hμ φ hφ_loc hL_eq
            a ha hφa hleb)
      refine ⟨ENNReal.ofReal (φ a)
        * ((ν (closedBall 0 t) + 1) / ENNReal.ofReal (φ a / 2)), ?_, ?_⟩
      · refine ENNReal.mul_ne_top hofRtop ?_
        exact (ENNReal.div_lt_top
          (by simp [ENNReal.add_eq_top, (regular_measure_closedBall_lt_top hν 0 t).ne])
          hhalf0).ne
      · filter_upwards [hb0, hb1] with i h0 h1
        have hstep : cL i * μ (closedBall a (r i * t))
            ≤ (ν (closedBall 0 t) + 1) / ENNReal.ofReal (φ a / 2) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hhalf0) (Or.inl ENNReal.ofReal_ne_top)]
          calc cL i * μ (closedBall a (r i * t)) * ENNReal.ofReal (φ a / 2)
              = cL i * (ENNReal.ofReal (φ a / 2) * μ (closedBall a (r i * t))) := by ring
            _ ≤ cL i * L (closedBall a (r i * t)) := by gcongr
            _ ≤ ν (closedBall 0 t) + 1 := h0
        calc c i * μ (closedBall a (r i * t))
            = ENNReal.ofReal (φ a) * (cL i * μ (closedBall a (r i * t))) := by
                rw [hc]
                ring
          _ ≤ ENNReal.ofReal (φ a)
              * ((ν (closedBall 0 t) + 1) / ENNReal.ofReal (φ a / 2)) := by gcongr
    have hkey := tendsto_integral_sub_density μ L hμ φ hφ_meas hφ_nonneg hφ_loc
      hLm a hφa ha hleb hr hr0 hbdd
    exact ⟨hν, hν0, r, c, hr, hcpos', hcfin', hr0,
      weaklyConverges_of_tendsto_integral_sub hconvL' (fun f ↦ by simpa using (hkey f).neg)⟩
end DensityAux
theorem isTangentMeasure_iff_ae_of_density
    {n : ℕ} (μ «λ» : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : μ.Regular) («hλ» : «λ».Regular) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hφ_loc : LocallyIntegrable φ μ)
    («hλ_eq» : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      «λ» B = ENNReal.ofReal (∫ x in B, φ x ∂μ)) :
    ∀ᵐ a ∂«λ», ∀ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsTangentMeasure μ ν a ↔ IsTangentMeasure «λ» ν a := by
  set g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ max (hφ_loc.aestronglyMeasurable.mk φ x) 0 with hgdef
  have hg_meas : Measurable g :=
    (hφ_loc.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ le_max_right _ _
  have hgφ : φ =ᵐ[μ] g := by
    filter_upwards [hφ_loc.aestronglyMeasurable.ae_eq_mk] with x hx
    rw [hgdef]
    simp only
    rw [← hx, max_eq_left (hφ_nonneg x)]
  have hg_loc : LocallyIntegrable g μ := fun x ↦
    let ⟨s, hs, hi⟩ := hφ_loc x; ⟨s, hs, hi.congr (ae_restrict_of_ae hgφ)⟩
  have hg_eq : ∀ B : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B →
      «λ» B = ENNReal.ofReal (∫ x in B, g x ∂μ) := by
    intro B hB
    rw [«hλ_eq» B hB]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae hgφ)
  have hLm : «λ» = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    measure_eq_withDensity μ «λ» g hg_nonneg hg_loc hg_eq
  have hac : «λ» ≪ μ := by
    rw [hLm]
    exact withDensity_absolutelyContinuous _ _
  have h1 : ∀ᵐ a ∂«λ», 0 < g a := by
    rw [hLm, ae_withDensity_iff hg_meas.ennreal_ofReal]
    filter_upwards with x hx
    simpa [ENNReal.ofReal_eq_zero, not_le] using hx
  have h2 : ∀ᵐ a ∂«λ», a ∈ μ.support :=
    hac.ae_le (ae_iff.2 μ.measure_compl_support)
  have h3 : ∀ᵐ a ∂«λ», Tendsto
      (fun s : ℝ ↦ ⨍ y in closedBall a s, ‖g y - g a‖ ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hac.ae_le (ae_tendsto_setAverage_norm_sub μ hμ g hg_loc)
  filter_upwards [h1, h2, h3] with a ha1 ha2 ha3
  intro ν
  exact isTangentMeasure_iff_of_lebesgue_point μ «λ» hμ «hλ» g hg_meas hg_nonneg
    hg_loc hg_eq hLm a ha1 ha2 ha3 ν
end
end

-- FormalizingGMT.RadonMeasures.HausdorffMeasure
section
open scoped BigOperators Real Nat Pointwise
open MeasureTheory MeasureTheory.OuterMeasure Set
noncomputable def hausdorffContent
    {X : Type*} [EMetricSpace X] (s : ℝ) (δ : ENNReal) (E : Set X) : ENNReal :=
  ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ δ),
    ∑' i, ⨆ (_ : (t i).Nonempty), (Metric.ediam (t i)) ^ s
noncomputable def hausdorffContentInfty
    {X : Type*} [EMetricSpace X] (s : ℝ) (E : Set X) : ENNReal :=
  ⨅ (t : ℕ → Set X) (_ : E ⊆ ⋃ i, t i),
    ∑' i, ⨆ (_ : (t i).Nonempty), (Metric.ediam (t i)) ^ s
lemma hausdorffContent_summand_eq {X : Type*} [EMetricSpace X] {s : ℝ} (hs : 0 < s)
    (U : Set X) :
    (⨆ (_ : U.Nonempty), (Metric.ediam U) ^ s) = (Metric.ediam U) ^ s := by
  by_cases h : U.Nonempty
  · rw [iSup_pos h]
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [iSup_neg (by simp [h]), h, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hs,
      ENNReal.bot_eq_zero]
lemma hausdorffContentInfty_le_hausdorffContent {X : Type*} [EMetricSpace X]
    (s : ℝ) (δ : ENNReal) (E : Set X) :
    hausdorffContentInfty s E ≤ hausdorffContent s δ E := by
  unfold hausdorffContent hausdorffContentInfty
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun _ => ?_
  exact iInf₂_le t hcov
lemma hausdorffContent_le_hausdorffContentInfty {X : Type*} [EMetricSpace X] {s : ℝ}
    (hs : 0 ≤ s) {δ : ENNReal} {E : Set X} (hE : Metric.ediam E ≤ δ) :
    hausdorffContent s δ E ≤ hausdorffContentInfty s E := by
  unfold hausdorffContent hausdorffContentInfty
  refine le_iInf fun t => le_iInf fun hcov => ?_
  set t' : ℕ → Set X := fun i => t i ∩ E with ht'
  have hcov' : E ⊆ ⋃ i, t' i := by
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, hxi, hx⟩
  have hdiam' : ∀ i, Metric.ediam (t' i) ≤ δ := by
    intro i
    exact le_trans (Metric.ediam_mono (by simp [ht', Set.inter_subset_right])) hE
  refine le_trans (iInf₂_le t' hcov') ?_
  refine le_trans (iInf_le _ hdiam') ?_
  refine ENNReal.tsum_le_tsum fun i => ?_
  apply iSup_le
  intro hti
  have hti' : (t i).Nonempty := hti.mono (by simp [ht', Set.inter_subset_left])
  refine le_iSup_of_le hti' ?_
  exact ENNReal.rpow_le_rpow
    (Metric.ediam_mono (by simp [ht', Set.inter_subset_left])) hs
theorem hausdorffContent_eq_hausdorffContentInfty_of_ediam_le {X : Type*} [EMetricSpace X]
    {s : ℝ} (hs : 0 ≤ s) {δ : ENNReal} (_hδ : 0 < δ) {E : Set X} (hE : Metric.ediam E ≤ δ) :
    hausdorffContent s δ E = hausdorffContentInfty s E :=
  le_antisymm (hausdorffContent_le_hausdorffContentInfty hs hE)
    (hausdorffContentInfty_le_hausdorffContent s δ E)
lemma hausdorffContent_le_hausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} {δ : ENNReal} (hδ : 0 < δ) (E : Set X) :
    hausdorffContent s δ E ≤ MeasureTheory.Measure.hausdorffMeasure s E := by
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  exact le_iSup₂_of_le δ hδ le_rfl
end

-- FormalizingGMT.Covering.VariantVitali
section
open Set Metric
open scoped Topology
section VariantVitali
variable {α ι : Type*} [PseudoMetricSpace α]
lemma closedBall_subset_closedBall_five_mul
    {ca cb y : α} {ra rb : ℝ}
    (hy : y ∈ Metric.closedBall ca ra)
    (hinter : (Metric.closedBall ca ra ∩ Metric.closedBall cb rb).Nonempty)
    (hra : ra ≤ 2 * rb) :
    y ∈ Metric.closedBall cb (5 * rb) :=
  Metric.closedBall_subset_closedBall'
    (by linarith [Metric.dist_le_add_of_nonempty_closedBall_inter_closedBall hinter]) hy
lemma closedBall_subset_removed_of_fine
    (w : Finset ι) (c : ι → α) (r : ι → ℝ)
    {x : α} {a : ι} {ε : ℝ}
    (hεpos : 0 < ε)
    (hεsubset : Metric.ball x ε ⊆ (⋃ i ∈ (w : Set ι), Metric.closedBall (c i) (r i))ᶜ)
    (hca : c a = x) (hra : r a ≤ ε / 2) :
    Metric.closedBall (c a) (r a) ⊆
      (⋃ i ∈ (w : Set ι), Metric.closedBall (c i) (r i))ᶜ := by
  subst hca; exact (Metric.closedBall_subset_ball (by linarith)).trans hεsubset
lemma not_mem_finset_of_inter_nonempty_and_subset_compl
    (w : Finset ι) (c : ι → α) (r : ι → ℝ)
    {a b : ι}
    (hab_nonempty :
      (Metric.closedBall (c a) (r a) ∩ Metric.closedBall (c b) (r b)).Nonempty)
    (hBa_compl : Metric.closedBall (c a) (r a) ⊆
      (⋃ i ∈ (w : Set ι), Metric.closedBall (c i) (r i))ᶜ) :
    b ∉ (w : Set ι) := by
  obtain ⟨y, hya, hyb⟩ := hab_nonempty
  exact fun hbw => hBa_compl hya (mem_iUnion₂.2 ⟨b, hbw, hyb⟩)
theorem vitali_variant_classical
    {X : Set α} [SecondCountableTopology α]
    (t : Set ι) (c : ι → α) (r : ι → ℝ)
    (hf : ∀ x ∈ X, ∀ ε > (0 : ℝ), ∃ a ∈ t, r a ≤ ε ∧ c a = x)
    (hrad : ∃ R, ∀ a ∈ t, r a ≤ R)
    (hpos : ∀ a ∈ t, 0 < r a) :
    ∃ u ⊆ t,
      u.Countable ∧
      u.PairwiseDisjoint (fun a => Metric.closedBall (c a) (r a)) ∧
      ∀ w : Finset ι, (w : Set ι) ⊆ t →
        X \ (⋃ a ∈ w, Metric.closedBall (c a) (r a)) ⊆
          ⋃ b ∈ (u \ (w : Set ι)), Metric.closedBall (c b) (5 * r b) := by
  classical
  let B : ι → Set α := fun a => Metric.closedBall (c a) (r a)
  obtain ⟨R, hR⟩ := hrad
  have hnonneg : ∀ a ∈ t, 0 ≤ r a := fun a ha => (hpos a ha).le
  obtain ⟨u, hut, hdisj, hcovering⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement
      B t r 2 (by norm_num) hnonneg R hR
      (fun a ha => ⟨c a, Metric.mem_closedBall_self (hnonneg a ha)⟩)
  have hu_countable : u.Countable :=
    hdisj.countable_of_nonempty_interior fun a ha =>
      Set.Nonempty.mono Metric.ball_subset_interior_closedBall
        ⟨c a, Metric.mem_ball_self (hpos a (hut ha))⟩
  refine ⟨u, hut, hu_countable, by simpa [B] using hdisj, fun w hw x hx => ?_⟩
  rcases hx with ⟨hxX, hx_not_removed⟩
  have hclosed : IsClosed (⋃ a ∈ (w : Set ι), Metric.closedBall (c a) (r a)) :=
    w.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  obtain ⟨ε, hεpos, hεsubset⟩ := Metric.mem_nhds_iff.mp
    (hclosed.isOpen_compl.mem_nhds (by simpa using hx_not_removed))
  obtain ⟨a, hat, hra, hca⟩ := hf x hxX (ε / 2) (half_pos hεpos)
  have hBa_compl := closedBall_subset_removed_of_fine w c r hεpos hεsubset hca hra
  rcases hcovering a hat with ⟨b, hbu, hab_nonempty, hab_radius⟩
  have hb_not_w : b ∉ (w : Set ι) :=
    not_mem_finset_of_inter_nonempty_and_subset_compl w c r hab_nonempty hBa_compl
  have hxa : x ∈ Metric.closedBall (c a) (r a) := by
    simp only [B, hca] at *; exact Metric.mem_closedBall_self (hnonneg a hat)
  refine mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨⟨hbu, hb_not_w⟩, ?_⟩⟩
  exact closedBall_subset_closedBall_five_mul hxa hab_nonempty hab_radius
end VariantVitali
end

-- FormalizingGMT.Densities.HausdorffUpperDensityInsideLemmas
section
open scoped BigOperators Real Nat Pointwise ENNReal
open MeasureTheory MeasureTheory.OuterMeasure Set Filter Topology
noncomputable section
lemma eq_zero_of_le_mul_self {a c : ℝ≥0∞} (hc : c < 1) (ha : a ≠ ⊤) (h : a ≤ c * a) : a = 0 := by
  by_contra h0
  have h1 : a * c < a * 1 := ENNReal.mul_lt_mul_right h0 ha hc
  rw [mul_one, mul_comm] at h1
  exact absurd (h.trans_lt h1) (lt_irrefl a)
section Contents
variable {X : Type*} [EMetricSpace X]
noncomputable def hausdorffContentOuter (s : ℝ) (δ : ℝ≥0∞) : OuterMeasure X :=
  OuterMeasure.mkMetric'.pre (fun t => (Metric.ediam t) ^ s) δ
noncomputable def hausdorffContentInftyOuter (s : ℝ) : OuterMeasure X :=
  OuterMeasure.boundedBy (fun t => (Metric.ediam t) ^ s)
lemma hausdorffContentOuter_apply (s : ℝ) (δ : ℝ≥0∞) (E : Set X) :
    hausdorffContentOuter s δ E = hausdorffContent s δ E := by
  rw [hausdorffContentOuter, mkMetric'.pre, boundedBy_apply, hausdorffContent]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hd => ?_
    refine le_trans (iInf₂_le t hcov) (le_of_eq ?_)
    refine tsum_congr fun n => ?_
    rw [MeasureTheory.extend_eq (fun (u : Set X) (_ : Metric.ediam u ≤ δ) => (Metric.ediam u) ^ s)
      (hd n)]
  · refine le_iInf fun t => le_iInf fun hcov => ?_
    by_cases hd : ∀ i, Metric.ediam (t i) ≤ δ
    · refine le_trans (iInf₂_le t hcov) ?_
      refine le_trans (iInf_le _ hd) (le_of_eq ?_)
      refine tsum_congr fun n => ?_
      rw [MeasureTheory.extend_eq (fun (u : Set X) (_ : Metric.ediam u ≤ δ) => (Metric.ediam u) ^ s)
        (hd n)]
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have hi' : ¬ (Metric.ediam (t i) ≤ δ) := not_le.mpr hi
      have hne : (t i).Nonempty := by
        rcases Set.eq_empty_or_nonempty (t i) with h | h
        · exact absurd (h ▸ (by simp : Metric.ediam (∅ : Set X) ≤ δ)) hi'
        · exact h
      have hterm : (⨆ (_ : (t i).Nonempty), MeasureTheory.extend
          (fun (u : Set X) (_ : Metric.ediam u ≤ δ) => (Metric.ediam u) ^ s) (t i)) = ⊤ := by
        rw [iSup_pos hne, MeasureTheory.extend_eq_top
          (fun (u : Set X) (_ : Metric.ediam u ≤ δ) => (Metric.ediam u) ^ s) hi']
      have hle := ENNReal.le_tsum (f := fun n => ⨆ (_ : (t n).Nonempty), MeasureTheory.extend
          (fun (u : Set X) (_ : Metric.ediam u ≤ δ) => (Metric.ediam u) ^ s) (t n)) i
      rw [hterm, top_le_iff] at hle
      rw [hle]
      exact le_top
lemma hausdorffContentInftyOuter_apply (s : ℝ) (E : Set X) :
    hausdorffContentInftyOuter s E = hausdorffContentInfty s E := by
  rw [hausdorffContentInftyOuter, boundedBy_apply, hausdorffContentInfty]
lemma hausdorffContent_mono {s : ℝ} {δ : ℝ≥0∞} {A B : Set X} (h : A ⊆ B) :
    hausdorffContent s δ A ≤ hausdorffContent s δ B := by
  rw [← hausdorffContentOuter_apply, ← hausdorffContentOuter_apply]
  exact measure_mono h
lemma hausdorffContentInfty_mono {s : ℝ} {A B : Set X} (h : A ⊆ B) :
    hausdorffContentInfty s A ≤ hausdorffContentInfty s B := by
  rw [← hausdorffContentInftyOuter_apply, ← hausdorffContentInftyOuter_apply]
  exact measure_mono h
lemma hausdorffContent_iUnion_le {s : ℝ} {δ : ℝ≥0∞} (A : ℕ → Set X) :
    hausdorffContent s δ (⋃ i, A i) ≤ ∑' i, hausdorffContent s δ (A i) := by
  simp only [← hausdorffContentOuter_apply]
  exact measure_iUnion_le A
lemma hausdorffContent_empty (s : ℝ) (δ : ℝ≥0∞) :
    hausdorffContent s δ (∅ : Set X) = 0 := by
  rw [hausdorffContent]
  refine le_antisymm ?_ (zero_le)
  refine le_trans (iInf₂_le (fun _ => (∅ : Set X)) (by simp)) ?_
  exact le_trans (iInf_le _ (by simp)) (by simp)
lemma hausdorffContent_antitone {s : ℝ} {δ δ' : ℝ≥0∞} (h : δ ≤ δ') (A : Set X) :
    hausdorffContent s δ' A ≤ hausdorffContent s δ A := by
  rw [hausdorffContent, hausdorffContent]
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hd => ?_
  exact le_trans (iInf₂_le t hcov) (iInf_le _ (fun i => (hd i).trans h))
lemma hausdorffContentInfty_eq_zero_of_ediam_eq_zero {s : ℝ} (hs : 0 < s) {A : Set X}
    (hA : Metric.ediam A = 0) : hausdorffContentInfty s A = 0 := by
  refine le_antisymm ?_ (zero_le)
  rw [hausdorffContentInfty]
  refine le_trans (iInf₂_le (fun _ => A) (Set.subset_iUnion (fun _ : ℕ => A) 0)) ?_
  simp [hA, ENNReal.zero_rpow_of_pos hs]
end Contents
section CoverSet
variable {X : Type*} [EMetricSpace X]
def cover_set (s : ℝ) (E : Set X) (δ τ : ℝ≥0∞) : Set X :=
  {x | x ∈ E ∧ ∀ C : Set X, x ∈ C → Metric.ediam C ≤ δ →
    hausdorffContent s δ (C ∩ E) ≤ τ * (Metric.ediam C) ^ s}
lemma cover_set_subset (s : ℝ) (E : Set X) (δ τ : ℝ≥0∞) : cover_set s E δ τ ⊆ E :=
  fun _ hx => hx.1
lemma cover_set_mono_tau (s : ℝ) (E : Set X) (δ : ℝ≥0∞) {τ τ' : ℝ≥0∞} (h : τ ≤ τ') :
    cover_set s E δ τ ⊆ cover_set s E δ τ' :=
  fun _ hx => ⟨hx.1, fun C hC hCd => (hx.2 C hC hCd).trans (by gcongr)⟩
lemma cover_set_mono_delta {s : ℝ} (hs : 0 ≤ s) (E : Set X) {δ δ' : ℝ≥0∞}
    (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    cover_set s E δ' (1 - δ') ⊆ cover_set s E δ (1 - δ) := by
  rintro x ⟨hxE, hx⟩
  refine ⟨hxE, fun C hxC hCd => ?_⟩
  have hCE : Metric.ediam (C ∩ E) ≤ δ := le_trans (Metric.ediam_mono Set.inter_subset_left) hCd
  have h1 : hausdorffContent s δ (C ∩ E) = hausdorffContentInfty s (C ∩ E) :=
    hausdorffContent_eq_hausdorffContentInfty_of_ediam_le hs hδ hCE
  have h2 : hausdorffContent s δ' (C ∩ E) = hausdorffContentInfty s (C ∩ E) :=
    hausdorffContent_eq_hausdorffContentInfty_of_ediam_le hs (lt_of_lt_of_le hδ hδδ')
      (hCE.trans hδδ')
  rw [h1, ← h2]
  refine (hx C hxC (hCd.trans hδδ')).trans ?_
  gcongr
lemma hausdorffContent_cover_set_le_tsum {s : ℝ} (E : Set X) {δ τ : ℝ≥0∞}
    (C : ℕ → Set X) (h_cover : cover_set s E δ τ ⊆ ⋃ i, C i)
    (h_diam : ∀ i, Metric.ediam (C i) ≤ δ) :
    hausdorffContent s δ (cover_set s E δ τ) ≤ τ * ∑' i, (Metric.ediam (C i)) ^ s := by
  set A := cover_set s E δ τ
  have h1 : A ⊆ ⋃ i, (C i ∩ A) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h_cover hx)
    exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
  have hterm : ∀ i, hausdorffContent s δ (C i ∩ A) ≤ τ * (Metric.ediam (C i)) ^ s := by
    intro i
    rcases Set.eq_empty_or_nonempty (C i ∩ A) with h | ⟨x, hxC, hxA⟩
    · rw [h, hausdorffContent_empty]
      exact zero_le
    · exact le_trans (hausdorffContent_mono
        (Set.inter_subset_inter_right _ (cover_set_subset s E δ τ))) (hxA.2 (C i) hxC (h_diam i))
  calc hausdorffContent s δ A ≤ hausdorffContent s δ (⋃ i, C i ∩ A) := hausdorffContent_mono h1
    _ ≤ ∑' i, hausdorffContent s δ (C i ∩ A) := hausdorffContent_iUnion_le _
    _ ≤ ∑' i, τ * (Metric.ediam (C i)) ^ s := ENNReal.tsum_le_tsum hterm
    _ = τ * ∑' i, (Metric.ediam (C i)) ^ s := ENNReal.tsum_mul_left
lemma hausdorffContent_cover_set_contraction {s : ℝ} (hs : 0 < s) (E : Set X) {δ τ : ℝ≥0∞}
    (hτ : τ ≠ 0) (hτ' : τ ≠ ⊤) :
    hausdorffContent s δ (cover_set s E δ τ)
      ≤ τ * hausdorffContent s δ (cover_set s E δ τ) := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hτ) (Or.inl hτ'), hausdorffContent]
  refine le_iInf fun t => le_iInf fun hcov => le_iInf fun hd => ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hτ) (Or.inl hτ'), mul_comm]
  refine (hausdorffContent_cover_set_le_tsum E t hcov hd).trans (le_of_eq ?_)
  congr 1
  exact tsum_congr fun i => (hausdorffContent_summand_eq hs _).symm
end CoverSet
section Vanishing
variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
lemma hausdorffContent_cover_set_eq_zero {s : ℝ} (hs : 0 < s) (E : Set X) {δ τ : ℝ≥0∞}
    (hδ : 0 < δ) (hτ : τ ≠ 0) (hτ1 : τ < 1) (hE : μH[s] E ≠ ⊤) :
    hausdorffContent s δ (cover_set s E δ τ) = 0 :=
  eq_zero_of_le_mul_self hτ1
    (ne_top_of_le_ne_top hE ((hausdorffContent_mono (cover_set_subset s E δ τ)).trans
      (hausdorffContent_le_hausdorffMeasure hδ E)))
    (hausdorffContent_cover_set_contraction hs E hτ (ne_top_of_lt hτ1))
omit [MeasurableSpace X] [BorelSpace X] in
lemma hausdorffContent_eq_zero_of_hausdorffContent_eq_zero {s : ℝ} (hs : 0 < s) {δ δ' : ℝ≥0∞}
    (hδ' : 0 < δ') {A : Set X} (h : hausdorffContent s δ A = 0) :
    hausdorffContent s δ' A = 0 := by
  rcases le_or_gt δ δ' with hle | hlt
  · exact le_antisymm (le_trans (hausdorffContent_antitone hle A) h.le) (zero_le)
  by_contra hne
  have hpos : 0 < hausdorffContent s δ' A := pos_iff_ne_zero.mpr hne
  have hδ'top : δ' ≠ ⊤ := (hlt.trans_le le_top).ne
  set η := min (hausdorffContent s δ' A) (δ' ^ s) with hη
  have hηpos : 0 < η := lt_min hpos (ENNReal.rpow_pos hδ' hδ'top)
  have hlt2 : hausdorffContent s δ A < η := h ▸ hηpos
  rw [hausdorffContent] at hlt2
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt2
  obtain ⟨hcov, ht2⟩ := iInf_lt_iff.mp ht
  obtain ⟨hd, ht3⟩ := iInf_lt_iff.mp ht2
  have hd' : ∀ i, Metric.ediam (t i) ≤ δ' := by
    intro i
    rcases Set.eq_empty_or_nonempty (t i) with he | hne'
    · simp [he]
    · have h1 : (Metric.ediam (t i)) ^ s
          ≤ ∑' n, ⨆ (_ : (t n).Nonempty), (Metric.ediam (t n)) ^ s := by
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
        rw [iSup_pos hne']
      have h2 : (Metric.ediam (t i)) ^ s < δ' ^ s :=
        lt_of_le_of_lt h1 (ht3.trans_le (min_le_right _ _))
      exact le_of_lt ((ENNReal.rpow_lt_rpow_iff hs).mp h2)
  have hle2 : hausdorffContent s δ' A
      ≤ ∑' n, ⨆ (_ : (t n).Nonempty), (Metric.ediam (t n)) ^ s := by
    rw [hausdorffContent]
    exact le_trans (iInf₂_le t hcov) (iInf_le _ hd')
  exact absurd (lt_of_le_of_lt hle2 (ht3.trans_le (min_le_left _ _))) (lt_irrefl _)
lemma hausdorffMeasure_eq_zero_of_hausdorffContent_eq_zero {s : ℝ} (hs : 0 < s) {δ : ℝ≥0∞}
    {A : Set X} (h : hausdorffContent s δ A = 0) : μH[s] A = 0 := by
  refine le_antisymm ?_ (zero_le)
  rw [MeasureTheory.Measure.hausdorffMeasure_apply]
  refine iSup_le fun r => iSup_le fun hr => ?_
  exact le_of_eq (hausdorffContent_eq_zero_of_hausdorffContent_eq_zero hs hr h)
lemma hausdorffMeasure_cover_set_eq_zero {s : ℝ} (hs : 0 < s) (E : Set X) {δ τ : ℝ≥0∞}
    (hδ : 0 < δ) (hτ : τ ≠ 0) (hτ1 : τ < 1) (hE : μH[s] E ≠ ⊤) :
    μH[s] (cover_set s E δ τ) = 0 :=
  hausdorffMeasure_eq_zero_of_hausdorffContent_eq_zero hs
    (hausdorffContent_cover_set_eq_zero hs E hδ hτ hτ1 hE)
lemma hausdorffMeasure_iUnion_cover_set_eq_zero {s : ℝ} (hs : 0 < s) (E : Set X)
    (hE : μH[s] E ≠ ⊤) :
    μH[s] (⋃ k : ℕ+, cover_set s E ((k : ℝ≥0∞))⁻¹ (1 - ((k : ℝ≥0∞))⁻¹)) = 0 := by
  refine measure_iUnion_null fun k => ?_
  have hktop : ((k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hδpos : (0 : ℝ≥0∞) < ((k : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr hktop
  rcases eq_or_lt_of_le k.one_le with hk1 | hk1
  · 
    have hkeq : ((k : ℕ) : ℝ≥0∞) = 1 := by rw [← hk1]; simp
    rw [hkeq]
    simp only [inv_one, tsub_self]
    refine measure_mono_null
      (cover_set_mono_tau s E 1 (show (0 : ℝ≥0∞) ≤ 1 / 2 from zero_le)) ?_
    exact hausdorffMeasure_cover_set_eq_zero hs E one_pos (by norm_num) (by norm_num) hE
  · have h1k : (1 : ℝ≥0∞) < ((k : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by exact_mod_cast hk1 : (1 : ℕ) < (k : ℕ))
    have hτ0 : (1 : ℝ≥0∞) - ((k : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
      (tsub_pos_iff_lt.mpr (ENNReal.inv_lt_one.mpr h1k)).ne'
    have hτ1 : (1 : ℝ≥0∞) - ((k : ℕ) : ℝ≥0∞)⁻¹ < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδpos.ne'
    exact hausdorffMeasure_cover_set_eq_zero hs E hδpos hτ0 hτ1 hE
omit [MeasurableSpace X] [BorelSpace X] in
lemma one_le_hausdorffContentInfty_zero {A : Set X} (hA : A.Nonempty) :
    1 ≤ hausdorffContentInfty 0 A := by
  rw [hausdorffContentInfty]
  refine le_iInf fun t => le_iInf fun hcov => ?_
  obtain ⟨y, hy⟩ := hA
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
  rw [iSup_pos ⟨y, hi⟩, ENNReal.rpow_zero]
end Vanishing
section Density
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace X] [BorelSpace X] in
lemma dimensional_density_ratio_contentInfty (s : ℝ) (E : Set X) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    dimensional_density_ratio (OuterMeasure.restrict E (hausdorffContentInftyOuter s)) s x r
      = hausdorffContentInfty s (Metric.closedBall x r ∩ E) / ENNReal.ofReal ((2 * r) ^ s) := by
  rw [dimensional_density_ratio_closedBall _ _ _ hr, OuterMeasure.restrict_apply,
    hausdorffContentInftyOuter_apply]
lemma density_ratio_apply (s : ℝ) (E : Set X) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    dimensional_density_ratio ((μH[s]).restrict E).toOuterMeasure s x r
      = μH[s] (Metric.closedBall x r ∩ E) / ENNReal.ofReal ((2 * r) ^ s) := by
  rw [dimensional_density_ratio_closedBall _ _ _ hr, Measure.toOuterMeasure_apply,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
omit [MeasurableSpace X] [BorelSpace X] in
lemma exists_delta_of_upper_density_lt {s : ℝ} (E : Set X) (x : X)
    (hx : dimensional_upper_density (OuterMeasure.restrict E (hausdorffContentInftyOuter s)) s x
      < ENNReal.ofReal (1 / 2 ^ s)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      hausdorffContentInfty s (Metric.closedBall x r ∩ E) / ENNReal.ofReal ((2 * r) ^ s)
        < ENNReal.ofReal ((1 - δ) / 2 ^ s) := by
  obtain ⟨b, hb0, hb1, hb2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s
  have hblt : b < 1 / 2 ^ s := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hb2
  have hb2s : b * 2 ^ s < 1 := by
    rw [lt_div_iff₀ h2s] at hblt; linarith
  set δ₀ : ℝ := 1 - b * 2 ^ s with hδ₀
  have hδ₀pos : 0 < δ₀ := by simp only [hδ₀]; linarith
  have hδ₀le : δ₀ ≤ 1 := by
    simp only [hδ₀]
    nlinarith
  have hbeq : b = (1 - δ₀) / 2 ^ s := by
    rw [hδ₀]; field_simp; ring
  have hev := eventually_lt_of_upper_density_lt (μ := OuterMeasure.restrict E
    (hausdorffContentInftyOuter s)) s x _ hb1
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioc_subset] at hev
  obtain ⟨u, hu, hsub⟩ := hev
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨min δ₀ u, lt_min hδ₀pos hu0, (min_le_left _ _).trans hδ₀le, ?_⟩
  intro r hr0 hrle
  have hrmem : r ∈ Set.Ioc (0 : ℝ) u := ⟨hr0, hrle.trans (min_le_right _ _)⟩
  have hlt := hsub hrmem
  simp only [Set.mem_ofPred_eq, dimensional_density_ratio_contentInfty _ _ _ hr0.le] at hlt
  refine hlt.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [hbeq]
  gcongr
  linarith [min_le_left δ₀ u]
omit [MeasurableSpace X] [BorelSpace X] in
lemma hausdorffContentInfty_inter_le {s : ℝ} (hs : 0 < s) (E : Set X) (x : X) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {C : Set X} (hxC : x ∈ C)
    (hC : Metric.ediam C ≤ ENNReal.ofReal δ)
    (hdens : ∀ r : ℝ, 0 < r → r ≤ δ →
      hausdorffContentInfty s (Metric.closedBall x r ∩ E) / ENNReal.ofReal ((2 * r) ^ s)
        < ENNReal.ofReal ((1 - δ) / 2 ^ s)) :
    hausdorffContentInfty s (C ∩ E) ≤ ENNReal.ofReal (1 - δ) * (Metric.ediam C) ^ s := by
  rcases eq_or_lt_of_le (zero_le : (0 : ENNReal) ≤ Metric.ediam C) with h0 | hpos
  · have hz : Metric.ediam (C ∩ E) = 0 :=
      le_antisymm (h0 ▸ Metric.ediam_mono Set.inter_subset_left) bot_le
    rw [hausdorffContentInfty_eq_zero_of_ediam_eq_zero hs hz]
    exact bot_le
  · have hdtop : Metric.ediam C ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hC
    set d := (Metric.ediam C).toReal with hd
    have hd0 : 0 < d := ENNReal.toReal_pos hpos.ne' hdtop
    have hdeq : ENNReal.ofReal d = Metric.ediam C := ENNReal.ofReal_toReal hdtop
    have hdδ : d ≤ δ := by
      have h := (ENNReal.toReal_le_toReal hdtop ENNReal.ofReal_ne_top).mpr hC
      rwa [ENNReal.toReal_ofReal hδ.le] at h
    have hsub : C ∩ E ⊆ Metric.closedBall x d ∩ E := by
      rintro y ⟨hyC, hyE⟩
      refine ⟨?_, hyE⟩
      have h1 : edist y x ≤ Metric.ediam C := Metric.edist_le_ediam_of_mem hyC hxC
      rw [Metric.mem_closedBall]
      have h2 := (ENNReal.toReal_le_toReal (edist_ne_top y x) hdtop).mpr h1
      rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h2
    have hb := hdens d hd0 hdδ
    have h2d : (0 : ℝ) < (2 * d) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s
    rw [ENNReal.div_lt_iff
      (Or.inl (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact h2d))
      (Or.inl ENNReal.ofReal_ne_top)] at hb
    refine le_trans (hausdorffContentInfty_mono hsub) (le_of_lt (hb.trans_le (le_of_eq ?_)))
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) h2s.le)]
    rw [show (1 - δ) / 2 ^ s * (2 * d) ^ s = (1 - δ) * d ^ s by
      rw [Real.mul_rpow (by norm_num) hd0.le]
      field_simp]
    rw [ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_rpow_of_pos hd0, hdeq]
omit [MeasurableSpace X] [BorelSpace X] in
lemma mem_cover_set_of_density_lt {s : ℝ} (hs : 0 < s) (E : Set X) (x : X) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hxE : x ∈ E)
    (hdens : ∀ r : ℝ, 0 < r → r ≤ δ →
      hausdorffContentInfty s (Metric.closedBall x r ∩ E) / ENNReal.ofReal ((2 * r) ^ s)
        < ENNReal.ofReal ((1 - δ) / 2 ^ s)) :
    x ∈ cover_set s E (ENNReal.ofReal δ) (1 - ENNReal.ofReal δ) := by
  refine ⟨hxE, fun C hxC hCd => ?_⟩
  have h := le_trans (hausdorffContent_le_hausdorffContentInfty hs.le
      (le_trans (Metric.ediam_mono Set.inter_subset_left) hCd))
    (hausdorffContentInfty_inter_le hs E x hδ hδ1 hxC hCd hdens)
  rwa [show (1 : ℝ≥0∞) - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) by
    rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]]
omit [MeasurableSpace X] [BorelSpace X] in
lemma mem_iUnion_cover_set_of_upper_density_lt {s : ℝ} (hs : 0 < s) (E : Set X) (x : X)
    (hxE : x ∈ E)
    (hx : dimensional_upper_density (OuterMeasure.restrict E (hausdorffContentInftyOuter s)) s x
      < ENNReal.ofReal (1 / 2 ^ s)) :
    x ∈ ⋃ k : ℕ+, cover_set s E ((k : ℝ≥0∞))⁻¹ (1 - ((k : ℝ≥0∞))⁻¹) := by
  obtain ⟨δ, hδ, hδ1, hdens⟩ := exists_delta_of_upper_density_lt E x hx
  have hmem : x ∈ cover_set s E (ENNReal.ofReal δ) (1 - ENNReal.ofReal δ) :=
    mem_cover_set_of_density_lt hs E x hδ hδ1 hxE hdens
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨k, hkval⟩ : ∃ k : ℕ+, ((k : ℕ) : ℝ) = (n : ℝ) + 1 :=
    ⟨⟨n + 1, Nat.succ_pos n⟩, by
      change ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1
      push_cast; ring⟩
  have hkpos : (0 : ℝ) < ((k : ℕ) : ℝ) := by rw [hkval]; positivity
  have hkle : (((k : ℕ) : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hkpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hkval, inv_eq_one_div]
    exact hn.le
  have hkinvpos : (0 : ℝ≥0∞) < (((k : ℕ) : ℝ≥0∞))⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  exact Set.mem_iUnion.mpr ⟨k, cover_set_mono_delta hs.le E hkinvpos hkle hmem⟩
end Density
end
open scoped BigOperators Real Nat Pointwise ENNReal NNReal
open MeasureTheory MeasureTheory.OuterMeasure Metric Set Filter Topology
namespace HausdorffDensity
noncomputable section
variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma ediam_closedBall_le (x : X) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  refine Metric.ediam_le_of_forall_dist_le ?_
  intro y hy z hz
  have hy' := Metric.mem_closedBall.mp hy
  have hz' := Metric.mem_closedBall.mp hz
  calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    _ ≤ r + r := by rw [dist_comm x z]; linarith
    _ = 2 * r := by ring
def superlevelSet (s : ℝ) (E : Set X) (t : ℝ≥0∞) : Set X :=
  {x ∈ E | t < dimensional_upper_density ((μH[s]).restrict E).toOuterMeasure s x}
def ballFamily (s : ℝ) (E U : Set X) (δ : ℝ) (t : ℝ≥0∞) : Set (X × ℝ) :=
  {a : X × ℝ | Metric.closedBall a.1 a.2 ⊆ U ∧ 0 < a.2 ∧ a.2 < δ ∧
    t * ENNReal.ofReal ((2 * a.2) ^ s) < μH[s] (E ∩ Metric.closedBall a.1 a.2)}
omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma superlevelSet_subset (s : ℝ) (E : Set X) (t : ℝ≥0∞) : superlevelSet s E t ⊆ E :=
  fun _ hx => hx.1
lemma exists_open_superset_measure_lt {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (hEmeas : MeasurableSet[(OuterMeasure.mkMetric (X := X) (fun r => r ^ s)).caratheodory] E)
    (hEfin : μH[s] E ≠ ⊤) (A : Set X) (hAE : A ⊆ E) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ μH[s] (U ∩ E) < μH[s] A + ε := by
  have _ : ((μH[s] : Measure X).restrict E).Regular := by
    haveI : IsFiniteMeasure ((μH[s] : Measure X).restrict E) := isFiniteMeasure_restrict.mpr hEfin
    infer_instance
  set m : Measure X := (μH[s] : Measure X).restrict E with hm
  have hmA : m A ≤ μH[s] A := Measure.restrict_apply_le _ _
  have hAfin : μH[s] A ≠ ⊤ := ne_top_of_le_ne_top hEfin (measure_mono hAE)
  obtain ⟨U, hAU, hUopen, hUlt⟩ := exists_isOpen_lt_of_lt (μ := m) A (μH[s] A + ε)
    (lt_of_le_of_lt hmA (ENNReal.lt_add_right hAfin hε))
  refine ⟨U, hUopen, hAU, ?_⟩
  calc μH[s] (U ∩ E) = m U := by
        rw [hm, Measure.restrict_apply hUopen.measurableSet]
    _ < μH[s] A + ε := hUlt
omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma fine_ballFamily {s : ℝ} {E U : Set X} (hU : IsOpen U) {t : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    (hBU : superlevelSet s E t ⊆ U) (x : X) (hx : x ∈ superlevelSet s E t) {η : ℝ} (hη : 0 < η) :
    ∃ a ∈ ballFamily s E U δ t, a.2 ≤ η ∧ a.1 = x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU x (hBU hx)
  have hfreq : ∃ᶠ r in 𝓝[>] (0 : ℝ),
      t < dimensional_density_ratio ((μH[s]).restrict E).toOuterMeasure s x r :=
    frequently_gt_of_upper_density_gt s x t hx.2
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo 0 (min (min η δ) (r₀ / 2)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨r, hr1, hr2⟩ := (hfreq.and_eventually hev).exists
  have hrpos : 0 < r := hr2.1
  have hrη : r ≤ η := le_trans (le_of_lt hr2.2) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hrδ : r < δ := lt_of_lt_of_le hr2.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hrr₀ : r < r₀ := lt_of_lt_of_le hr2.2 (le_trans (min_le_right _ _) (by linarith))
  refine ⟨(x, r), ⟨?_, hrpos, hrδ, ?_⟩, hrη, rfl⟩
  · exact (Metric.closedBall_subset_ball hrr₀).trans hball
  · rw [density_ratio_apply _ _ _ hrpos.le] at hr1
    have hpos : (0 : ℝ) < (2 * r) ^ s := Real.rpow_pos_of_pos (by linarith) s
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hpos))
      (Or.inl ENNReal.ofReal_ne_top)] at hr1
    simpa [Set.inter_comm] using hr1
lemma exists_finset_tsum_compl_le {ι : Type*} (f : ι → ℝ≥0∞) (hf : ∑' i, f i ≠ ⊤)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ W : Finset ι, ∑' i : ((W : Set ι)ᶜ : Set ι), f i ≤ ε := by
  by_cases hle : ∑' i, f i ≤ ε
  · refine ⟨∅, le_trans ?_ hle⟩
    have := ENNReal.sum_add_tsum_compl (s := (∅ : Finset ι)) (f := f)
    simp only [Finset.sum_empty, zero_add] at this
    exact le_of_eq this
  · push Not at hle
    have hsub : ∑' i, f i - ε < ∑' i, f i := ENNReal.sub_lt_self hf (by
      intro h; rw [h] at hle; exact absurd hle (by simp)) hε
    rw [ENNReal.tsum_eq_iSup_sum] at hsub
    obtain ⟨W, hW⟩ := lt_iSup_iff.mp hsub
    rw [← ENNReal.tsum_eq_iSup_sum] at hW
    refine ⟨W, ?_⟩
    have hsplit := ENNReal.sum_add_tsum_compl (s := W) (f := f)
    have hWfin : ∑ i ∈ W, f i ≠ ⊤ := by
      refine ne_top_of_le_ne_top hf ?_
      rw [← hsplit]; exact le_self_add
    have h1 : ∑' i, f i < ∑ i ∈ W, f i + ε :=
      (ENNReal.sub_lt_iff_lt_right (ne_top_of_lt hle) hle.le).mp hW
    rw [← hsplit] at h1
    exact le_of_lt ((ENNReal.add_lt_add_iff_left hWfin).mp h1)
set_option maxHeartbeats 1000000 in
lemma exists_cover_le {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (hEmeas : MeasurableSet[(OuterMeasure.mkMetric (X := X) (fun r => r ^ s)).caratheodory] E)
    (hEfin : μH[s] E ≠ ⊤) {t : ℝ≥0∞} (ht0 : t ≠ 0) (httop : t ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε0 : ε ≠ 0) :
    ∃ (u : Set (X × ℝ)) (C : X × ℝ → Set X), u.Countable ∧
      (∀ b ∈ u, Metric.ediam (C b) ≤ ENNReal.ofReal (10 * δ)) ∧
      superlevelSet s E t ⊆ ⋃ b ∈ u, C b ∧
      ∑' b : u, Metric.ediam (C ↑b) ^ s
        ≤ t⁻¹ * (μH[s] (superlevelSet s E t) + ε) + ENNReal.ofReal (5 ^ s) * t⁻¹ * ε := by
  classical
  set A := superlevelSet s E t with hA
  obtain ⟨U, hUopen, hAU, hUlt⟩ :=
    exists_open_superset_measure_lt hs hEmeas hEfin A (superlevelSet_subset s E t) hε0
  set T := ballFamily s E U δ t with hT
  have hfine : ∀ x ∈ A, ∀ η > (0 : ℝ), ∃ a ∈ T, a.2 ≤ η ∧ a.1 = x :=
    fun x hx η hη => fine_ballFamily hUopen hδ hAU x hx hη
  have hrad : ∃ R, ∀ a ∈ T, a.2 ≤ R := ⟨δ, fun _ ha => le_of_lt ha.2.2.1⟩
  have hpos : ∀ a ∈ T, 0 < a.2 := fun _ ha => ha.2.1
  obtain ⟨u, hut, hucount, hudisj, hucov⟩ :=
    vitali_variant_classical (X := A) T Prod.fst Prod.snd hfine hrad hpos
  have _ : Countable ↥u := hucount.to_subtype
  set f : X × ℝ → ℝ≥0∞ := fun b => μH[s] (E ∩ Metric.closedBall b.1 b.2) with hf
  set nu : Measure X := (μH[s]).restrict E with hnu
  have hnuball : ∀ b : X × ℝ, nu (Metric.closedBall b.1 b.2) = f b := fun b => by
    rw [hnu, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, hf, Set.inter_comm]
  have hdisj' : Pairwise (Function.onFun Disjoint
      fun b : ↥u => Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) :=
    fun b₁ b₂ hne => hudisj b₁.2 b₂.2 (fun h => hne (Subtype.ext h))
  have htsum_le : ∑' b : ↥u, f ↑b ≤ μH[s] E := by
    have h1 : ∑' b : ↥u, f ↑b
        = nu (⋃ b : ↥u, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) := by
      rw [measure_iUnion hdisj' (fun _ => Metric.isClosed_closedBall.measurableSet)]
      exact tsum_congr fun b => (hnuball ↑b).symm
    rw [h1]
    calc nu (⋃ b : ↥u, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) ≤ nu Set.univ :=
          measure_mono (Set.subset_univ _)
      _ = μH[s] E := by rw [hnu, Measure.restrict_apply_univ]
  have htsum_fin : ∑' b : ↥u, f ↑b ≠ ⊤ := ne_top_of_le_ne_top hEfin htsum_le
  obtain ⟨W, hW⟩ := exists_finset_tsum_compl_le (fun b : ↥u => f ↑b) htsum_fin hε0
  set w : Finset (X × ℝ) := W.image Subtype.val with hw
  have hmemw : ∀ b : ↥u, ((↑b : X × ℝ) ∈ w) ↔ b ∈ W := by
    intro b
    rw [hw]
    constructor
    · intro h
      obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp h
      exact (Subtype.ext hcb : c = b) ▸ hc
    · intro h; exact Finset.mem_image.mpr ⟨b, h, rfl⟩
  have hwu : (w : Set (X × ℝ)) ⊆ u := by
    intro a ha
    rw [hw, Finset.coe_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    exact b.2
  have hwT : (w : Set (X × ℝ)) ⊆ T := hwu.trans hut
  set C : X × ℝ → Set X := fun b =>
    if b ∈ w then Metric.closedBall b.1 b.2 else Metric.closedBall b.1 (5 * b.2) with hC
  have hballU : ∀ b ∈ u, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2 ⊆ U :=
    fun b hb => (hut hb).1
  refine ⟨u, C, hucount, ?_, ?_, ?_⟩
  · 
    intro b hb
    have hb2 : b.2 < δ := (hut hb).2.2.1
    have hb2pos : 0 < b.2 := (hut hb).2.1
    by_cases hbw : b ∈ w
    · rw [hC]
      simp only [if_pos hbw]
      exact le_trans (ediam_closedBall_le _ _) (ENNReal.ofReal_le_ofReal (by linarith))
    · rw [hC]
      simp only [if_neg hbw]
      refine le_trans (ediam_closedBall_le _ _) (ENNReal.ofReal_le_ofReal (by linarith))
  · 
    intro x hx
    by_cases hcase : ∃ a ∈ w, x ∈ Metric.closedBall a.1 a.2
    · obtain ⟨a, haw, hxa⟩ := hcase
      refine Set.mem_biUnion (hwu haw) ?_
      rw [hC]; simpa only [if_pos haw] using hxa
    · push Not at hcase
      have hxdiff : x ∈ A \ ⋃ a ∈ w, Metric.closedBall a.1 a.2 := by
        refine ⟨hx, ?_⟩
        simpa using hcase
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hucov w hwT hxdiff)
      have hbw : b ∉ w := fun h => hb.2 (Finset.mem_coe.mpr h)
      refine Set.mem_biUnion hb.1 ?_
      rw [hC]; simpa only [if_neg hbw] using hxb
  · 
    have hbound : ∀ b : ↥u, Metric.ediam (C ↑b) ^ s ≤
        (if (↑b : X × ℝ) ∈ w then t⁻¹ * f ↑b
          else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b)) := by
      intro b
      have hbT : (↑b : X × ℝ) ∈ T := hut b.2
      have hb2 : 0 < (↑b : X × ℝ).2 := hbT.2.1
      have hkey : ENNReal.ofReal ((2 * (↑b : X × ℝ).2) ^ s) ≤ t⁻¹ * f ↑b := by
        calc ENNReal.ofReal ((2 * (↑b : X × ℝ).2) ^ s)
            = t⁻¹ * (t * ENNReal.ofReal ((2 * (↑b : X × ℝ).2) ^ s)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel ht0 httop, one_mul]
          _ ≤ t⁻¹ * f ↑b := by gcongr; exact hbT.2.2.2.le
      by_cases hbw : (↑b : X × ℝ) ∈ w
      · rw [hC]
        simp only [if_pos hbw]
        refine le_trans ?_ hkey
        calc Metric.ediam (Metric.closedBall (↑b : X × ℝ).1 (↑b : X × ℝ).2) ^ s
            ≤ ENNReal.ofReal (2 * (↑b : X × ℝ).2) ^ s :=
              ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) hs
          _ = ENNReal.ofReal ((2 * (↑b : X × ℝ).2) ^ s) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hs
      · rw [hC]
        simp only [if_neg hbw]
        have h10 : (2 : ℝ) * (5 * (↑b : X × ℝ).2) = 5 * (2 * (↑b : X × ℝ).2) := by ring
        calc Metric.ediam (Metric.closedBall (↑b : X × ℝ).1 (5 * (↑b : X × ℝ).2)) ^ s
            ≤ ENNReal.ofReal (2 * (5 * (↑b : X × ℝ).2)) ^ s :=
              ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) hs
          _ = ENNReal.ofReal ((5 * (2 * (↑b : X × ℝ).2)) ^ s) := by
              rw [h10, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs]
          _ = ENNReal.ofReal (5 ^ s) * ENNReal.ofReal ((2 * (↑b : X × ℝ).2) ^ s) := by
              rw [Real.mul_rpow (by norm_num) (by positivity),
                ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
          _ ≤ ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b) := by gcongr
    have hfinite : ∑ b ∈ W, (if (↑b : X × ℝ) ∈ w then t⁻¹ * f ↑b
        else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b)) ≤ t⁻¹ * μH[s] (U ∩ E) := by
      have h1 : ∑ b ∈ W, (if (↑b : X × ℝ) ∈ w then t⁻¹ * f ↑b
          else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b)) = t⁻¹ * ∑ b ∈ W, f ↑b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [if_pos ((hmemw b).mpr hb)]
      rw [h1]
      have h2 : ∑ b ∈ W, f ↑b
          = nu (⋃ b ∈ W, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) := by
        rw [measure_biUnion_finset (fun b₁ hb₁ b₂ hb₂ hne => hdisj' hne)
          (fun _ _ => Metric.isClosed_closedBall.measurableSet)]
        exact Finset.sum_congr rfl fun b _ => (hnuball ↑b).symm
      rw [h2]
      have h3 : nu (⋃ b ∈ W, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) ≤ μH[s] (U ∩ E) := by
        have hsub : (⋃ b ∈ W, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2) ⊆ U :=
          Set.iUnion₂_subset fun b _ => hballU _ b.2
        calc nu (⋃ b ∈ W, Metric.closedBall (b : X × ℝ).1 (b : X × ℝ).2)
            ≤ nu U := measure_mono hsub
          _ = μH[s] (U ∩ E) := by rw [hnu, Measure.restrict_apply hUopen.measurableSet]
      gcongr
    have htail : ∑' b : ((W : Set ↥u)ᶜ : Set ↥u),
        (if ((b : ↥u) : X × ℝ) ∈ w then t⁻¹ * f ↑(b : ↥u)
          else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑(b : ↥u)))
        ≤ ENNReal.ofReal (5 ^ s) * t⁻¹ * ε := by
      have h1 : ∀ b : ((W : Set ↥u)ᶜ : Set ↥u),
          (if ((b : ↥u) : X × ℝ) ∈ w then t⁻¹ * f ↑(b : ↥u)
            else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑(b : ↥u)))
          = ENNReal.ofReal (5 ^ s) * t⁻¹ * f ↑(b : ↥u) := by
        intro b
        have hb : ((b : ↥u) : X × ℝ) ∉ w := fun h => b.2 ((hmemw _).mp h)
        rw [if_neg hb, mul_assoc]
      rw [tsum_congr h1, ENNReal.tsum_mul_left]
      gcongr
    calc ∑' b : ↥u, Metric.ediam (C ↑b) ^ s
        ≤ ∑' b : ↥u, (if (↑b : X × ℝ) ∈ w then t⁻¹ * f ↑b
            else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b)) := ENNReal.tsum_le_tsum hbound
      _ = ∑ b ∈ W, (if (↑b : X × ℝ) ∈ w then t⁻¹ * f ↑b
              else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑b))
            + ∑' b : ((W : Set ↥u)ᶜ : Set ↥u),
              (if ((b : ↥u) : X × ℝ) ∈ w then t⁻¹ * f ↑(b : ↥u)
                else ENNReal.ofReal (5 ^ s) * (t⁻¹ * f ↑(b : ↥u))) :=
          (ENNReal.sum_add_tsum_compl W _).symm
      _ ≤ t⁻¹ * μH[s] (U ∩ E) + ENNReal.ofReal (5 ^ s) * t⁻¹ * ε := add_le_add hfinite htail
      _ ≤ t⁻¹ * (μH[s] A + ε) + ENNReal.ofReal (5 ^ s) * t⁻¹ * ε := by gcongr
theorem superlevelSet_null {s : ℝ} (hs : 0 ≤ s) {E : Set X}
    (hEmeas : MeasurableSet[(OuterMeasure.mkMetric (X := X) (fun r => r ^ s)).caratheodory] E)
    (hEfin : μH[s] E ≠ ⊤) {t : ℝ≥0∞} (ht : 1 < t) (httop : t ≠ ⊤) :
    μH[s] (superlevelSet s E t) = 0 := by
  set A := superlevelSet s E t with hA
  have hAE : A ⊆ E := superlevelSet_subset s E t
  have hAfin : μH[s] A ≠ ⊤ := ne_top_of_le_ne_top hEfin (measure_mono hAE)
  have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
  have htinv : t⁻¹ < 1 := ENNReal.inv_lt_one.mpr ht
  have htinv_top : t⁻¹ ≠ ⊤ := (lt_of_lt_of_le htinv le_top).ne
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 →
      μH[s] A ≤ t⁻¹ * (μH[s] A + ε) + ENNReal.ofReal (5 ^ s) * t⁻¹ * ε := by
    intro ε hε0
    choose u C hcount hdiam hcov hsum using
      fun n : ℕ => exists_cover_le hs hEmeas hEfin ht0 httop
        (δ := 1 / (n + 1 : ℝ)) (by positivity) hε0
    have _ : ∀ n : ℕ, Countable ↥(u n) := fun n => (hcount n).to_subtype
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (10 * (1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => 10 * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (10 : ℝ)
      simpa using ENNReal.tendsto_ofReal h
    have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (X := X) s A
      (fun n : ℕ => ENNReal.ofReal (10 * (1 / (n + 1 : ℝ)))) htend
      (fun n (i : ↥(u n)) => C n ↑i)
      (Eventually.of_forall (fun n i => hdiam n ↑i i.2))
      (Eventually.of_forall (fun n => by
        have h := hcov n
        rwa [Set.biUnion_eq_iUnion] at h))
    refine le_trans hle ?_
    refine le_trans (Filter.liminf_le_liminf (Eventually.of_forall (fun n => hsum n))) ?_
    simp [← hA]
  have h2 : μH[s] A ≤ t⁻¹ * μH[s] A := by
    set K : ℝ≥0∞ := t⁻¹ + ENNReal.ofReal (5 ^ s) * t⁻¹ with hK
    have hKtop : K ≠ ⊤ := by
      rw [hK]
      exact ENNReal.add_ne_top.mpr ⟨htinv_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top htinv_top⟩
    refine ENNReal.le_of_forall_pos_le_add ?_
    intro e he _
    set ee : ℝ≥0∞ := (e : ℝ≥0∞) / (K + 1) with hee
    have hK1 : K + 1 ≠ 0 := by positivity
    have hK1top : K + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hKtop, ENNReal.one_ne_top⟩
    have hee0 : ee ≠ 0 := by
      rw [hee]
      exact (ENNReal.div_ne_zero).mpr ⟨by exact_mod_cast he.ne', hK1top⟩
    have hkey := key ee hee0
    have hexp : t⁻¹ * (μH[s] A + ee) + ENNReal.ofReal (5 ^ s) * t⁻¹ * ee
        = t⁻¹ * μH[s] A + K * ee := by rw [hK]; ring
    rw [hexp] at hkey
    refine hkey.trans ?_
    have hfin : K * ee ≤ (e : ℝ≥0∞) :=
      calc K * ee ≤ (K + 1) * ee := by gcongr; exact le_self_add
        _ = (e : ℝ≥0∞) := by
            rw [hee]
            exact ENNReal.mul_div_cancel' (fun h => absurd h hK1) (fun h => absurd h hK1top)
    gcongr
  exact eq_zero_of_le_mul_self htinv hAfin h2
omit [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
lemma exists_nat_one_add_inv_lt {d : ℝ≥0∞} (hd : 1 < d) :
    ∃ n : ℕ, 1 + ((n : ℝ≥0∞) + 1)⁻¹ < d := by
  rcases eq_or_ne d ⊤ with rfl | hdtop
  · exact ⟨0, by norm_num⟩
  · have h1 : d - 1 ≠ 0 := by
      simp only [ne_eq, tsub_eq_zero_iff_le, not_le]
      exact hd
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h1
    refine ⟨n, ?_⟩
    have h2 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr le_self_add
    calc 1 + ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 + (n : ℝ≥0∞)⁻¹ := by gcongr
      _ < 1 + (d - 1) := ENNReal.add_lt_add_left ENNReal.one_ne_top hn
      _ = d := add_tsub_cancel_of_le hd.le
end
end HausdorffDensity
end

-- FormalizingGMT.Densities.HausdorffUpperDensityInside
section
open scoped BigOperators Real Nat Pointwise ENNReal NNReal
open MeasureTheory MeasureTheory.OuterMeasure Set Filter Topology
section Main
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem hausdorffContentInfty_upperDensity_ge_ae_mem {s : ℝ} (hs : 0 ≤ s)
    (E : Set X) (hE : μH[s] E ≠ ⊤) :
    μH[s] {x ∈ E | dimensional_upper_density
        (OuterMeasure.restrict E (hausdorffContentInftyOuter s)) s x
        < ENNReal.ofReal (1 / 2 ^ s)} = 0 := by
  rcases eq_or_lt_of_le hs with h0 | hspos
  · 
    have hset : {x ∈ E | dimensional_upper_density
        (OuterMeasure.restrict E (hausdorffContentInftyOuter s)) s x
        < ENNReal.ofReal (1 / 2 ^ s)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hxE
      have hone : ENNReal.ofReal (1 / 2 ^ s) = 1 := by
        rw [← h0]; norm_num
      rw [hone, dimensional_upper_density]
      refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [dimensional_density_ratio_contentInfty _ _ _ (le_of_lt hr), ← h0]
      simp only [Real.rpow_zero, ENNReal.ofReal_one, div_one]
      exact one_le_hausdorffContentInfty_zero
        ⟨x, Metric.mem_closedBall_self (le_of_lt hr), hxE⟩
    rw [hset]
    exact measure_empty
  · exact measure_mono_null
      (fun x hx => mem_iUnion_cover_set_of_upper_density_lt hspos E x hx.1 hx.2)
      (hausdorffMeasure_iUnion_cover_set_eq_zero hspos E hE)
theorem hausdorffMeasure_upperDensity_ge_ae_mem {s : ℝ} (hs : 0 ≤ s)
    (E : Set X) (hE : μH[s] E ≠ ⊤) :
    μH[s] {x ∈ E | dimensional_upper_density ((μH[s]).restrict E).toOuterMeasure s x
        < ENNReal.ofReal (1 / 2 ^ s)} = 0 := by
  refine measure_mono_null ?_ (hausdorffContentInfty_upperDensity_ge_ae_mem hs E hE)
  rintro x ⟨hxE, hlt⟩
  refine ⟨hxE, lt_of_le_of_lt ?_ hlt⟩
  refine Filter.limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [dimensional_density_ratio_contentInfty _ _ _ hr0, density_ratio_apply _ _ _ hr0]
  gcongr
  exact le_trans (hausdorffContentInfty_le_hausdorffContent s 1 _)
    (hausdorffContent_le_hausdorffMeasure one_pos _)
end Main
section PartII
open Metric HausdorffDensity
variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem hausdorffMeasure_upperDensity_le_one_ae_mem {s : ℝ} (hs : 0 ≤ s) (E : Set X)
    (hEmeas : MeasurableSet[(OuterMeasure.mkMetric (X := X) (fun r => r ^ s)).caratheodory] E)
    (hEfin : μH[s] E ≠ ⊤) :
    μH[s] {x ∈ E | 1 < dimensional_upper_density ((μH[s]).restrict E).toOuterMeasure s x} = 0 := by
  have hnull : ∀ n : ℕ, μH[s] (superlevelSet s E (1 + ((n : ℝ≥0∞) + 1)⁻¹)) = 0 := by
    intro n
    refine superlevelSet_null hs hEmeas hEfin ?_ ?_
    · exact ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.mpr (by simp))
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (by positivity)⟩
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  rintro x ⟨hxE, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_one_add_inv_lt hx
  exact Set.mem_iUnion.mpr ⟨n, hxE, hn⟩
end PartII
end
-- Preiss.Rectifiability.GraphDefs
section
open scoped NNReal
namespace Preiss
def IsLipschitzGraph {n : ℕ} (m : ℕ) (s : Set (Euclidean n)) : Prop :=
  ∃ (V : Plane m n) (f : V.1 → ↥(V.1ᗮ)),
    (∃ K : ℝ≥0, LipschitzWith K f) ∧
      s = Set.range (fun v : V.1 => (v : Euclidean n) + (f v : Euclidean n))
end Preiss
end

-- Preiss.Rectifiability.Graphs
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def graphMap (V : Plane m n) (f : V.1 → ↥(V.1ᗮ)) (v : V.1) : Euclidean n :=
  (v : Euclidean n) + (f v : Euclidean n)
theorem graphMap_lipschitz_antilipschitz (V : Plane m n)
    (f : V.1 → ↥(V.1ᗮ)) {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith (1 + K) (graphMap V f) ∧
      AntilipschitzWith 1 (graphMap V f) ∧
      ∀ v, proj V (graphMap V f v) = (v : Euclidean n) := by
  have hv : LipschitzWith 1 (fun v : V.1 ↦ (v : Euclidean n)) :=
    isometry_subtype_coe.lipschitz
  have hfval : LipschitzWith K (fun v : V.1 ↦ (f v : Euclidean n)) := by
    simpa only [one_mul, Function.comp_def] using
      (isometry_subtype_coe.lipschitz.comp hf :
        LipschitzWith (1 * K) (fun v : V.1 ↦ (f v : Euclidean n)))
  have hleft (v : V.1) : V.1.orthogonalProjectionOnto (graphMap V f v) = v := by
    rw [graphMap, map_add, V.1.orthogonalProjectionOnto_mem_subspace_eq_self,
      V.1.orthogonalProjectionOnto_apply_of_mem_orthogonal (f v).property, add_zero]
  refine ⟨hv.add hfval, AntilipschitzWith.of_le_mul_dist ?_, ?_⟩
  · intro u v
    simpa only [hleft, NNReal.coe_one, one_mul] using
      V.1.lipschitzWith_orthogonalProjectionOnto.dist_le_mul
        (graphMap V f u) (graphMap V f v)
  · intro v
    exact congrArg (fun w : V.1 ↦ (w : Euclidean n)) (hleft v)
theorem isClosed_and_measure_closedBall_lt_top {s : Set (Euclidean n)}
    (hs : IsLipschitzGraph m s) :
    IsClosed s ∧ ∀ x r, (Measure.hausdorffMeasure (m : ℝ)) (s ∩ closedBall x r) < ∞ := by
  obtain ⟨V, f, ⟨K, hf⟩, rfl⟩ := hs
  have hg := graphMap_lipschitz_antilipschitz V f hf
  refine ⟨hg.2.1.isClosed_range hg.1.uniformContinuous, ?_⟩
  intro x r
  have hb : (Measure.hausdorffMeasure (m : ℝ) : Measure V.1)
      (closedBall (V.1.orthogonalProjectionOnto x) r) < ∞ := by
    have hb' : (Measure.hausdorffMeasure (Module.finrank ℝ V.1 : ℝ) : Measure V.1)
        (closedBall (V.1.orthogonalProjectionOnto x) r) < ∞ :=
      (isCompact_closedBall (V.1.orthogonalProjectionOnto x) r).measure_lt_top
    simpa only [V.property] using hb'
  have hsub : Set.range (graphMap V f) ∩ closedBall x r ⊆
      graphMap V f '' closedBall (V.1.orthogonalProjectionOnto x) r := by
    rintro z ⟨⟨v, rfl⟩, hv⟩
    refine ⟨v, ?_, rfl⟩
    have hleft : V.1.orthogonalProjectionOnto (graphMap V f v) = v :=
      Subtype.ext (hg.2.2 v)
    have hdist := V.1.lipschitzWith_orthogonalProjectionOnto.dist_le_mul
      (graphMap V f v) x
    simp only [hleft, NNReal.coe_one, one_mul] at hdist
    exact hdist.trans hv
  apply lt_of_le_of_lt (measure_mono hsub)
  apply lt_of_le_of_lt (hg.1.hausdorffMeasure_image_le (Nat.cast_nonneg m) _)
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hb
end Preiss
end
end
-- Preiss.Rectifiability.Defs
section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Preiss
variable {n : ℕ}
def CountablyCoveredByLipschitzPieces (m : ℕ) (s : Set (Euclidean n)) : Prop :=
  ∃ F : Set {t : Set (Euclidean n) // IsLipschitzGraph m t}, F.Countable ∧
    s ⊆ ⋃ p ∈ F, p.val
def CountablyRectifiable (m : ℕ) (s : Set (Euclidean n)) : Prop :=
  ∃ t : Set (Euclidean n), CountablyCoveredByLipschitzPieces m t ∧
    (Measure.hausdorffMeasure (m : ℝ) : Measure (Euclidean n)) (s \ t) = 0
def IsRectifiableMeasure (m : ℕ) (μ : Measure (Euclidean n)) : Prop :=
  μ ≪ Measure.hausdorffMeasure (m : ℝ) ∧
    ∃ s : Set (Euclidean n), CountablyRectifiable m s ∧ μ sᶜ = 0
end Preiss
end

-- Preiss.Rectifiability.Basic
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem countablyRectifiable_mono {s t : Set (Euclidean n)}
    (ht : CountablyRectifiable m t) (hst : s ⊆ t) : CountablyRectifiable m s := by
  obtain ⟨u, hu, hnull⟩ := ht
  exact ⟨u, hu, measure_mono_null (sdiff_subset_sdiff_left hst) hnull⟩
theorem countablyRectifiable_iUnion (s : ℕ → Set (Euclidean n))
    (hs : ∀ i, CountablyRectifiable m (s i)) : CountablyRectifiable m (⋃ i, s i) := by
  classical
  choose t ht hnull using hs
  choose F hFc hcover using ht
  refine ⟨⋃ i, t i, ⟨⋃ i, F i, Set.countable_iUnion hFc, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hcover i hi)
    exact mem_iUnion₂.mpr ⟨p, mem_iUnion.mpr ⟨i, hp⟩, hpx⟩
  · apply measure_mono_null (t := ⋃ i, s i \ t i) ?_ (measure_iUnion_null hnull)
    rintro x ⟨hx, hxt⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, hi, fun h ↦ hxt (mem_iUnion.mpr ⟨i, h⟩)⟩
theorem countablyRectifiable_union {s t : Set (Euclidean n)}
    (hs : CountablyRectifiable m s) (ht : CountablyRectifiable m t) :
    CountablyRectifiable m (s ∪ t) := by
  let A : ℕ → Set (Euclidean n) := fun i ↦ if i = 0 then s else t
  have hA (i : ℕ) : CountablyRectifiable m (A i) := by
    by_cases hi : i = 0 <;> simp only [A, hi, ite_true, ite_false] <;> assumption
  apply countablyRectifiable_mono (countablyRectifiable_iUnion A hA)
  intro x hx
  rcases hx with hx | hx
  · exact mem_iUnion.mpr ⟨0, by simpa [A] using hx⟩
  · exact mem_iUnion.mpr ⟨1, by simpa [A] using hx⟩
theorem countablyRectifiable_of_sdiff_null {s t : Set (Euclidean n)}
    (ht : CountablyRectifiable m t)
    (hnull : (Measure.hausdorffMeasure (m : ℝ) : Measure (Euclidean n)) (s \ t) = 0) :
    CountablyRectifiable m s := by
  obtain ⟨u, hu, htu⟩ := ht
  refine ⟨u, hu, measure_mono_null ?_ (measure_union_null hnull htu)⟩
  intro x hx
  by_cases hxt : x ∈ t
  · exact Or.inr ⟨hxt, hx.2⟩
  · exact Or.inl ⟨hx.1, hxt⟩
theorem isRectifiableMeasure_of_countable_restrict (μ : Measure (Euclidean n))
    (S : ℕ → Set (Euclidean n)) (hS : ∀ i, MeasurableSet (S i))
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hrect : ∀ i, IsRectifiableMeasure m (μ.restrict (S i))) :
    IsRectifiableMeasure m μ := by
  classical
  have hnull : ∀ A : Set (Euclidean n), (∀ i, μ.restrict (S i) A = 0) → μ A = 0 := by
    intro A hA
    have hi : ∀ i, μ (A ∩ S i) = 0 := by
      intro i
      simpa only [Measure.restrict_apply' (hS i)] using hA i
    apply measure_mono_null ?_ (measure_union_null hcover (measure_iUnion_null hi))
    intro x hx
    by_cases hxs : x ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxs
      exact Or.inr (mem_iUnion.mpr ⟨i, hx, hi⟩)
    · exact Or.inl hxs
  refine ⟨?_, ?_⟩
  · intro A hA
    exact hnull A (fun i ↦ (hrect i).1 hA)
  · choose R hR hRnull using fun i ↦ (hrect i).2
    refine ⟨⋃ i, R i, countablyRectifiable_iUnion R hR, hnull _ ?_⟩
    intro i
    exact measure_mono_null (compl_subset_compl.mpr (subset_iUnion R i)) (hRnull i)
end Preiss
end
end

-- Preiss.Rectifiability.PurelyUnrectifiable
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def PurelyUnrectifiable (m : ℕ) (E : Set (Euclidean n)) : Prop :=
  ∀ R : Set (Euclidean n), CountablyRectifiable m R → (Measure.hausdorffMeasure (m : ℝ)) (E ∩ R) = 0
theorem purelyUnrectifiable_mono {E F : Set (Euclidean n)}
    (hE : PurelyUnrectifiable m E) (hFE : F ⊆ E) : PurelyUnrectifiable m F := by
  intro R hR
  have hsub : F ∩ R ⊆ E ∩ R := fun _ hx ↦ ⟨hFE hx.1, hx.2⟩
  exact measure_mono_null hsub (hE R hR)
theorem purelyUnrectifiable_measure_inter_eq_zero {E R : Set (Euclidean n)}
    (hE : PurelyUnrectifiable m E) (hR : CountablyRectifiable m R) :
    Measure.hausdorffMeasure (m : ℝ) (E ∩ R) = 0 :=
  hE R hR
end Preiss
end
end

-- Preiss.Geometry.LipschitzExtension
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_lipschitz_extension_finiteDimensional
    {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (A : Set X) (f : A → Y)
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ F : X → Y, (∃ L : ℝ≥0, LipschitzWith L F) ∧ ∀ x : A, F x = f x := by
  classical
  let e : Y ≃L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  let F₀ : X → Fin (Module.finrank ℝ Y) → ℝ := fun x ↦
    if hx : x ∈ A then e (f ⟨x, hx⟩) else 0
  have hL := e.lipschitz.comp hf
  have hF : LipschitzOnWith
      (‖(e : Y →L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ))‖₊ * K) F₀ A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [F₀, dif_pos hx, dif_pos hy, Function.comp_apply,
      Subtype.dist_eq] using hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hEq⟩ := hF.extend_pi
  refine ⟨fun x ↦ e.symm (g x), ⟨_, e.symm.lipschitz.comp hg⟩, ?_⟩
  intro x
  have hx : e (f x) = g x := by
    simpa only [F₀, dif_pos x.property] using hEq x.property
  change e.symm (g (x : X)) = f x
  rw [← hx, e.symm_apply_apply]
theorem exists_lipschitz_extension_euclidean (A : Set (Euclidean m))
    (f : A → Euclidean n) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ F : Euclidean m → Euclidean n, (∃ L : ℝ≥0, LipschitzWith L F) ∧
      ∀ x : A, F x = f x := by
  classical
  let e : Euclidean n ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun])
  let F₀ : Euclidean m → Fin n → ℝ := fun x ↦
    if hx : x ∈ A then e (f ⟨x, hx⟩) else 0
  have hL := e.lipschitz.comp hf
  have hF : LipschitzOnWith (‖(e : Euclidean n →L[ℝ] (Fin n → ℝ))‖₊ * K) F₀ A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [F₀, dif_pos hx, dif_pos hy, Function.comp_apply,
      Subtype.dist_eq] using hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨g, hg, hEq⟩ := hF.extend_pi
  refine ⟨fun x ↦ e.symm (g x), ⟨_, e.symm.lipschitz.comp hg⟩, ?_⟩
  intro x
  have hx : e (f x) = g x := by
    simpa only [F₀, dif_pos x.property] using hEq x.property
  change e.symm (g (x : Euclidean m)) = f x
  rw [← hx, e.symm_apply_apply]
end Preiss
end
end

-- Preiss.Rectifiability.EuclideanCarrier
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_borel_sigmaFinite_carrier {s : Set (Euclidean n)}
    (hs : CountablyRectifiable m s) :
    ∃ T : Set (Euclidean n), MeasurableSet T ∧ CountablyRectifiable m T ∧
      (Measure.hausdorffMeasure (m : ℝ)) (s \ T) = 0 := by
  obtain ⟨t, ⟨F, hc, hsub⟩, hz⟩ := hs
  refine ⟨⋃ p ∈ F, p.val, MeasurableSet.biUnion hc (fun p _ =>
    (isClosed_and_measure_closedBall_lt_top p.property).1.measurableSet), ?_, ?_⟩
  · exact ⟨_, ⟨F,hc,Subset.rfl⟩, by simp⟩
  · refine measure_mono_null ?_ hz
    intro x hx
    exact ⟨hx.1,fun h => hx.2 (hsub h)⟩
theorem countablyRectifiable_subset_graph {s t : Set (Euclidean n)}
    (hs : IsLipschitzGraph m s) (ht : t ⊆ s) : CountablyRectifiable m t := by
  let p : {z : Set (Euclidean n) // IsLipschitzGraph m z} := ⟨s,hs⟩
  refine ⟨s, ⟨{p}, Set.countable_singleton p, ?_⟩, by rw [sdiff_eq_empty.mpr ht, measure_empty]⟩
  exact fun _ hx => mem_iUnion₂.mpr ⟨p, Set.mem_singleton p, hx⟩
end Preiss
end
end
-- Preiss.Rectifiability.Decomposition
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_rectifiable_purelyUnrectifiable_partition (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞) :
    ∃ R U : Set (Euclidean n), MeasurableSet R ∧ MeasurableSet U ∧
      Disjoint R U ∧ R ∪ U = E ∧ CountablyRectifiable m R ∧ PurelyUnrectifiable m U := by
  classical
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let C : Set (Set (Euclidean n)) := {R | MeasurableSet R ∧ R ⊆ E ∧ CountablyRectifiable m R}
  have hempty : (∅ : Set (Euclidean n)) ∈ C := by
    refine ⟨MeasurableSet.empty, empty_subset _, ∅, ⟨∅, countable_empty, by simp⟩, by simp⟩
  let S : Set ℝ≥0∞ := H '' C
  have hSne : S.Nonempty := ⟨H ∅, ∅, hempty, rfl⟩
  have hSbdd : BddAbove S := ⟨H E, by rintro _ ⟨R, hR, rfl⟩; exact measure_mono hR.2.1⟩
  obtain ⟨v, _, hvlim, hvS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose R hRC hv using hvS
  let R₀ := ⋃ i, R i
  have hRmeas : MeasurableSet R₀ := MeasurableSet.iUnion fun i ↦ (hRC i).1
  have hRE : R₀ ⊆ E := iUnion_subset fun i ↦ (hRC i).2.1
  have hRrect : CountablyRectifiable m R₀ :=
    countablyRectifiable_iUnion R fun i ↦ (hRC i).2.2
  have hRfin : H R₀ < ∞ := (measure_mono hRE).trans_lt hfin
  have hsup : sSup S ≤ H R₀ := by
    apply le_of_tendsto' hvlim
    intro i
    rw [← hv i]
    exact measure_mono (subset_iUnion R i)
  have hmax (T : Set (Euclidean n)) (hT : T ∈ C) : H T ≤ H R₀ :=
    (le_csSup hSbdd ⟨T, hT, rfl⟩).trans hsup
  refine ⟨R₀, E \ R₀, hRmeas, hE.diff hRmeas, ?_, ?_, hRrect, ?_⟩
  · exact disjoint_sdiff_self_right
  · apply subset_antisymm (union_subset hRE sdiff_subset)
    intro x hx
    by_cases hxR : x ∈ R₀
    · exact Or.inl hxR
    · exact Or.inr ⟨hx, hxR⟩
  · intro Q hQ
    obtain ⟨T, hTmeas, hTrect, hQnull⟩ := exists_borel_sigmaFinite_carrier hQ
    let A := (E \ R₀) ∩ T
    have hAmeas : MeasurableSet A := (hE.diff hRmeas).inter hTmeas
    have hArect : CountablyRectifiable m A :=
      countablyRectifiable_mono hTrect inter_subset_right
    have hdis : Disjoint R₀ A := by
      apply Set.disjoint_left.mpr
      intro x hx hxA
      exact hxA.1.2 hx
    have hsum : H R₀ + H A ≤ H R₀ := by
      rw [← measure_union hdis hAmeas]
      apply hmax
      refine ⟨hRmeas.union hAmeas, ?_, countablyRectifiable_union hRrect hArect⟩
      exact union_subset hRE (fun _ hx ↦ hx.1.1)
    have hAzero : H A = 0 := by
      apply le_antisymm ?_ bot_le
      change H A ≤ 0
      apply (add_le_add_iff_right_of_ne_top hRfin.ne).mp
      simpa only [add_zero] using hsum
    apply measure_mono_null (t := A ∪ (Q \ T)) ?_ (measure_union_null hAzero hQnull)
    rintro x ⟨hxE, hxQ⟩
    by_cases hxT : x ∈ T
    · exact Or.inl ⟨hxE, hxT⟩
    · exact Or.inr ⟨hxQ, hxT⟩
theorem rectifiable_pure_partition_unique {E R U R' U' : Set (Euclidean n)}
    (hunion : R ∪ U = E) (hunion' : R' ∪ U' = E)
    (hR : CountablyRectifiable m R) (hR' : CountablyRectifiable m R')
    (hU : PurelyUnrectifiable m U) (hU' : PurelyUnrectifiable m U') :
    Measure.hausdorffMeasure (m : ℝ) (R \ R') = 0 ∧
      Measure.hausdorffMeasure (m : ℝ) (R' \ R) = 0 ∧
      Measure.hausdorffMeasure (m : ℝ) (U \ U') = 0 ∧
      Measure.hausdorffMeasure (m : ℝ) (U' \ U) = 0 := by
  refine ⟨measure_mono_null ?_ (hU' R hR),
    measure_mono_null ?_ (hU R' hR'),
    measure_mono_null ?_ (hU R' hR'),
    measure_mono_null ?_ (hU' R hR)⟩
  · rintro x ⟨hx, hx'⟩
    have hxE : x ∈ R' ∪ U' := by
      rw [hunion', ← hunion]
      exact Or.inl hx
    exact ⟨hxE.resolve_left hx', hx⟩
  · rintro x ⟨hx, hx'⟩
    have hxE : x ∈ R ∪ U := by
      rw [hunion, ← hunion']
      exact Or.inl hx
    exact ⟨hxE.resolve_left hx', hx⟩
  · rintro x ⟨hx, hx'⟩
    have hxE : x ∈ R' ∪ U' := by
      rw [hunion', ← hunion]
      exact Or.inr hx
    exact ⟨hx, hxE.resolve_right hx'⟩
  · rintro x ⟨hx, hx'⟩
    have hxE : x ∈ R ∪ U := by
      rw [hunion, ← hunion']
      exact Or.inr hx
    exact ⟨hx, hxE.resolve_right hx'⟩
end Preiss
end
end

-- Preiss.Geometry.Cones
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def closedTube (x : Euclidean n) (V : Plane m n) (r : ℝ) : Set (Euclidean n) :=
  {y | infDist (y - x) (V.1 : Set (Euclidean n)) ≤ r}
def cone (x : Euclidean n) (V : Plane m n) (a : ℝ) : Set (Euclidean n) :=
  {y | ‖(y - x) - proj V (y - x)‖ ≤ a * ‖proj V (y - x)‖}
end Preiss
end
end

-- Preiss.Rectifiability.Cones
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_lipschitzGraph_of_pairwise_mem_cone
    (V : Plane m n) (F : Set (Euclidean n)) {a : ℝ} (ha : 0 ≤ a)
    (hF : ∀ x ∈ F, ∀ y ∈ F, y ∈ cone x V a) :
    ∃ f : V.1 → ↥(V.1ᗮ), (∃ K : ℝ≥0, LipschitzWith K f) ∧
      F ⊆ Set.range (graphMap V f) := by
  classical
  let P := V.1.orthogonalProjectionOnto
  let Q := (V.1ᗮ).orthogonalProjectionOnto
  have hinj : Set.InjOn P F := by
    intro x hx y hy hxy
    have hc := hF x hx y hy
    change ‖(y - x) - proj V (y - x)‖ ≤ a * ‖proj V (y - x)‖ at hc
    have hp : proj V (y - x) = 0 := by
      change (P (y - x) : Euclidean n) = 0
      simp only [map_sub, hxy, sub_self, Submodule.coe_zero]
    simp only [hp, sub_zero, norm_zero, mul_zero] at hc
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))).symm
  let A : Set V.1 := P '' F
  let pick : A → Euclidean n := fun v ↦ Classical.choose v.property
  have hpick (v : A) : pick v ∈ F ∧ P (pick v) = (v : V.1) :=
    Classical.choose_spec v.property
  let g : A → ↥(V.1ᗮ) := fun v ↦ Q (pick v)
  have hg : LipschitzWith (Real.toNNReal a) g := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have hc := hF (pick v) (hpick v).1 (pick u) (hpick u).1
    change ‖(pick u - pick v) - proj V (pick u - pick v)‖ ≤
      a * ‖proj V (pick u - pick v)‖ at hc
    have hq : dist (g u) (g v) =
        ‖(pick u - pick v) - proj V (pick u - pick v)‖ := by
      change dist (Q (pick u)) (Q (pick v)) = _
      rw [dist_eq_norm, ← map_sub]
      change ‖(Q (pick u - pick v) : Euclidean n)‖ = _
      simpa only [Q, proj, Submodule.starProjection_apply] using
        congrArg norm (V.1.starProjection_orthogonal_val (pick u - pick v))
    have hp : ‖proj V (pick u - pick v)‖ = dist u v := by
      change ‖P (pick u - pick v)‖ = dist (u : V.1) (v : V.1)
      rw [map_sub, (hpick u).2, (hpick v).2, dist_eq_norm]
    rw [hq, Real.coe_toNNReal a ha]
    exact hc.trans_eq (congrArg (fun b : ℝ ↦ a * b) hp)
  obtain ⟨f, hf, hext⟩ := exists_lipschitz_extension_finiteDimensional A g hg
  refine ⟨f, hf, ?_⟩
  intro z hz
  let v : A := ⟨P z, ⟨z, hz, rfl⟩⟩
  have hpz : pick v = z := hinj (hpick v).1 hz (hpick v).2
  have hfz : f (P z) = Q z := by
    have h := hext v
    change f (P z) = Q (pick v) at h
    rwa [hpz] at h
  refine ⟨P z, ?_⟩
  change (P z : Euclidean n) + (f (P z) : Euclidean n) = z
  rw [hfz]
  have hq : (Q z : Euclidean n) = z - (P z : Euclidean n) := by
    simpa only [P, Q, Submodule.starProjection_apply] using
      V.1.starProjection_orthogonal_val z
  rw [hq, add_comm, sub_add_cancel]
end Preiss
end
end

-- Preiss.Geometry.Cylinders
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def cylinder (V : Plane m n) (p : Euclidean n) (r : ℝ) : Set (Euclidean n) :=
  {y | dist (proj V y) p < r}
set_option maxHeartbeats 800000 in
theorem exists_unit_small_projection_of_avoids_cylinder (hm : 0 < m)
    (V W : Plane m n) (z p : Euclidean n) {ρ r : ℝ}
    (hp : p ∈ V.1) (hρ : 0 < ρ) (hr : 0 < r)
    (hd : dist (proj V z) p = ρ)
    (havoid : ∀ y : Euclidean n, y - z ∈ W.1 → y ∈ ball z r →
      y ∉ cylinder V p (ρ / 4)) :
    ∃ w : Euclidean n, w ∈ W.1 ∧ ‖w‖ = 1 ∧ ‖proj V w‖ ≤ 4 * ρ / r := by
  classical
  by_contra h
  push Not at h
  let T : W.1 →ₗ[ℝ] V.1 := V.1.orthogonalProjectionOnto.toLinearMap.comp W.1.subtype
  have hbound (v : W.1) (hv : v ≠ 0) : (4 * ρ / r) * ‖v‖ < ‖T v‖ := by
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hvcoe : (v : Euclidean n) ≠ 0 := fun hh ↦ hv (Subtype.ext hh)
    have hh := h (‖v‖⁻¹ • (v : Euclidean n)) (W.1.smul_mem _ v.property)
      (norm_smul_inv_norm hvcoe)
    have hproj : proj V (‖v‖⁻¹ • (v : Euclidean n)) = ‖v‖⁻¹ • (T v : Euclidean n) := by
      change V.1.starProjection (_ • _) = _
      rw [map_smul]
      rfl
    rw [hproj, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hvnorm.le] at hh
    have hh' : 4 * ρ / r < ‖T v‖ / ‖v‖ := by simpa only [div_eq_mul_inv, mul_comm, Submodule.norm_coe] using hh
    exact (lt_div_iff₀ hvnorm).mp hh'
  have hinj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro v hv
    change v = 0
    by_contra hne
    have hh := hbound v hne
    have hTv : T v = 0 := hv
    rw [hTv, norm_zero] at hh
    have hnonneg : 0 ≤ (4 * ρ / r) * ‖v‖ := by positivity
    linarith
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (W.property.trans V.property.symm)).mp hinj
  have hmem : p - proj V z ∈ V.1 := V.1.sub_mem hp (V.1.orthogonalProjectionOnto z).property
  obtain ⟨v, hv⟩ := hsurj ⟨p - proj V z, hmem⟩
  have hprojv : proj V (v : Euclidean n) = p - proj V z := congrArg Subtype.val hv
  have hnormTv : ‖T v‖ = ρ := by
    rw [hv]
    change ‖p - proj V z‖ = ρ
    rw [← dist_eq_norm, dist_comm]
    exact hd
  have hvsmall : ‖v‖ < r := by
    by_cases hv0 : v = 0
    · simpa only [hv0, norm_zero] using hr
    · have hh := hbound v hv0
      rw [hnormTv] at hh
      have hh' := (div_lt_iff₀ hr).mp (show 4 * ρ * ‖v‖ / r < ρ by
        simpa only [div_mul_eq_mul_div] using hh)
      nlinarith
  apply havoid (z + (v : Euclidean n))
  · simpa only [add_sub_cancel_left] using v.property
  · simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, Submodule.norm_coe] using hvsmall
  · change dist (proj V (z + (v : Euclidean n))) p < ρ / 4
    have heq : proj V (z + (v : Euclidean n)) = p := by
      change V.1.starProjection (z + (v : Euclidean n)) = p
      rw [map_add]
      change proj V z + proj V (v : Euclidean n) = p
      rw [hprojv]
      abel
    rw [heq, dist_self]
    positivity
theorem exists_unit_small_projection_of_empty_inner_cylinder (hm : 0 < m)
    (V W : Plane m n) (F : Set (Euclidean n)) (a z p : Euclidean n)
    {ρ σ β : ℝ} (hF : F.Nonempty) (hp : p ∈ V.1)
    (hρ : 0 < ρ) (hσ : 0 < σ) (hβ : 0 < β) (hβsmall : β < 1 / 8)
    (hρσ : ρ ≤ β * σ) (hz : z ∈ ball a (σ / 2))
    (hd : dist (proj V z) p = ρ)
    (happrox : ∀ y : Euclidean n, y - z ∈ W.1 →
      y ∈ ball z (ρ / (8 * β)) → infDist y F < ρ / 8)
    (hempty : Disjoint (F ∩ ball a σ) (cylinder V p (ρ / 2))) :
    ∃ w : Euclidean n, w ∈ W.1 ∧ ‖w‖ = 1 ∧ ‖proj V w‖ ≤ 32 * β := by
  have havoid : ∀ y : Euclidean n, y - z ∈ W.1 →
      y ∈ ball z (ρ / (8 * β)) → y ∉ cylinder V p (ρ / 4) := by
    intro y hyW hy hycyl
    obtain ⟨q, hqF, hyq⟩ := (infDist_lt_iff hF).mp (happrox y hyW hy)
    have hrσ : ρ / (8 * β) ≤ σ / 8 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hρsmall : ρ < σ / 8 := lt_of_le_of_lt hρσ (by nlinarith)
    have hqa : q ∈ ball a σ := by
      have hh := dist_triangle4 q y z a
      rw [dist_comm q y] at hh
      have hyz : dist y z < ρ / (8 * β) := hy
      have hza : dist z a < σ / 2 := hz
      show dist q a < σ
      linarith
    have hqcyl : q ∈ cylinder V p (ρ / 2) := by
      have hlip : dist (proj V q) (proj V y) ≤ dist q y := by
        change dist (V.1.starProjection q) (V.1.starProjection y) ≤ dist q y
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact V.1.norm_starProjection_apply_le _
      have hh := dist_triangle (proj V q) (proj V y) p
      have hyc : dist (proj V y) p < ρ / 4 := hycyl
      rw [dist_comm q y] at hlip
      show dist (proj V q) p < ρ / 2
      linarith
    exact Set.disjoint_left.mp hempty ⟨hqF, hqa⟩ hqcyl
  obtain ⟨w, hw, hnorm, hproj⟩ := exists_unit_small_projection_of_avoids_cylinder
    hm V W z p hp hρ (show 0 < ρ / (8 * β) by positivity) hd havoid
  refine ⟨w, hw, hnorm, ?_⟩
  have heq : 4 * ρ / (ρ / (8 * β)) = 32 * β := by field_simp [hρ.ne', hβ.ne']; ring
  simpa only [heq] using hproj
theorem exists_unit_small_projection_swapped (V W : Plane m n)
    (w : Euclidean n) {ε : ℝ} (hε : 0 ≤ ε) (hw : w ∈ W.1)
    (hnorm : ‖w‖ = 1) (hproj : ‖proj V w‖ ≤ ε) :
    ∃ v : Euclidean n, v ∈ V.1 ∧ ‖v‖ = 1 ∧ ‖proj W v‖ ≤ ε := by
  classical
  let S : V.1 →ₗ[ℝ] W.1 := W.1.orthogonalProjectionOnto.toLinearMap.comp V.1.subtype
  have hnormalize (v : V.1) :
      ‖proj W (‖v‖⁻¹ • (v : Euclidean n))‖ = ‖S v‖ / ‖v‖ := by
    have heq : proj W (‖v‖⁻¹ • (v : Euclidean n)) = ‖v‖⁻¹ • (S v : Euclidean n) := by
      change W.1.starProjection (_ • _) = _
      rw [map_smul]
      rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
      Submodule.norm_coe, div_eq_mul_inv, mul_comm]
  by_cases hS : Function.Injective S
  · have hsurj : Function.Surjective S :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (V.property.trans W.property.symm)).mp hS
    obtain ⟨v, hv⟩ := hsurj ⟨w, hw⟩
    have hSv : proj W (v : Euclidean n) = w := congrArg Subtype.val hv
    have hnormS : ‖S v‖ = 1 := by rw [hv]; exact hnorm
    have hvne : v ≠ 0 := by
      intro hv0
      rw [hv0, map_zero, norm_zero] at hnormS
      norm_num at hnormS
    have hvcoe : (v : Euclidean n) ≠ 0 := fun hh ↦ hvne (Subtype.ext hh)
    have hinner : inner ℝ (v : Euclidean n) w = 1 := by
      have hh := W.1.starProjection_inner_eq_zero (v : Euclidean n) w hw
      change inner ℝ ((v : Euclidean n) - proj W (v : Euclidean n)) w = 0 at hh
      rw [inner_sub_left, hSv, real_inner_self_eq_norm_sq, hnorm] at hh
      norm_num at hh
      linarith
    have hinner' : inner ℝ (v : Euclidean n) (proj V w) = 1 := by
      have hh := V.1.inner_starProjection_left_eq_right (v : Euclidean n) w
      rw [V.1.starProjection_eq_self_iff.mpr v.property] at hh
      change inner ℝ (v : Euclidean n) w = inner ℝ (v : Euclidean n) (proj V w) at hh
      rw [← hh]
      exact hinner
    have hbound : 1 ≤ ‖v‖ * ε := by
      calc
        1 = inner ℝ (v : Euclidean n) (proj V w) := hinner'.symm
        _ ≤ ‖(v : Euclidean n)‖ * ‖proj V w‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * ε := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_left hproj (norm_nonneg v)
    refine ⟨‖v‖⁻¹ • (v : Euclidean n), V.1.smul_mem _ v.property, norm_smul_inv_norm hvcoe, ?_⟩
    rw [hnormalize, hnormS]
    apply (div_le_iff₀ (norm_pos_iff.mpr hvne)).mpr
    simpa only [mul_comm] using hbound
  · have hker : S.ker ≠ ⊥ := fun hh ↦ hS (LinearMap.ker_eq_bot.mp hh)
    obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hvcoe : (v : Euclidean n) ≠ 0 := fun hh ↦ hvne (Subtype.ext hh)
    refine ⟨‖v‖⁻¹ • (v : Euclidean n), V.1.smul_mem _ v.property, norm_smul_inv_norm hvcoe, ?_⟩
    rw [hnormalize, show S v = 0 from hvker, norm_zero, zero_div]
    exact hε
theorem exists_unit_small_projection_of_near_plane (V W : Plane m n)
    (y : Euclidean n) {ε τ : ℝ} (hy : y ≠ 0) (hε : 0 ≤ ε)
    (hτ : 0 ≤ τ) (hτmax : τ ≤ 1 / 2)
    (hnear : infDist y (W.1 : Set (Euclidean n)) ≤ τ * ‖y‖)
    (hproj : ‖proj V y‖ ≤ ε * ‖y‖) :
    ∃ w : Euclidean n, w ∈ W.1 ∧ ‖w‖ = 1 ∧ ‖proj V w‖ ≤ 2 * (ε + τ) := by
  let u := proj W y
  have hres : ‖y - u‖ ≤ τ * ‖y‖ := by
    have heq : ‖y - u‖ = infDist y (W.1 : Set (Euclidean n)) := by
      change ‖y - W.1.starProjection y‖ = _
      rw [Submodule.starProjection_minimal, infDist_eq_iInf]
      rfl
    rwa [heq]
  have hnormy : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hhalf : ‖y‖ / 2 ≤ ‖u‖ := by
    have hh : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - u) u
    have hh' := mul_le_mul_of_nonneg_right hτmax (norm_nonneg y)
    linarith
  have hu : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hhalf
  have hunonzero : u ≠ 0 := norm_pos_iff.mp hu
  have hVdiff : ‖proj V u - proj V y‖ ≤ τ * ‖y‖ := by
    change ‖V.1.starProjection u - V.1.starProjection y‖ ≤ _
    rw [← map_sub]
    apply (V.1.norm_starProjection_apply_le _).trans
    rwa [norm_sub_rev]
  have hVu : ‖proj V u‖ ≤ (ε + τ) * ‖y‖ := by
    have hh : ‖proj V u‖ ≤ ‖proj V u - proj V y‖ + ‖proj V y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (proj V u - proj V y) (proj V y)
    nlinarith
  refine ⟨‖u‖⁻¹ • u, W.1.smul_mem _ (W.1.orthogonalProjectionOnto y).property,
    norm_smul_inv_norm hunonzero, ?_⟩
  have heq : proj V (‖u‖⁻¹ • u) = ‖u‖⁻¹ • proj V u := by
    change V.1.starProjection (_ • _) = _
    rw [map_smul]
    rfl
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hu.le]
  have hfrac : ‖proj V u‖ / ‖u‖ ≤ 2 * (ε + τ) := by
    apply (div_le_iff₀ hu).mpr
    have hh := mul_le_mul_of_nonneg_left hhalf (add_nonneg hε hτ)
    nlinarith
  simpa only [div_eq_mul_inv, mul_comm] using hfrac
theorem norm_projection_lt_of_outside_cone (V : Plane m n) (a b : Euclidean n)
    {ε : ℝ} (hε : 0 < ε) (houtside : b ∉ cone a V (1 / ε)) :
    b - a ≠ 0 ∧ ‖proj V (b - a)‖ < ε * ‖b - a‖ := by
  have hlt : (1 / ε) * ‖proj V (b - a)‖ < ‖(b - a) - proj V (b - a)‖ :=
    lt_of_not_ge houtside
  have hres : ‖(b - a) - proj V (b - a)‖ ≤ ‖b - a‖ := by
    have heq : ‖(b - a) - proj V (b - a)‖ = infDist (b - a) (V.1 : Set (Euclidean n)) := by
      change ‖(b - a) - V.1.starProjection (b - a)‖ = _
      rw [Submodule.starProjection_minimal, infDist_eq_iInf]
      rfl
    rw [heq]
    simpa only [dist_zero_right] using (infDist_le_dist_of_mem (x := b - a) V.1.zero_mem)
  have hfrac : ‖proj V (b - a)‖ / ε < ‖b - a‖ := by
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hlt.trans_le hres
  have hh : ‖proj V (b - a)‖ < ε * ‖b - a‖ := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hfrac
  refine ⟨?_, hh⟩
  intro heq
  rw [heq, norm_zero, mul_zero] at hh
  exact not_lt_of_ge (norm_nonneg _) hh
end Preiss
end
end

-- Preiss.Geometry.PlaneSlab
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
set_option maxHeartbeats 1500000 in
theorem hausdorffMeasure_plane_slab_le (m n : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Plane m n) (c v : Euclidean n) (R d : ℝ),
      c ∈ V.1 → v ∈ V.1 → ‖v‖ = 1 → 0 ≤ R → 0 ≤ d →
      (Measure.hausdorffMeasure (m : ℝ))
        {z | z ∈ V.1 ∧ ‖z - c‖ ≤ R ∧ |inner ℝ v (z - c)| ≤ d * R} ≤
      ENNReal.ofReal (C * d * R ^ m) := by
  classical
  let L : ℝ≥0 := (Fintype.card (Fin m) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  let C : ℝ := (L : ℝ) ^ m * 2 ^ m + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro V c v R d hc hv hvnorm hR hd
  let i₀ : Fin m := ⟨0, hm⟩
  let vV : V.1 := ⟨v, hv⟩
  have hsingle : Orthonormal ℝ (({i₀} : Set (Fin m)).domRestrict (fun _ ↦ vV)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hvnorm
  obtain ⟨b, hb⟩ := hsingle.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ V.1 = Fintype.card (Fin m) by simp [V.property])
  have hb₀ : b i₀ = vV := hb i₀ (mem_singleton i₀)
  let w : Fin m → ℝ := fun i ↦ if i = i₀ then d * R else R
  let lo : Fin m → ℝ := fun i ↦ -w i
  let hi : Fin m → ℝ := w
  let B : Set (Fin m → ℝ) := Icc lo hi
  let f : (Fin m → ℝ) → Euclidean n := fun u ↦ c +
    ((b.repr.symm (WithLp.toLp 2 u) : V.1) : Euclidean n)
  have hiso : Isometry (fun u : EuclideanSpace ℝ (Fin m) ↦
      c + ((b.repr.symm u : V.1) : Euclidean n)) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_add_left]
    change dist (b.repr.symm x) (b.repr.symm y) = dist x y
    exact b.repr.symm.isometry.dist_eq x y
  have hf : LipschitzWith L f := by
    simpa only [L, f, Function.comp_def, one_mul] using hiso.lipschitz.comp
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin m ↦ ℝ))
  have hsub : {z | z ∈ V.1 ∧ ‖z - c‖ ≤ R ∧ |inner ℝ v (z - c)| ≤ d * R} ⊆ f '' B := by
    intro z hz
    let zV : V.1 := ⟨z - c, V.1.sub_mem hz.1 hc⟩
    let u : Fin m → ℝ := WithLp.ofLp (b.repr zV)
    have hcoord (i : Fin m) : |u i| ≤ w i := by
      change |b.repr zV i| ≤ _
      rw [b.repr_apply_apply]
      by_cases hi : i = i₀
      · subst i
        rw [hb₀]
        exact hz.2.2
      · dsimp [w]
        rw [if_neg hi]
        have hh := abs_real_inner_le_norm (b i) zV
        rw [b.orthonormal.norm_eq_one i, one_mul] at hh
        exact hh.trans hz.2.1
    refine ⟨u, ?_, ?_⟩
    · constructor
      · intro i
        exact (abs_le.mp (hcoord i)).1
      · intro i
        exact (abs_le.mp (hcoord i)).2
    · dsimp [f, u]
      rw [b.repr.symm_apply_apply]
      change c + (z - c) = z
      abel
  have hbox : (volume : Measure (Fin m → ℝ)) B =
      ENNReal.ofReal (2 * d * R) * ENNReal.ofReal (2 * R) ^ (m - 1) := by
    rw [Real.volume_Icc_pi]
    have hterm (i : Fin m) : ENNReal.ofReal (hi i - lo i) =
        if i = i₀ then ENNReal.ofReal (2 * d * R) else ENNReal.ofReal (2 * R) := by
      dsimp only [hi, lo, w]
      split_ifs <;> congr 1 <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin m ↦
      if i = i₀ then ENNReal.ofReal (2 * d * R) else ENNReal.ofReal (2 * R))
      (Finset.mem_univ i₀)]
    rw [if_pos rfl]
    congr 1
    calc
      (∏ i ∈ Finset.univ.erase i₀,
        if i = i₀ then ENNReal.ofReal (2 * d * R) else ENNReal.ofReal (2 * R)) =
          ∏ _i ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * R) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [if_neg (Finset.ne_of_mem_erase hi)]
      _ = _ := by simp
  have hHPi : (Measure.hausdorffMeasure (m : ℝ) : Measure (Fin m → ℝ)) = volume := by
    simpa only [Fintype.card_fin] using (hausdorffMeasure_pi_real (ι := Fin m))
  have hmass := (measure_mono hsub).trans (hf.hausdorffMeasure_image_le (d := (m : ℝ)) (by positivity) B)
  rw [hHPi, hbox, ENNReal.rpow_natCast] at hmass
  have hfactor : (L : ℝ≥0∞) ^ m *
      (ENNReal.ofReal (2 * d * R) * ENNReal.ofReal (2 * R) ^ (m - 1)) =
      ENNReal.ofReal ((L : ℝ) ^ m * 2 ^ m * d * R ^ m) := by
    have hRpow : R ^ m = R ^ (m - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have h2pow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    have halg : (L : ℝ) ^ m * 2 ^ m * d * R ^ m =
        ((L : ℝ) ^ m * (2 * d * R)) * (2 * R) ^ (m - 1) := by
      rw [mul_pow, hRpow, h2pow]
      ring
    rw [halg]
    symm
    rw [ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) ^ m * (2 * d * R) by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) ^ m by positivity),
      ENNReal.ofReal_pow (show 0 ≤ (L : ℝ) from L.property) m,
      ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_pow (show 0 ≤ 2 * R by positivity) (m - 1)]
    ring
  rw [hfactor] at hmass
  apply hmass.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [C]
  nlinarith [mul_nonneg hd (pow_nonneg hR m)]
end Preiss
end
end

-- Preiss.Rectifiability.ProjectionEstimate
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem projected_tube_subset_slab (V W : Plane m n) (a v : Euclidean n)
    {R η ε : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hv : v ∈ V.1) (hnorm : ‖v‖ = 1) (hproj : ‖proj W v‖ ≤ ε) :
    proj V '' (closedTube a W (η * R) ∩ closedBall a R) ⊆
      {z | z ∈ V.1 ∧ ‖z - proj V a‖ ≤ R ∧
        |inner ℝ v (z - proj V a)| ≤ (ε + η) * R} := by
  rintro z ⟨x, hx, rfl⟩
  have hxR : ‖x - a‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hx.2
  have hres : ‖(x - a) - proj W (x - a)‖ ≤ η * R := by
    have heq : ‖(x - a) - proj W (x - a)‖ =
        infDist (x - a) (W.1 : Set (Euclidean n)) := by
      change ‖(x - a) - W.1.starProjection (x - a)‖ = _
      rw [Submodule.starProjection_minimal, infDist_eq_iInf]
      rfl
    rw [heq]
    exact hx.1
  have hinnerproj : |inner ℝ v (proj W (x - a))| ≤ ε * R := by
    have heq : inner ℝ v (proj W (x - a)) = inner ℝ (proj W v) (x - a) :=
      (W.1.inner_starProjection_left_eq_right v (x - a)).symm
    rw [heq]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hproj hxR (norm_nonneg _) hε)
  have hinnerres : |inner ℝ v ((x - a) - proj W (x - a))| ≤ η * R := by
    have hh := abs_real_inner_le_norm v ((x - a) - proj W (x - a))
    rw [hnorm, one_mul] at hh
    exact hh.trans hres
  have hinner : |inner ℝ v (x - a)| ≤ (ε + η) * R := by
    have heq : inner ℝ v (x - a) = inner ℝ v (proj W (x - a)) +
        inner ℝ v ((x - a) - proj W (x - a)) := by
      simp only [inner_sub_right]
      ring
    rw [heq]
    calc
      |inner ℝ v (proj W (x - a)) + inner ℝ v ((x - a) - proj W (x - a))| ≤
          |inner ℝ v (proj W (x - a))| + |inner ℝ v ((x - a) - proj W (x - a))| := abs_add_le _ _
      _ ≤ ε * R + η * R := add_le_add hinnerproj hinnerres
      _ = (ε + η) * R := by ring
  refine ⟨(V.1.orthogonalProjectionOnto x).property, ?_, ?_⟩
  · change ‖V.1.starProjection x - V.1.starProjection a‖ ≤ R
    rw [← map_sub]
    exact (V.1.norm_starProjection_apply_le _).trans hxR
  · have heq : inner ℝ v (proj V x - proj V a) = inner ℝ v (x - a) := by
      change inner ℝ v (V.1.starProjection x - V.1.starProjection a) = _
      rw [← map_sub, ← V.1.inner_starProjection_left_eq_right,
        V.1.starProjection_eq_self_iff.mpr hv]
    rw [heq]
    exact hinner
theorem hausdorffMeasure_projected_tube_le (m n : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V W : Plane m n) (a w : Euclidean n)
      (R η ε : ℝ), 0 < R → 0 ≤ η → 0 ≤ ε → w ∈ W.1 → ‖w‖ = 1 →
      ‖proj V w‖ ≤ ε →
      (Measure.hausdorffMeasure (m : ℝ)) (proj V '' (closedTube a W (η * R) ∩ closedBall a R)) ≤
        ENNReal.ofReal (C * (ε + η) * R ^ m) := by
  obtain ⟨C, hC, hslab⟩ := hausdorffMeasure_plane_slab_le m n hm
  refine ⟨C, hC, ?_⟩
  intro V W a w R η ε hR hη hε hw hnorm hproj
  obtain ⟨v, hv, hvnorm, hswap⟩ := exists_unit_small_projection_swapped V W w hε hw hnorm hproj
  have hsub := projected_tube_subset_slab V W a v hR.le hη hε hv hvnorm hswap
  exact (measure_mono hsub).trans (hslab V (proj V a) v R (ε + η)
    (V.1.orthogonalProjectionOnto a).property hv hvnorm hR.le (add_nonneg hε hη))
end Preiss
end
end

-- Preiss.Rectifiability.WeakApproximation.Defs
section
open MeasureTheory Metric Set
open scoped ENNReal
namespace Preiss
variable {n : ℕ}
def MeasureWeaklyLinearlyApproximableAt (m : ℕ) (μ : Measure (Euclidean n))
    (x : Euclidean n) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r < r₀ → ∃ V : Plane m n,
      μ (ball x r \ {z | infDist (z - x) (V.1 : Set (Euclidean n)) ≤ η * r})
        < ENNReal.ofReal (η * r ^ m) ∧
      ∀ z : Euclidean n, z - x ∈ V.1 → z ∈ ball x r →
        ENNReal.ofReal (a * r ^ m) ≤ μ (ball z (η * r))
def WeaklyLinearlyApproximableAt (m : ℕ) (s : Set (Euclidean n))
    (x : Euclidean n) : Prop :=
  MeasureWeaklyLinearlyApproximableAt m
    ((Measure.hausdorffMeasure (m : ℝ)).restrict s) x
end Preiss
end

-- Preiss.Rectifiability.WeakApproximation.Basic
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem lower_power_bound_of_weakApproximation (μ : Measure (Euclidean n)) (x : Euclidean n)
    (h : MeasureWeaklyLinearlyApproximableAt m μ x) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r) := by
  obtain ⟨a, ha, R, hR, happ⟩ := h 1 zero_lt_one
  refine ⟨a, R, ha, hR, ?_⟩
  intro r hr hlt
  obtain ⟨V, _, hlower⟩ := happ r hr hlt
  simpa only [one_mul] using hlower x (by simp) (mem_ball_self hr)
end Preiss
end
end

-- Preiss.Analysis.MovingSets
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Preiss
variable {X : Type*} [MeasurableSpace X]
theorem measure_le_of_pointwise_eventually_mem (μ : Measure X)
    (s : ℕ → Set X) (t : Set X) {c : ℝ≥0∞}
    (hbound : ∀ᶠ i in atTop, μ (s i) ≤ c)
    (hpoint : ∀ x ∈ t, ∀ᶠ i in atTop, x ∈ s i) :
    μ t ≤ c := by
  let u : ℕ → Set X := fun N ↦ ⋂ i ≥ N, s i
  have hu : Monotone u := by
    intro N M hNM x hx
    exact mem_iInter₂.mpr fun i hMi ↦ mem_iInter₂.mp hx i (hNM.trans hMi)
  have hsub : t ⊆ ⋃ N, u N := by
    intro x hx
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpoint x hx)
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  calc
    μ t ≤ μ (⋃ N, u N) := measure_mono hsub
    _ = ⨆ N, μ (u N) := hu.measure_iUnion
    _ ≤ c := by
      apply iSup_le
      intro N
      have hsubN : u N ⊆ s (max N M) := fun x hx ↦
        mem_iInter₂.mp hx (max N M) (le_max_left _ _)
      exact (measure_mono hsubN).trans (hM _ (le_max_right _ _))
theorem le_measure_of_pointwise_eventually_notMem (μ : Measure X) [IsFiniteMeasure μ]
    (s : ℕ → Set X) (t : Set X) {c : ℝ≥0∞}
    (hsm : ∀ i, NullMeasurableSet (s i) μ)
    (hbound : ∀ᶠ i in atTop, c ≤ μ (s i))
    (hpoint : ∀ x ∉ t, ∀ᶠ i in atTop, x ∉ s i) :
    c ≤ μ t := by
  let u : ℕ → Set X := fun N ↦ ⋃ i ≥ N, s i
  have hu : Antitone u := by
    intro N M hNM x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hNM.trans hi, hxi⟩
  have hum (N : ℕ) : NullMeasurableSet (u N) μ :=
    NullMeasurableSet.iUnion fun i ↦ NullMeasurableSet.iUnion fun _ ↦ hsm i
  have hsub : (⋂ N, u N) ⊆ t := by
    intro x hx
    by_contra hxt
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpoint x hxt)
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (mem_iInter.mp hx N)
    exact hN i hi hxi
  obtain ⟨M, hM⟩ := eventually_atTop.mp hbound
  calc
    c ≤ ⨅ N, μ (u N) := by
      apply le_iInf
      intro N
      have hsubN : s (max N M) ⊆ u N := fun x hx ↦
        mem_iUnion₂.mpr ⟨max N M, le_max_left _ _, hx⟩
      exact (hM _ (le_max_right _ _)).trans (measure_mono hsubN)
    _ = μ (⋂ N, u N) := (hu.measure_iInter hum ⟨0, measure_ne_top μ _⟩).symm
    _ ≤ μ t := measure_mono hsub
end Preiss
end

-- Preiss.Analysis.CompactExhaustion
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Preiss
theorem exists_compact_subset_of_ae_mem_iUnion
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (E : Set X) (hE : MeasurableSet E) (S : ℕ → Set X)
    (hS : ∀ i, MeasurableSet (S i)) (hmono : Monotone S)
    (hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃ i, S i) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ C : Set X, IsCompact C ∧ C ⊆ E ∩ S N ∧ μ (E \ C) < ENNReal.ofReal ε := by
  have hzero : μ (E \ ⋃ i, S i) = 0 := by
    have hz : μ ((⋃ i, S i)ᶜ ∩ E) = 0 := by
      rw [← Measure.restrict_apply (MeasurableSet.iUnion hS).compl]
      exact ae_iff.mp hcover
    simpa only [sdiff_eq, inter_comm] using hz
  let u : ℕ → Set X := fun i ↦ E \ S i
  have hu : Antitone u := by
    intro i j hij x hx
    exact ⟨hx.1, fun hi ↦ hx.2 (hmono hij hi)⟩
  have hum (i : ℕ) : NullMeasurableSet (u i) μ := (hE.diff (hS i)).nullMeasurableSet
  have hlim := tendsto_measure_iInter_atTop hum hu ⟨0, measure_ne_top μ _⟩
  have hi : (⋂ i, u i) = E \ ⋃ i, S i := (sdiff_iUnion E S).symm
  rw [hi, hzero] at hlim
  have hhalf : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hhalf).exists
  obtain ⟨C, hCsub, hCcomp, hC⟩ := (hE.inter (hS N)).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) hhalf.ne'
  refine ⟨N, C, hCcomp, hCsub, ?_⟩
  have hsub : E \ C ⊆ (E \ S N) ∪ ((E ∩ S N) \ C) := by
    rintro x ⟨hxE, hxC⟩
    by_cases hxS : x ∈ S N
    · exact Or.inr ⟨⟨hxE, hxS⟩, hxC⟩
    · exact Or.inl ⟨hxE, hxS⟩
  calc
    μ (E \ C) ≤ μ ((E \ S N) ∪ ((E ∩ S N) \ C)) := measure_mono hsub
    _ ≤ μ (E \ S N) + μ ((E ∩ S N) \ C) := measure_union_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      ENNReal.add_lt_add_of_lt_of_le (measure_ne_top μ _) hN hC.le
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
theorem exists_pos_compact_subset_of_ae_mem_iUnion
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (E : Set X) (hE : MeasurableSet E) (hpos : 0 < μ E) (S : ℕ → Set X)
    (hS : ∀ i, MeasurableSet (S i)) (hmono : Monotone S)
    (hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃ i, S i) :
    ∃ N : ℕ, ∃ C : Set X, IsCompact C ∧ C ⊆ E ∩ S N ∧ 0 < μ C := by
  have heps : 0 < (μ E).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top μ E)
  obtain ⟨N, C, hCcomp, hCsub, herror⟩ :=
    exists_compact_subset_of_ae_mem_iUnion μ E hE S hS hmono hcover heps
  refine ⟨N, C, hCcomp, hCsub, ?_⟩
  by_contra hnot
  have hz : μ C = 0 := le_antisymm (le_of_not_gt hnot) bot_le
  rw [measure_sdiff_null hz, ENNReal.ofReal_toReal (measure_ne_top μ E)] at herror
  exact lt_irrefl _ herror
end Preiss
end

-- Preiss.Rectifiability.WeakApproximation.Uniformization
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def weakApproximationGoodSet (m : ℕ) (μ : Measure (Euclidean n)) (η a R : ℝ) :
    Set (Euclidean n) :=
  {x | ∀ r : ℝ, 0 < r → r < R → ∃ V : Plane m n,
    μ (ball x r \ closedTube x V (η * r)) ≤ ENNReal.ofReal (η * r ^ m) ∧
    ∀ z : Euclidean n, z - x ∈ V.1 → z ∈ ball x r →
      ENNReal.ofReal (a * r ^ m) ≤ μ (closedBall z (η * r))}
theorem weakApproximationGoodSet_mono (μ : Measure (Euclidean n))
    {η a a' R R' : ℝ} (ha : a' ≤ a) (hR : R' ≤ R) :
    weakApproximationGoodSet m μ η a R ⊆ weakApproximationGoodSet m μ η a' R' := by
  intro x hx r hr hrR
  obtain ⟨V, hupper, hlower⟩ := hx r hr (hrR.trans_le hR)
  refine ⟨V, hupper, ?_⟩
  intro z hz hzr
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (pow_nonneg hr.le m))).trans
    (hlower z hz hzr)
theorem isClosed_weakApproximationGoodSet (μ : Measure (Euclidean n))
    [IsFiniteMeasure μ] [μ.Regular] {η a R : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hR : 0 < R) :
    IsClosed (weakApproximationGoodSet m μ η a R) := by
  apply IsSeqClosed.isClosed
  intro x y hx hxy r hr hrR
  choose V hupper hlower using fun i ↦ hx i r hr hrR
  obtain ⟨W, φ, hφ, hVW⟩ := exists_tendsto_planeProjection_subseq V
  have hxy' : Tendsto (fun i ↦ x (φ i)) atTop (𝓝 y) := hxy.comp hφ.tendsto_atTop
  have heval : Continuous (fun p : (Euclidean n →L[ℝ] Euclidean n) × Euclidean n ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine ⟨W, ?_, ?_⟩
  · apply measure_le_of_pointwise_eventually_mem μ
      (fun i ↦ ball (x (φ i)) r \ closedTube (x (φ i)) (V (φ i)) (η * r))
    · exact Eventually.of_forall fun i ↦ hupper (φ i)
    · rintro z ⟨hzball, hztube⟩
      have hzdist : Tendsto (fun i ↦ dist z (x (φ i))) atTop (𝓝 (dist z y)) :=
        tendsto_const_nhds.dist hxy'
      have hsub : Tendsto (fun i ↦ z - x (φ i)) atTop (𝓝 (z - y)) :=
        tendsto_const_nhds.sub hxy'
      have hproj := heval.tendsto (planeProjection W, z - y) |>.comp (hVW.prodMk_nhds hsub)
      have hnorm : Tendsto
          (fun i ↦ ‖(z - x (φ i)) - planeProjection (V (φ i)) (z - x (φ i))‖)
          atTop (𝓝 ‖(z - y) - planeProjection W (z - y)‖) :=
        (hsub.sub hproj).norm
      have hzt : η * r < ‖(z - y) - planeProjection W (z - y)‖ := by
        have hgt : η * r < infDist (z - y) (W.1 : Set (Euclidean n)) := lt_of_not_ge hztube
        simpa only [infDist_submodule_eq_norm_sub_starProjection, planeProjection] using hgt
      filter_upwards [hzdist.eventually_lt_const hzball, hnorm.eventually_const_lt hzt] with i hi1 hi2
      refine ⟨hi1, ?_⟩
      change ¬ infDist (z - x (φ i)) ((V (φ i)).1 : Set (Euclidean n)) ≤ η * r
      rw [infDist_submodule_eq_norm_sub_starProjection]
      exact not_le_of_gt hi2
  · intro z hz hzr
    let z' : ℕ → Euclidean n := fun i ↦ x (φ i) + planeProjection (V (φ i)) (z - y)
    have hfix : planeProjection W (z - y) = z - y :=
      W.1.starProjection_eq_self_iff.mpr hz
    have hproj := heval.tendsto (planeProjection W, z - y) |>.comp
      (hVW.prodMk_nhds (tendsto_const_nhds (x := z - y)))
    have hzz : Tendsto z' atTop (𝓝 z) := by
      have heq : y + planeProjection W (z - y) = z := by rw [hfix]; abel
      simpa only [z', Function.comp_def, heq] using hxy'.add hproj
    have hzd : Tendsto (fun i ↦ dist (z' i) (x (φ i))) atTop (𝓝 (dist z y)) :=
      hzz.dist hxy'
    apply le_measure_of_pointwise_eventually_notMem μ (fun i ↦ closedBall (z' i) (η * r))
    · exact fun i ↦ isClosed_closedBall.measurableSet.nullMeasurableSet
    · filter_upwards [hzd.eventually_lt_const hzr] with i hi
      apply hlower (φ i) (z' i) _ hi
      have heq : z' i - x (φ i) = planeProjection (V (φ i)) (z - y) := by dsimp [z']; abel
      rw [heq]
      exact Submodule.coe_mem ((V (φ i)).1.orthogonalProjectionOnto (z - y))
    · intro w hw
      have hgt : η * r < dist w z := lt_of_not_ge hw
      exact ((tendsto_const_nhds.dist hzz).eventually_const_lt hgt).mono fun i hi ↦
        not_le_of_gt hi
theorem weaklyLinearlyApproximableAt_iff_goodSet_exhaustion
    (μ : Measure (Euclidean n)) (x : Euclidean n) :
    MeasureWeaklyLinearlyApproximableAt m μ x ↔
      ∀ η : ℝ, 0 < η → ∃ N : ℕ, x ∈
        weakApproximationGoodSet m μ η (1 / (N + 1 : ℝ)) (1 / (N + 1 : ℝ)) := by
  constructor
  · intro h η hη
    obtain ⟨a, ha, R, hR, happ⟩ := h η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min ha hR)
    refine ⟨N, ?_⟩
    intro r hr hrN
    obtain ⟨V, hupper, hlower⟩ := happ r hr (hrN.trans (hN.trans_le (min_le_right _ _)))
    refine ⟨V, hupper.le, ?_⟩
    intro z hz hzr
    have hcoef : 1 / (N + 1 : ℝ) ≤ a := (hN.trans_le (min_le_left _ _)).le
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hr.le m))).trans
      ((hlower z hz hzr).trans (measure_mono ball_subset_closedBall))
  · intro h η hη
    obtain ⟨N, hN⟩ := h (η / 2) (half_pos hη)
    refine ⟨1 / (N + 1 : ℝ), by positivity, 1 / (N + 1 : ℝ), by positivity, ?_⟩
    intro r hr hrN
    obtain ⟨V, hupper, hlower⟩ := hN r hr hrN
    refine ⟨V, ?_, ?_⟩
    · have hsub : ball x r \ closedTube x V (η * r) ⊆
          ball x r \ closedTube x V ((η / 2) * r) := by
        rintro z ⟨hz, hzt⟩
        refine ⟨hz, ?_⟩
        intro hsmall
        exact hzt (hsmall.trans (mul_le_mul_of_nonneg_right (half_le_self hη.le) hr.le))
      apply lt_of_le_of_lt ((measure_mono hsub).trans hupper)
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hη (pow_pos hr m))).mpr
        (mul_lt_mul_of_pos_right (half_lt_self hη) (pow_pos hr m))
    · intro z hz hzr
      exact (hlower z hz hzr).trans (measure_mono (closedBall_subset_ball
        (mul_lt_mul_of_pos_right (half_lt_self hη) hr)))
theorem exists_compact_uniform_weakApproximation_subset
    (μ : Measure (Euclidean n)) [IsFiniteMeasure μ] [μ.Regular]
    (E : Set (Euclidean n)) (hE : MeasurableSet E)
    (hw : ∀ᵐ x ∂μ.restrict E, MeasureWeaklyLinearlyApproximableAt m μ x)
    (A : Finset ℝ) (hA : ∀ η ∈ A, 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Set (Euclidean n), IsCompact C ∧ C ⊆ E ∧
      μ (E \ C) < ENNReal.ofReal ε ∧ ∀ η ∈ A, ∃ N : ℕ,
        C ⊆ weakApproximationGoodSet m μ η (1 / (N + 1 : ℝ)) (1 / (N + 1 : ℝ)) := by
  let G : ℝ → ℕ → Set (Euclidean n) := fun η N ↦
    weakApproximationGoodSet m μ η (1 / (N + 1 : ℝ)) (1 / (N + 1 : ℝ))
  have hgmono (η : ℝ) : Monotone (G η) := by
    intro i j hij
    have hh : 1 / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact weakApproximationGoodSet_mono μ hh hh
  let S : ℕ → Set (Euclidean n) := fun N ↦ ⋂ η ∈ A, G η N
  have hSm (N : ℕ) : MeasurableSet (S N) :=
    A.measurableSet_biInter fun η hη ↦
      (isClosed_weakApproximationGoodSet μ (hA η hη) (by positivity) (by positivity)).measurableSet
  have hSmono : Monotone S := by
    intro i j hij x hx
    exact mem_iInter₂.mpr fun η hη ↦ hgmono η hij (mem_iInter₂.mp hx η hη)
  have hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃ N, S N := by
    filter_upwards [hw] with x hx
    have hη (η : ℝ) (hη : η ∈ A) : ∀ᶠ N in atTop, x ∈ G η N := by
      obtain ⟨N, hN⟩ := (weaklyLinearlyApproximableAt_iff_goodSet_exhaustion μ x).mp hx η (hA η hη)
      exact eventually_atTop.mpr ⟨N, fun M hNM ↦ hgmono η hNM hN⟩
    obtain ⟨N, hN⟩ := ((eventually_all_finset A).mpr hη).exists
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
  obtain ⟨N, C, hCcomp, hCsub, hCmeasure⟩ :=
    exists_compact_subset_of_ae_mem_iUnion μ E hE S hSm hSmono hcover hε
  refine ⟨C, hCcomp, fun x hx ↦ (hCsub hx).1, hCmeasure, ?_⟩
  intro η hη
  exact ⟨N, fun x hx ↦ mem_iInter₂.mp (hCsub hx).2 η hη⟩
theorem subset_tube_of_lower_mass_and_small_outside_mass
    (μ : Measure (Euclidean n)) (C : Set (Euclidean n)) (a : Euclidean n)
    (V : Plane m n) {δ η r : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hr : 0 < r)
    (hlower : ∀ z ∈ C, ENNReal.ofReal (δ * (η * r / 2) ^ m) ≤
      μ (ball z (η * r / 2)))
    (herror : μ (ball a (2 * r) \ closedTube a V (η * r / 2)) <
      ENNReal.ofReal (δ * (η * r / 2) ^ m)) :
    C ∩ ball a r ⊆ closedTube a V (η * r) := by
  intro z hz
  by_contra hzt
  have hzdist : η * r < infDist (z - a) (V.1 : Set (Euclidean n)) := lt_of_not_ge hzt
  have hsub : ball z (η * r / 2) ⊆ ball a (2 * r) \ closedTube a V (η * r / 2) := by
    intro w hw
    have hwz : dist w z < η * r / 2 := hw
    have hza : dist z a < r := hz.2
    have hηr : η * r ≤ r := mul_le_of_le_one_left hr.le hη1
    refine ⟨?_, ?_⟩
    · have ht := dist_triangle w z a
      change dist w a < 2 * r
      linarith
    · intro hwt
      have hwdist : infDist (w - a) (V.1 : Set (Euclidean n)) ≤ η * r / 2 := hwt
      have hi := infDist_le_infDist_add_dist (x := z - a) (y := w - a)
        (s := (V.1 : Set (Euclidean n)))
      have hd : dist (z - a) (w - a) = dist z w := by
        simp only [dist_eq_norm]
        congr 1
        abel
      rw [hd, dist_comm z w] at hi
      linarith
  exact (not_lt_of_ge (hlower z hz.1)) ((measure_mono hsub).trans_lt herror)
end Preiss
end
end

-- Preiss.Rectifiability.WeakApproximation.UniformTubes
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
set_option maxHeartbeats 1000000 in
theorem exists_compact_uniform_tubes_subset
    (μ : Measure (Euclidean n)) [IsFiniteMeasure μ] [μ.Regular]
    (C : Set (Euclidean n)) (hC : MeasurableSet C)
    (hw : ∀ᵐ x ∂μ.restrict C, MeasureWeaklyLinearlyApproximableAt m μ x)
    {δ R₀ η ε : ℝ} (hδ : 0 < δ) (hR₀ : 0 < R₀) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε)
    (hlower : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r < R₀ →
      ENNReal.ofReal (δ * r ^ m) ≤ μ (ball x r)) :
    ∃ D : Set (Euclidean n), IsCompact D ∧ D ⊆ C ∧ μ (C \ D) < ENNReal.ofReal ε ∧
      ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ a ∈ D, ∀ s : ℝ, 0 < s → s < R₁ →
        ∃ W : Plane m n, D ∩ ball a (2 * s) ⊆ closedTube a W (η * s) := by
  classical
  let α := min (η / 16) (δ * (η / 2) ^ m / (2 * 4 ^ m))
  have hα : 0 < α := by dsimp [α]; positivity
  have hαη : α ≤ η / 16 := min_le_left _ _
  have hαmass : α * 4 ^ m < δ * (η / 2) ^ m := by
    have hh : α ≤ δ * (η / 2) ^ m / (2 * 4 ^ m) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) * 4 ^ m)).mp hh
    have hpos : 0 < δ * (η / 2) ^ m := by positivity
    nlinarith
  obtain ⟨D, hD, hDC, hsmall, hgood⟩ := exists_compact_uniform_weakApproximation_subset
    μ C hC hw {α} (by
      intro ζ hζ
      have heq : ζ = α := Finset.mem_singleton.mp hζ
      simpa only [heq] using hα) hε
  obtain ⟨N, hDN⟩ := hgood α (by simp)
  let q : ℝ := 1 / (N + 1 : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨D, hD, hDC, hsmall, min (q / 8) R₀, by positivity, ?_⟩
  intro a ha s hs hsR
  have hs8 : s < q / 8 := hsR.trans_le (min_le_left _ _)
  have hsR₀ : s < R₀ := hsR.trans_le (min_le_right _ _)
  obtain ⟨W, hupper, _⟩ := hDN ha (4 * s) (by positivity) (by change 4 * s < q; linarith)
  have herror : μ (ball a (4 * s) \ closedTube a W (η * s / 2)) <
      ENNReal.ofReal (δ * (η * s / 2) ^ m) := by
    have hsub : ball a (4 * s) \ closedTube a W (η * s / 2) ⊆
        ball a (4 * s) \ closedTube a W (α * (4 * s)) := by
      intro x hx
      refine ⟨hx.1, fun hh ↦ hx.2 ?_⟩
      change infDist (x - a) (W.1 : Set (Euclidean n)) ≤ η * s / 2
      change infDist (x - a) (W.1 : Set (Euclidean n)) ≤ α * (4 * s) at hh
      apply hh.trans
      have hh' := mul_le_mul_of_nonneg_right hαη hs.le
      nlinarith
    apply ((measure_mono hsub).trans hupper).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have heq : (η * s / 2) ^ m = (η / 2) ^ m * s ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    rw [heq, mul_pow]
    have hh := mul_lt_mul_of_pos_right hαmass (pow_pos hs m)
    simpa only [mul_assoc] using hh
  have hhalf : (η / 2) * (2 * s) / 2 = η * s / 2 := by ring
  have hfull : (η / 2) * (2 * s) = η * s := by ring
  have htube := subset_tube_of_lower_mass_and_small_outside_mass μ D a W hδ
    (show 0 < η / 2 by positivity) (show η / 2 ≤ 1 by linarith) (show 0 < 2 * s by positivity)
    (fun z hz ↦ by
      rw [hhalf]
      apply hlower z (hDC hz) (η * s / 2) (by positivity)
      have hh := mul_le_mul_of_nonneg_right hη1 hs.le
      linarith)
    (by rw [hhalf, show 2 * (2 * s) = 4 * s by ring]; exact herror)
  refine ⟨W, ?_⟩
  simpa only [hfull] using htube
end Preiss
end
end

-- Preiss.Analysis.CoveringImage
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
theorem measure_image_le_mul_of_ball_image_bounds
    {X Y : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → Y) (C : Set X)
    (K : ℝ≥0∞) (R : ℝ)
    (hlocal : ∀ x ∈ C, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      ν (f '' (C ∩ ball x (5 * r))) ≤ K * μ (ball x r)) :
    ν (f '' C) ≤ K * μ univ := by
  classical
  choose r hrpos hrbound hbound using fun x : C ↦ hlocal x x.property
  obtain ⟨U, _, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball (univ : Set C)
      (fun x : C ↦ (x : X)) r R (fun x _ ↦ hrbound x) 5 (by norm_num)
  have hcount : U.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun x _ ↦ ⟨x, mem_ball_self (hrpos x)⟩)
  letI : Countable U := hcount.to_subtype
  have hpair : Pairwise (fun u v : U ↦ Disjoint
      (ball ((u : C) : X) (r u)) (ball ((v : C) : X) (r v))) := by
    intro u v huv
    exact hdisj u.property v.property (fun hh ↦ huv (Subtype.ext hh))
  have hmass : (∑' u : U, μ (ball ((u : C) : X) (r u))) ≤ μ univ := by
    rw [← measure_iUnion hpair (fun _ ↦ isOpen_ball.measurableSet)]
    exact measure_mono (subset_univ _)
  have hsub : f '' C ⊆ ⋃ u : U, f '' (C ∩ ball ((u : C) : X) (5 * r u)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hij⟩ := hcover (⟨x, hx⟩ : C) (mem_univ _)
    refine mem_iUnion.mpr ⟨⟨j, hj⟩, x, ⟨hx, ?_⟩, rfl⟩
    exact hij (mem_ball_self (hrpos ⟨x, hx⟩))
  calc
    ν (f '' C) ≤ ν (⋃ u : U, f '' (C ∩ ball ((u : C) : X) (5 * r u))) := measure_mono hsub
    _ ≤ ∑' u : U, ν (f '' (C ∩ ball ((u : C) : X) (5 * r u))) := measure_iUnion_le _
    _ ≤ ∑' u : U, K * μ (ball ((u : C) : X) (r u)) :=
      ENNReal.tsum_le_tsum fun u ↦ hbound u
    _ = K * (∑' u : U, μ (ball ((u : C) : X) (r u))) := ENNReal.tsum_mul_left
    _ ≤ K * μ univ := mul_le_mul_of_nonneg_left hmass bot_le
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.ProjectionCovering
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
set_option maxHeartbeats 1500000 in
theorem measure_projection_le_of_uniform_tubes_and_cone_escape (m n : ℕ) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure (Euclidean n)) (C D : Set (Euclidean n))
      (V : Plane m n) (δ R₀ R₁ ε : ℝ), D ⊆ C → 0 < δ → 0 < R₀ → 0 < R₁ →
      0 < ε → ε ≤ 1 →
      (∀ a ∈ D, ∀ r : ℝ, 0 < r → r < R₀ →
        ENNReal.ofReal (δ * r ^ m) ≤ μ (ball a r)) →
      (∀ a ∈ D, ∀ s : ℝ, 0 < s → s < R₁ → ∃ W : Plane m n,
        C ∩ ball a (2 * s) ⊆ closedTube a W ((ε / 100) * s)) →
      (∀ a ∈ D, ∀ r : ℝ, 0 < r → ∃ b ∈ C ∩ ball a r, b ∉ cone a V (1 / ε)) →
      (Measure.hausdorffMeasure (m : ℝ)) (proj V '' D) ≤
        ENNReal.ofReal ((K / δ) * ε) * μ univ := by
  obtain ⟨L, hL, hslab⟩ := hausdorffMeasure_projected_tube_le m n hm
  refine ⟨4 * L * 5 ^ m, by positivity, ?_⟩
  intro μ C D V δ R₀ R₁ ε hDC hδ hR₀ hR₁ hε hε1 hlower htube hescape
  apply measure_image_le_mul_of_ball_image_bounds μ (Measure.hausdorffMeasure (m : ℝ))
    (proj V) D (ENNReal.ofReal (((4 * L * 5 ^ m) / δ) * ε)) 1
  intro a ha
  let t := min 1 (min (R₀ / 2) (R₁ / 20))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨b, hb, hbout⟩ := hescape a ha t ht
  obtain ⟨hba, hP⟩ := norm_projection_lt_of_outside_cone V a b hε hbout
  let r := ‖b - a‖
  have hr : 0 < r := norm_pos_iff.mpr hba
  have hrt : r < t := by simpa only [mem_ball, dist_eq_norm] using hb.2
  have hr1 : r ≤ 1 := hrt.le.trans (min_le_left _ _)
  have hrR₀ : r < R₀ := by
    have hh : t ≤ R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hrR₁ : 10 * r < R₁ := by
    have hh : t ≤ R₁ / 20 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨W, hW⟩ := htube a ha (10 * r) (by positivity) hrR₁
  have hnear : infDist (b - a) (W.1 : Set (Euclidean n)) ≤ (ε / 10) * ‖b - a‖ := by
    have hb' : b ∈ C ∩ ball a (2 * (10 * r)) := by
      refine ⟨hb.1, ?_⟩
      change ‖b - a‖ < 2 * (10 * r)
      dsimp only [r] at hr ⊢
      linarith
    have hh := hW hb'
    change infDist (b - a) (W.1 : Set (Euclidean n)) ≤ (ε / 100) * (10 * r) at hh
    convert hh using 1 <;> dsimp [r] <;> ring
  obtain ⟨w, hw, hnorm, hprojw⟩ := exists_unit_small_projection_of_near_plane V W (b - a)
    hba hε.le (show 0 ≤ ε / 10 by positivity) (by linarith) hnear hP.le
  have hprojw' : ‖proj V w‖ ≤ 3 * ε := hprojw.trans (by linarith)
  have hsub : proj V '' (D ∩ ball a (5 * r)) ⊆
      proj V '' (closedTube a W ((ε / 50) * (5 * r)) ∩ closedBall a (5 * r)) := by
    apply image_mono
    intro x hx
    refine ⟨?_, ball_subset_closedBall hx.2⟩
    have hh := hW ⟨hDC hx.1, ball_subset_ball (show 5 * r ≤ 2 * (10 * r) by linarith) hx.2⟩
    convert hh using 1 <;> ring
  have himage := (measure_mono hsub).trans (hslab V W a w (5 * r) (ε / 50) (3 * ε)
    (by positivity) (by positivity) (by positivity) hw hnorm hprojw')
  have hcoeff : L * (3 * ε + ε / 50) * 5 ^ m ≤ (4 * L * 5 ^ m) * ε := by
    have hh := mul_le_mul_of_nonneg_left (show 3 * ε + ε / 50 ≤ 4 * ε by linarith) hL.le
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (5 : ℝ) ^ m by positivity)
    nlinarith
  have himage' : (Measure.hausdorffMeasure (m : ℝ)) (proj V '' (D ∩ ball a (5 * r))) ≤
      ENNReal.ofReal ((4 * L * 5 ^ m) * ε * r ^ m) := by
    apply himage.trans
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    have hh := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr.le m)
    simpa only [mul_assoc] using hh
  refine ⟨r, hr, hr1, himage'.trans ?_⟩
  have heq : ENNReal.ofReal ((4 * L * 5 ^ m) * ε * r ^ m) =
      ENNReal.ofReal (((4 * L * 5 ^ m) / δ) * ε) * ENNReal.ofReal (δ * r ^ m) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hδ.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hlower a ha r hr hrR₀) bot_le
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.ProjectionNull
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem ae_exists_outside_cone_of_purelyUnrectifiable
    (C : Set (Euclidean n)) (hp : PurelyUnrectifiable m C)
    (V : Plane m n) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᵐ a ∂((Measure.hausdorffMeasure (m : ℝ)).restrict C), ∀ r : ℝ, 0 < r →
      ∃ b ∈ C ∩ ball a r, b ∉ cone a V A := by
  classical
  let B (r : ℝ) : Set (Euclidean n) := {a | ∀ b ∈ C,
    r ≤ dist b a ∨ ‖(b - a) - proj V (b - a)‖ ≤ A * ‖proj V (b - a)‖}
  have hproj : Continuous (proj V) :=
    V.1.subtypeL.continuous.comp V.1.orthogonalProjectionOnto.continuous
  have hBclosed (r : ℝ) : IsClosed (B r) := by
    have hBeq : B r = ⋂ b ∈ C, {a : Euclidean n | r ≤ dist b a} ∪
        {a : Euclidean n | ‖(b - a) - proj V (b - a)‖ ≤ A * ‖proj V (b - a)‖} := by
      ext a
      simp only [B, Set.mem_ofPred_eq, mem_iInter, mem_union]
    rw [hBeq]
    apply isClosed_biInter
    intro b _
    have hpcont := hproj.comp (continuous_const.sub continuous_id :
      Continuous (fun a : Euclidean n ↦ b - a))
    exact (isClosed_le continuous_const (continuous_const.dist continuous_id)).union
      (isClosed_le ((continuous_const.sub continuous_id).sub hpcont).norm
        (continuous_const.mul hpcont.norm))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Euclidean n)
  have : Countable D := hDc.to_subtype
  have hBnull (r : ℝ) (hr : 0 < r) :
      (Measure.hausdorffMeasure (m : ℝ)).restrict C (B r) = 0 := by
    let Z (q : D) := C ∩ B r ∩ ball q.val (r / 4)
    have hZ (q : D) : (Measure.hausdorffMeasure (m : ℝ)) (Z q) = 0 := by
      have hpair : ∀ x ∈ Z q, ∀ y ∈ Z q, y ∈ cone x V A := by
        intro x hx y hy
        have hxq : dist x q.val < r / 4 := hx.2
        have hyq : dist y q.val < r / 4 := hy.2
        have hyx : dist y x < r := by
          have ht := dist_triangle y q.val x
          rw [dist_comm q.val x] at ht
          linarith
        exact (hx.1.2 y hy.1.1).resolve_left (not_le.mpr hyx)
      obtain ⟨f, hf, hsub⟩ := exists_lipschitzGraph_of_pairwise_mem_cone V (Z q) hA hpair
      have hgraph : IsLipschitzGraph m (Set.range (graphMap V f)) := ⟨V, f, hf, rfl⟩
      have hrect := countablyRectifiable_subset_graph hgraph hsub
      have hsubC : Z q ⊆ C ∩ Z q := fun _ hz ↦ ⟨hz.1.1, hz⟩
      exact measure_mono_null hsubC (hp (Z q) hrect)
    rw [Measure.restrict_apply (hBclosed r).measurableSet]
    apply measure_mono_null (t := ⋃ q : D, Z q) ?_ (measure_iUnion_null hZ)
    rintro x ⟨hxB, hxC⟩
    obtain ⟨q, hq, hxq⟩ := hDd.exists_dist_lt x (show 0 < r / 4 by positivity)
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨hxC, hxB⟩, hxq⟩
  have hall : ∀ᵐ a ∂((Measure.hausdorffMeasure (m : ℝ)).restrict C),
      ∀ j : ℕ, a ∉ B (1 / (j + 1 : ℝ)) := by
    apply ae_all_iff.mpr
    intro j
    exact measure_eq_zero_iff_ae_notMem.mp (hBnull _ (by positivity))
  filter_upwards [hall] with a ha
  intro r hr
  by_contra hno
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hr
  apply ha j
  intro b hb
  by_cases hbr : dist b a < 1 / (j + 1 : ℝ)
  · right
    have hc : b ∈ cone a V A := by
      by_contra hnc
      exact hno ⟨b, ⟨hb, hbr.trans hj⟩, hnc⟩
    exact hc
  · exact Or.inl (le_of_not_gt hbr)
set_option maxHeartbeats 1500000 in
theorem measure_projection_eq_zero_of_uniformLower_and_weakApproximation
    (hm : 0 < m) (E C : Set (Euclidean n)) (hE : MeasurableSet E)
    (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞) (hC : MeasurableSet C) (hCE : C ⊆ E)
    (hp : PurelyUnrectifiable m C)
    (hw : ∀ᵐ x ∂((Measure.hausdorffMeasure (m : ℝ)).restrict E).restrict C,
      MeasureWeaklyLinearlyApproximableAt m ((Measure.hausdorffMeasure (m : ℝ)).restrict E) x)
    {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 0 < R₀)
    (hlower : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r < R₀ →
      ENNReal.ofReal (δ * r ^ m) ≤ (Measure.hausdorffMeasure (m : ℝ)).restrict E (ball x r)) :
    ∀ V : Plane m n, (Measure.hausdorffMeasure (m : ℝ)) (proj V '' C) = 0 := by
  classical
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let μ := H.restrict E
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  obtain ⟨K, hK, hcover⟩ := measure_projection_le_of_uniform_tubes_and_cone_escape m n hm
  intro V
  have hLip : LipschitzWith 1 (proj V) := V.1.lipschitzWith_starProjection
  have himage (S : Set (Euclidean n)) : H (proj V '' S) ≤ H S := by
    simpa only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
      hLip.hausdorffMeasure_image_le (d := (m : ℝ)) (by positivity) S
  have hsplit (A B : Set (Euclidean n)) :
      H (proj V '' A) ≤ H (proj V '' B) + H (proj V '' (A \ B)) := by
    have hsub : A ⊆ B ∪ (A \ B) := by
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hx, hxB⟩
    have hh : H (proj V '' A) ≤ H (proj V '' (B ∪ (A \ B))) :=
      measure_mono (image_mono hsub)
    rw [image_union] at hh
    exact hh.trans (measure_union_le _ _)
  have hbound (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
      H (proj V '' C) ≤ ENNReal.ofReal ((K / δ) * e) * μ univ + ENNReal.ofReal e := by
    obtain ⟨D, hD, hDC, hsmall, R₁, hR₁, htube⟩ :=
      exists_compact_uniform_tubes_subset μ C hC hw hδ hR₀
        (show 0 < e / 100 by positivity) (show e / 100 ≤ 1 by linarith) he hlower
    let P : Euclidean n → Prop := fun a ↦ ∀ r : ℝ, 0 < r →
      ∃ b ∈ D ∩ ball a r, b ∉ cone a V (1 / e)
    let A : Set (Euclidean n) := {a | a ∈ D ∧ P a}
    have hAD : A ⊆ D := fun _ ha ↦ ha.1
    have hcone : ∀ᵐ a ∂H.restrict D, P a :=
      ae_exists_outside_cone_of_purelyUnrectifiable D (purelyUnrectifiable_mono hp hDC)
        V (by positivity)
    have hnull : H (D \ A) = 0 := by
      have hh : H {a | ¬(a ∈ D → P a)} = 0 :=
        ae_iff.mp ((ae_restrict_iff' hD.isClosed.measurableSet).mp hcone)
      apply measure_mono_null ?_ hh
      intro a ha hP
      exact ha.2 ⟨ha.1, hP ha.1⟩
    have himagenull : H (proj V '' (D \ A)) = 0 := le_antisymm
      ((himage (D \ A)).trans hnull.le) bot_le
    have hAproj : H (proj V '' A) ≤ ENNReal.ofReal ((K / δ) * e) * μ univ := by
      apply hcover μ D A V δ R₀ R₁ e hAD hδ hR₀ hR₁ he he1
      · intro a ha r hr hrR
        exact hlower a (hDC (hAD ha)) r hr hrR
      · intro a ha s hs hsR
        exact htube a (hAD ha) s hs hsR
      · exact fun a ha ↦ ha.2
    have hDproj : H (proj V '' D) ≤ ENNReal.ofReal ((K / δ) * e) * μ univ := by
      have hh := hsplit D A
      rw [himagenull, add_zero] at hh
      exact hh.trans hAproj
    have hHsmall : H (C \ D) < ENNReal.ofReal e := by
      have heq : μ (C \ D) = H (C \ D) := by
        rw [Measure.restrict_apply (hC.diff hD.isClosed.measurableSet)]
        rw [inter_eq_self_of_subset_left (sdiff_subset.trans hCE)]
      rwa [heq] at hsmall
    exact (hsplit C D).trans (add_le_add hDproj ((himage (C \ D)).trans hHsmall.le))
  apply le_antisymm ?_ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ξ hξ _
  simp only [ENNReal.bot_eq_zero, zero_add]
  change H (proj V '' C) ≤ (ξ : ℝ≥0∞)
  let A : ℝ := (K / δ) * (μ univ).toReal + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let e := min 1 ((ξ : ℝ) / A)
  have hξreal : 0 < (ξ : ℝ) := by exact_mod_cast hξ
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have heξ : A * e ≤ (ξ : ℝ) := by
    have hh : e ≤ (ξ : ℝ) / A := min_le_right _ _
    simpa only [mul_comm] using (le_div_iff₀ hA).mp hh
  have hmass : μ univ = ENNReal.ofReal (μ univ).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
  have heq : ENNReal.ofReal ((K / δ) * e) * μ univ + ENNReal.ofReal e = ENNReal.ofReal (A * e) := by
    rw [hmass, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) he.le]
    congr 1
    dsimp [A]
    ring
  have hh := hbound e he he1
  rw [heq] at hh
  apply hh.trans
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal heξ
theorem measure_projection_eq_zero_of_purelyUnrectifiable_weakApproximation
    (hm : 0 < m) (hmn : m ≤ n) (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞) (hp : PurelyUnrectifiable m E)
    (hw : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), WeaklyLinearlyApproximableAt m E x) :
    ∀ V : Plane m n, (Measure.hausdorffMeasure (m : ℝ)) (proj V '' E) = 0 := by
  classical
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let μ := H.restrict E
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  let q : ℕ → ℝ := fun N ↦ 1 / (N + 1 : ℝ)
  have hq (N : ℕ) : 0 < q N := by dsimp [q]; positivity
  let C : ℕ → Set (Euclidean n) := fun N ↦ E ∩ weakApproximationGoodSet m μ 1 (q N) (q N)
  have hCm (N : ℕ) : MeasurableSet (C N) := hE.inter
    (isClosed_weakApproximationGoodSet μ zero_lt_one (hq N) (hq N)).measurableSet
  have hCE (N : ℕ) : C N ⊆ E := inter_subset_left
  have hprojC (N : ℕ) : ∀ V : Plane m n, H (proj V '' C N) = 0 := by
    apply measure_projection_eq_zero_of_uniformLower_and_weakApproximation hm E (C N) hE hfin
      (hCm N) (hCE N) (purelyUnrectifiable_mono hp (hCE N))
      (ae_restrict_of_ae hw) (show 0 < q N / 2 ^ m by positivity) (hq N)
    intro a ha r hr hrR
    obtain ⟨W, _, hlower⟩ := ha.2 (r / 2) (by positivity) (by linarith)
    have hh := hlower a (by simp) (mem_ball_self (by positivity : 0 < r / 2))
    have hμ := hh.trans (measure_mono (closedBall_subset_ball (show 1 * (r / 2) < r by linarith)))
    convert! hμ using 1 <;> simp only [div_pow] <;> congr 1 <;> ring
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ N, C N := by
    filter_upwards [ae_restrict_mem hE, hw] with x hxE hx
    obtain ⟨N, hN⟩ := (weaklyLinearlyApproximableAt_iff_goodSet_exhaustion μ x).mp hx 1 zero_lt_one
    exact mem_iUnion.mpr ⟨N, hxE, hN⟩
  have hnull : H (E \ ⋃ N, C N) = 0 := by
    have hμnull : μ (E \ ⋃ N, C N) = 0 :=
      measure_mono_null (sdiff_subset_compl _ _) (ae_iff.mp hcover)
    have heq : μ (E \ ⋃ N, C N) = H (E \ ⋃ N, C N) := by
      rw [Measure.restrict_apply (hE.diff (MeasurableSet.iUnion hCm)),
        inter_eq_self_of_subset_left sdiff_subset]
    rwa [heq] at hμnull
  intro V
  have hLip : LipschitzWith 1 (proj V) := V.1.lipschitzWith_starProjection
  have hprojnull : H (proj V '' (E \ ⋃ N, C N)) = 0 := by
    apply le_antisymm ?_ zero_le
    have hh := hLip.hausdorffMeasure_image_le (d := (m : ℝ)) (by positivity) (E \ ⋃ N, C N)
    change H (proj V '' (E \ ⋃ N, C N)) ≤ (1 : ℝ≥0∞) ^ (m : ℝ) * H (E \ ⋃ N, C N) at hh
    simpa only [hnull, mul_zero] using hh
  have hprojUnion : H (proj V '' ⋃ N, C N) = 0 := by
    rw [image_iUnion]
    exact measure_iUnion_null fun N ↦ hprojC N V
  have hsub : E ⊆ (⋃ N, C N) ∪ (E \ ⋃ N, C N) := by
    intro x hx
    by_cases hxC : x ∈ ⋃ N, C N
    · exact Or.inl hxC
    · exact Or.inr ⟨hx, hxC⟩
  apply le_antisymm ?_ zero_le
  have hh : H (proj V '' E) ≤ H (proj V '' ((⋃ N, C N) ∪ (E \ ⋃ N, C N))) :=
    measure_mono (image_mono hsub)
  rw [image_union] at hh
  exact hh.trans ((measure_union_le _ _).trans (by rw [hprojUnion, hprojnull, add_zero]))
end Preiss
end
end

-- Preiss.Rectifiability.WeakApproximation.TwoSided
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def TwoSidedApproximation (m : ℕ) (μ : Measure (Euclidean n))
    (F G : Set (Euclidean n)) (η γ R : ℝ) : Prop :=
  F.Nonempty ∧ ∀ a ∈ G, ∀ r : ℝ, 0 < r → r < R → ∃ V : Plane m n,
    F ∩ ball a (2 * r) ⊆ closedTube a V (η * r) ∧
    (∀ z : Euclidean n, z - a ∈ V.1 → z ∈ ball a r → infDist z F < η * r) ∧
    (∀ z : Euclidean n, z - a ∈ V.1 → z ∈ ball a r →
      ENNReal.ofReal (γ * (η * r) ^ m) ≤ μ (ball z (η * r)))
end Preiss
end
end

-- Preiss.Rectifiability.WeakApproximation.Restriction
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def negligibleDeletionAt (m : ℕ) (μ : Measure (Euclidean n))
    (s : Set (Euclidean n)) (x : Euclidean n) : Prop :=
  Tendsto (fun r : ℝ ↦ μ (ball x (2 * r) \ s) / ENNReal.ofReal (r ^ m))
    (𝓝[>] 0) (𝓝 0)
theorem weakApproximation_restrict_of_negligible_sdiff
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (F : Set (Euclidean n)) (hF : MeasurableSet F) (x : Euclidean n)
    (h : MeasureWeaklyLinearlyApproximableAt m μ x)
    (herr : negligibleDeletionAt m μ F x) :
    MeasureWeaklyLinearlyApproximableAt m (μ.restrict F) x := by
  intro η hη
  let ε : ℝ := min η 1 / 2
  have hε : 0 < ε := half_pos (lt_min hη zero_lt_one)
  have hεmin : ε ≤ min η 1 := half_le_self (le_min hη.le zero_le_one)
  have hεη : ε ≤ η := hεmin.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hεmin.trans (min_le_right _ _)
  obtain ⟨a, ha, R₀, hR₀, happ⟩ := h ε hε
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (ball x (2 * r) \ F) / ENNReal.ofReal (r ^ m) < ENNReal.ofReal (a / 2) :=
    (tendsto_order.mp herr).2 _ (ENNReal.ofReal_pos.mpr (half_pos ha))
  obtain ⟨R₁, hR₁, herror⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨a / 2, half_pos ha, min R₀ R₁, lt_min hR₀ hR₁, ?_⟩
  intro r hr hrR
  obtain ⟨V, hupper, hlower⟩ := happ r hr (hrR.trans_le (min_le_left _ _))
  have hdel : μ (ball x (2 * r) \ F) < ENNReal.ofReal ((a / 2) * r ^ m) := by
    have he := herror ⟨hr, hrR.trans_le (min_le_right _ _)⟩
    have hd : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
    have he' := (ENNReal.div_lt_iff (Or.inl hd) (Or.inl ENNReal.ofReal_ne_top)).mp he
    rwa [← ENNReal.ofReal_mul (half_pos ha).le] at he'
  refine ⟨V, ?_, ?_⟩
  · apply lt_of_le_of_lt (Measure.le_iff'.mp Measure.restrict_le_self _)
    have hsub : ball x r \ {z | infDist (z - x) (V.1 : Set (Euclidean n)) ≤ η * r} ⊆
        ball x r \ {z | infDist (z - x) (V.1 : Set (Euclidean n)) ≤ ε * r} := by
      rintro z ⟨hz, hzt⟩
      refine ⟨hz, ?_⟩
      intro hsmall
      exact hzt (hsmall.trans (mul_le_mul_of_nonneg_right hεη hr.le))
    exact (lt_of_le_of_lt (measure_mono hsub) hupper).trans_le
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεη (pow_nonneg hr.le m)))
  · intro z hz hzx
    by_contra hnot
    have hsmall : μ.restrict F (ball z (η * r)) < ENNReal.ofReal ((a / 2) * r ^ m) :=
      lt_of_not_ge hnot
    have hsub : ball z (ε * r) ⊆ (ball z (η * r) ∩ F) ∪ (ball x (2 * r) \ F) := by
      intro w hw
      by_cases hwF : w ∈ F
      · exact Or.inl ⟨hw.trans_le (mul_le_mul_of_nonneg_right hεη hr.le), hwF⟩
      · refine Or.inr ⟨?_, hwF⟩
        have hwz : dist w z < ε * r := hw
        have hzx' : dist z x < r := hzx
        have hεr : ε * r ≤ r := mul_le_of_le_one_left hr.le hε1
        have ht := dist_triangle w z x
        change dist w x < 2 * r
        linarith
    have hbound : μ (ball z (ε * r)) ≤
        μ.restrict F (ball z (η * r)) + μ (ball x (2 * r) \ F) := by
      rw [Measure.restrict_apply' hF]
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have hsum := ENNReal.add_lt_add hsmall hdel
    have heq : ENNReal.ofReal ((a / 2) * r ^ m) + ENNReal.ofReal ((a / 2) * r ^ m) =
        ENNReal.ofReal (a * r ^ m) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [heq] at hsum
    exact (not_lt_of_ge (hlower z hz hzx)) (hbound.trans_lt hsum)
end Preiss
end
end

-- Preiss.Analysis.HausdorffLowerBound
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [BorelSpace X]
theorem exists_small_cover_of_ball_lower_bound (m : ℕ) (μ : Measure X)
    (A U : Set X) (hU : IsOpen U) (hAU : A ⊆ U)
    (a R ε : ℝ) (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε)
    (hbound : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) :
    ∃ u : Set (X × ℝ), u.Countable ∧
      (∀ b ∈ u, ediam (ball b.1 (5 * b.2)) ≤ ENNReal.ofReal ε) ∧
      A ⊆ ⋃ b ∈ u, ball b.1 (5 * b.2) ∧
      (∑' b : u, ediam (ball b.1.1 (5 * b.1.2)) ^ (m : ℝ)) ≤
        ENNReal.ofReal (10 ^ m / a) * μ U := by
  classical
  let T : Set (X × ℝ) := {b | b.1 ∈ A ∧ 0 < b.2 ∧ b.2 < R ∧
    b.2 < ε / 10 ∧ ball b.1 b.2 ⊆ U}
  obtain ⟨u, huT, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T Prod.fst Prod.snd
      (ε / 10) (fun b hb => hb.2.2.2.1.le) 5 (by norm_num)
  have huc : u.Countable := hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun b hb => ⟨b.1, mem_ball_self (huT hb).2.1⟩)
  letI : Countable u := huc.to_subtype
  have hd (b : X × ℝ) (hb : b ∈ u) :
      ediam (ball b.1 (5 * b.2)) ≤ ENNReal.ofReal (10 * b.2) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    calc
      dist x y ≤ dist x b.1 + dist y b.1 := dist_triangle_right _ _ _
      _ ≤ 10 * b.2 := by linarith
  refine ⟨u, huc, ?_, ?_, ?_⟩
  · intro b hb
    exact (hd b hb).trans (ENNReal.ofReal_le_ofReal (by linarith [(huT hb).2.2.2.1]))
  · intro x hx
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x (hAU hx)
    let r := min (min R δ) (ε / 10) / 2
    have hmin : 0 < min (min R δ) (ε / 10) := by positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : r < R := by
      have := min_le_left (min R δ) (ε / 10)
      have := min_le_left R δ
      dsimp [r]
      linarith
    have hrε : r < ε / 10 := by
      have := min_le_right (min R δ) (ε / 10)
      dsimp [r]
      linarith
    have hrδ : r ≤ δ := by
      have := min_le_left (min R δ) (ε / 10)
      have := min_le_right R δ
      dsimp [r]
      linarith
    have hxT : (x, r) ∈ T := ⟨hx, hr, hrR, hrε, (ball_subset_ball hrδ).trans hδU⟩
    obtain ⟨b, hb, hxb⟩ := hcover (x, r) hxT
    exact mem_iUnion₂.mpr ⟨b, hb, hxb (mem_ball_self hr)⟩
  · have hcost (b : u) : ediam (ball b.1.1 (5 * b.1.2)) ^ (m : ℝ) ≤
        ENNReal.ofReal (10 ^ m / a) * μ (ball b.1.1 b.1.2) := by
      have hb := huT b.property
      have hrpos : 0 < b.1.2 := hb.2.1
      calc
        _ ≤ ENNReal.ofReal (10 * b.1.2) ^ (m : ℝ) :=
          ENNReal.rpow_le_rpow (hd b.1 b.property) (Nat.cast_nonneg m)
        _ = ENNReal.ofReal ((10 * b.1.2) ^ m) := by
          rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
        _ = ENNReal.ofReal (10 ^ m / a) * ENNReal.ofReal (a * b.1.2 ^ m) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hbound _ hb.1 _ hb.2.1 hb.2.2.1) bot_le
    have hsum : (∑' b : u, μ (ball b.1.1 b.1.2)) =
        μ (⋃ b : u, ball b.1.1 b.1.2) := by
      symm
      apply measure_iUnion
      · intro b c hbc
        exact hdisj b.property c.property (fun heq => hbc (Subtype.ext heq))
      · intro b
        exact measurableSet_ball
    calc
      _ ≤ ∑' b : u, ENNReal.ofReal (10 ^ m / a) * μ (ball b.1.1 b.1.2) :=
        ENNReal.tsum_le_tsum hcost
      _ = ENNReal.ofReal (10 ^ m / a) * μ (⋃ b : u, ball b.1.1 b.1.2) := by
        rw [ENNReal.tsum_mul_left, hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (measure_mono (iUnion_subset fun b => (huT b.property).2.2.2.2)) bot_le
theorem hausdorff_le_open_mass_of_ball_lower_bound (m : ℕ) (μ : Measure X)
    (A U : Set X) (hU : IsOpen U) (hAU : A ⊆ U)
    (a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hbound : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) :
    (Measure.hausdorffMeasure (m : ℝ)) A ≤ ENNReal.ofReal (10 ^ m / a) * μ U := by
  classical
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  choose u huc hd hcover hsum using fun j =>
    exists_small_cover_of_ball_lower_bound m μ A U hU hAU a R (δ j) ha hR (hδ j) hbound
  letI (j : ℕ) : Countable (u j) := (huc j).to_subtype
  have hδlim : Tendsto (fun j => ENNReal.ofReal (δ j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, δ, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto δ atTop (𝓝 0))
  have hH := Measure.hausdorffMeasure_le_liminf_tsum (m : ℝ) A
    (fun j => ENNReal.ofReal (δ j)) hδlim
    (fun j (b : u j) => ball b.1.1 (5 * b.1.2))
    (Filter.Eventually.of_forall fun j b => hd j b.1 b.property)
    (Filter.Eventually.of_forall fun j => by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcover j hx)
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb⟩)
  exact hH.trans (liminf_le_of_frequently_le' (Filter.Eventually.of_forall hsum).frequently)
theorem hausdorff_le_measure_of_uniform_ball_lower_bound (m : ℕ) (μ : Measure X)
    [μ.OuterRegular] (A : Set X) (a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hbound : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) :
    (Measure.hausdorffMeasure (m : ℝ)) A ≤ ENNReal.ofReal (10 ^ m / a) * μ A := by
  have hc : ENNReal.ofReal (10 ^ m / a) ≠ 0 := by positivity
  rw [A.measure_eq_iInf_isOpen μ]
  simp only [ENNReal.mul_iInf_of_ne hc ENNReal.ofReal_ne_top]
  refine le_iInf fun U => le_iInf fun hAU => le_iInf fun hU => ?_
  exact hausdorff_le_open_mass_of_ball_lower_bound m μ A U hU hAU a R ha hR hbound
theorem hausdorff_restrict_le_measure_of_uniform_ball_lower_bound
    (m : ℕ) (μ : Measure X) [μ.OuterRegular] (S : Set X) (hS : MeasurableSet S)
    (a R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hbound : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) :
    (Measure.hausdorffMeasure (m : ℝ)).restrict S ≤ ENNReal.ofReal (10 ^ m / a) • μ.restrict S := by
  apply Measure.le_iff'.mpr
  intro t
  simp only [Measure.restrict_apply' hS, Measure.smul_apply, smul_eq_mul]
  exact hausdorff_le_measure_of_uniform_ball_lower_bound m μ (t ∩ S) a R ha hR
    (fun x hx => hbound x hx.2)
end Preiss
end

-- Preiss.Analysis.HausdorffComparison
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem measure_le_smul_hausdorff_of_diameter_bound (m : ℕ) (μ : Measure X)
    (c ε : ℝ≥0∞) (hc : c ≠ 0) (hctop : c ≠ ∞) (hε : 0 < ε)
    (h : ∀ t : Set X, ediam t ≤ ε → μ t ≤ c * ediam t ^ (m : ℝ)) :
    μ ≤ c • Measure.hausdorffMeasure (m : ℝ) := by
  have hn : c⁻¹ • μ ≤ Measure.hausdorffMeasure (m : ℝ) := by
    apply Measure.le_hausdorffMeasure (m : ℝ) (c⁻¹ • μ) ε hε
    intro t ht
    simp only [Measure.smul_apply, smul_eq_mul]
    calc
      c⁻¹ * μ t ≤ c⁻¹ * (c * ediam t ^ (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (h t ht) bot_le
      _ = ediam t ^ (m : ℝ) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc hctop, one_mul]
  apply Measure.le_iff'.mpr
  intro t
  have ht := mul_le_mul_of_nonneg_left (Measure.le_iff'.mp hn t) (show 0 ≤ c from bot_le)
  simpa only [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hc hctop, one_mul] using ht
theorem measure_restrict_le_hausdorff_of_uniform_ball_upper_bound
    (m : ℕ) (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (b R : ℝ) (hb : 0 < b) (hR : 0 < R)
    (hball : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < R →
      μ (ball x r) ≤ ENNReal.ofReal (b * r ^ m)) :
    μ.restrict S ≤ ENNReal.ofReal b • (Measure.hausdorffMeasure (m : ℝ)).restrict S := by
  have hglobal : μ.restrict S ≤ ENNReal.ofReal b • Measure.hausdorffMeasure (m : ℝ) := by
    apply measure_le_smul_hausdorff_of_diameter_bound m (μ.restrict S)
      (ENNReal.ofReal b) (ENNReal.ofReal (R / 2))
      (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top (by positivity)
    intro t ht
    rw [Measure.restrict_apply' hS]
    rcases (t ∩ S).eq_empty_or_nonempty with hempty | ⟨x, hxt, hxS⟩
    · simp [hempty]
    have hfinite : ediam t ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
    have hdR : diam t < R := by
      have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rw [ENNReal.toReal_ofReal (by positivity)] at hd
      change diam t ≤ R / 2 at hd
      linarith
    have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (b * r ^ m))
        (𝓝[>] (diam t)) (𝓝 (ENNReal.ofReal (b * diam t ^ m))) := by
      have hc : Continuous (fun r : ℝ => ENNReal.ofReal (b * r ^ m)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow m))
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hbound : μ (t ∩ S) ≤ ENNReal.ofReal (b * diam t ^ m) := by
      apply ge_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsGT hdR] with r hrange
      have hr : 0 < r := lt_of_le_of_lt diam_nonneg hrange.1
      exact (measure_mono (fun y hy =>
        (dist_le_diam_of_mem' hfinite hy.1 hxt).trans_lt hrange.1)).trans
        (hball x hxS r hr hrange.2)
    have heq : ENNReal.ofReal (b * diam t ^ m) =
        ENNReal.ofReal b * ediam t ^ (m : ℝ) := by
      rw [ENNReal.ofReal_mul hb.le, ENNReal.ofReal_pow diam_nonneg,
        diam, ENNReal.ofReal_toReal hfinite, ENNReal.rpow_natCast]
    exact hbound.trans_eq heq
  simpa only [Measure.restrict_restrict hS, inter_self, Measure.restrict_smul] using
    Measure.restrict_mono_measure hglobal S
end Preiss
end

-- Preiss.Density.PowerComparison
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
def UpperPowerBoundAt (m : ℕ) (μ : Measure (Euclidean n)) (x : Euclidean n) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
    μ (ball x r) ≤ ENNReal.ofReal (C * r ^ m)
theorem measure_restrict_le_hausdorff_of_ball_bounds (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
      (S : Set (Euclidean n)) (b R : ℝ), MeasurableSet S → 0 < b → 0 < R →
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → r < R → μ (ball x r) ≤ ENNReal.ofReal (b * r ^ m)) →
      μ.restrict S ≤ ENNReal.ofReal (C * b) • ((Measure.hausdorffMeasure (m : ℝ))).restrict S := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro μ _ S b R hS hb hR hball
  simpa only [one_mul] using
    measure_restrict_le_hausdorff_of_uniform_ball_upper_bound m μ S hS b R hb hR hball
theorem hausdorff_restrict_le_measure_of_ball_bounds (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
      (S : Set (Euclidean n)) (a R : ℝ), MeasurableSet S → 0 < a → 0 < R →
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → r < R → ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) →
      ((Measure.hausdorffMeasure (m : ℝ))).restrict S ≤ ENNReal.ofReal (C / a) • μ.restrict S := by
  refine ⟨10 ^ m, by positivity, ?_⟩
  intro μ _ S a R hS ha hR hball
  exact hausdorff_restrict_le_measure_of_uniform_ball_lower_bound m μ S hS a R ha hR hball
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.Packing
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
structure HoleFamily (V : Plane m n) (K : Set (Euclidean n))
    (a : Euclidean n) (σ η : ℝ) where
  active : Set ℕ
  center : ℕ → Euclidean n
  radius : ℕ → ℝ
  center_mem : ∀ i ∈ active, center i ∈ V.1
  center_near : ∀ i ∈ active, center i ∈ ball (proj V a) (σ / 4)
  center_out : ∀ i ∈ active, center i ∉ K
  radius_eq : ∀ i ∈ active, radius i = infDist (center i) K
  radius_pos : ∀ i ∈ active, 0 < radius i
  radius_le : ∀ i ∈ active, radius i ≤ η * σ
  disjoint : active.Pairwise (fun i j ↦ Disjoint
    (ball (center i) (4 * radius i) ∩ (V.1 : Set (Euclidean n)))
    (ball (center j) (4 * radius j) ∩ (V.1 : Set (Euclidean n))))
  cover : (ball (proj V a) (σ / 4) ∩ (V.1 : Set (Euclidean n))) \ K ⊆
    ⋃ i ∈ active, ball (center i) (20 * radius i)
set_option maxHeartbeats 800000 in
theorem exists_holeFamily_of_compact (V : Plane m n) (K : Set (Euclidean n))
    (a : Euclidean n) {σ η : ℝ} (hK : IsCompact K) (hKn : K.Nonempty)
    (hσ : 0 < σ) (hη : 0 < η)
    (hclose : ∀ p : Euclidean n, p ∈ V.1 → p ∈ ball (proj V a) σ →
      infDist p K ≤ η * σ) : Nonempty (HoleFamily V K a σ η) := by
  classical
  let S : Set V.1 := {p | (p : Euclidean n) ∈ ball (proj V a) (σ / 4) ∧
    (p : Euclidean n) ∉ K}
  let r : V.1 → ℝ := fun p ↦ 4 * infDist (p : Euclidean n) K
  have hrpos (p : V.1) (hp : p ∈ S) : 0 < r p := by
    dsimp [r]
    exact mul_pos (by norm_num) ((hK.isClosed.notMem_iff_infDist_pos hKn).mp hp.2)
  have hrbound (p : V.1) (hp : p ∈ S) : r p ≤ 4 * (η * σ) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hclose p p.property (ball_subset_ball (by linarith) hp.1)
  obtain ⟨U, hUS, hdisj, hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball S id r (4 * (η * σ))
      hrbound 5 (by norm_num)
  have hcount : U.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun p hp ↦ ⟨p, mem_ball_self (hrpos p (hUS hp))⟩)
  letI : Countable U := hcount.to_subtype
  letI : Encodable U := Encodable.ofCountable U
  let f : ℕ → V.1 := fun i ↦ ((Encodable.decode (α := U) i).map Subtype.val).getD 0
  have hfe (u : U) : f (Encodable.encode u) = (u : V.1) := by simp [f]
  let A : Set ℕ := range (Encodable.encode : U → ℕ)
  let c : ℕ → Euclidean n := fun i ↦ f i
  let ρ : ℕ → ℝ := fun i ↦ infDist (c i) K
  have hce (u : U) : c (Encodable.encode u) = ((u : V.1) : Euclidean n) := by
    dsimp [c]; rw [hfe]
  refine ⟨{
    active := A
    center := c
    radius := ρ
    center_mem := fun i _ ↦ (f i).property
    center_near := ?_
    center_out := ?_
    radius_eq := fun _ _ ↦ rfl
    radius_pos := ?_
    radius_le := ?_
    disjoint := ?_
    cover := ?_
  }⟩
  · rintro i ⟨u, rfl⟩
    rw [hce]
    exact (hUS u.property).1
  · rintro i ⟨u, rfl⟩
    rw [hce]
    exact (hUS u.property).2
  · rintro i ⟨u, rfl⟩
    dsimp [ρ]
    rw [hce]
    exact (hK.isClosed.notMem_iff_infDist_pos hKn).mp (hUS u.property).2
  · rintro i ⟨u, rfl⟩
    dsimp [ρ]
    rw [hce]
    exact hclose u u.val.property (ball_subset_ball (by linarith) (hUS u.property).1)
  · rintro i ⟨u, rfl⟩ j ⟨v, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    have huv : (u : V.1) ≠ (v : V.1) := by
      intro heq
      exact hne (congrArg Encodable.encode (Subtype.ext heq))
    have hh := hdisj u.property v.property huv
    have hx1 : (⟨x, hxu.2⟩ : V.1) ∈ ball (u : V.1) (r u) := by
      change dist x (u : Euclidean n) < r u
      simpa only [ρ, hce, r, mem_ball] using hxu.1
    have hx2 : (⟨x, hxu.2⟩ : V.1) ∈ ball (v : V.1) (r v) := by
      change dist x (v : Euclidean n) < r v
      simpa only [ρ, hce, r, mem_ball] using hxv.1
    exact Set.disjoint_left.mp hh hx1 hx2
  · intro x hx
    let p : V.1 := ⟨x, hx.1.2⟩
    have hp : p ∈ S := ⟨hx.1.1, hx.2⟩
    obtain ⟨v, hvU, hv⟩ := hcover p hp
    have hmem := hv (mem_ball_self (hrpos p hp))
    refine mem_iUnion.mpr ⟨Encodable.encode (⟨v, hvU⟩ : U), mem_iUnion.mpr ⟨⟨⟨v, hvU⟩, rfl⟩, ?_⟩⟩
    change dist x (c (Encodable.encode (⟨v, hvU⟩ : U))) <
      20 * infDist (c (Encodable.encode (⟨v, hvU⟩ : U))) K
    rw [hce (⟨v, hvU⟩ : U)]
    change dist x (v : Euclidean n) < 5 * (4 * infDist (v : Euclidean n) K) at hmem
    linarith
set_option maxHeartbeats 800000 in
theorem holeFamily_mass_lower_bound (V : Plane m n) (K : Set (Euclidean n))
    (a : Euclidean n) {σ η b : ℝ} (hσ : 0 < σ) (hb : 0 < b)
    (hKnull : (Measure.hausdorffMeasure (m : ℝ)) K = 0)
    (hball : ∀ x : Euclidean n, x ∈ V.1 → ∀ r : ℝ, 0 < r →
      (Measure.hausdorffMeasure (m : ℝ)).restrict (V.1 : Set (Euclidean n)) (ball x r) =
        ENNReal.ofReal (b * r ^ m)) (d : HoleFamily V K a σ η) :
    ENNReal.ofReal ((1 / 80 ^ m) * σ ^ m) ≤
      ∑' i : d.active, ENNReal.ofReal (d.radius i ^ m) := by
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let μ := H.restrict (V.1 : Set (Euclidean n))
  have hμK : μ K = 0 := le_antisymm ((Measure.restrict_le_self K).trans hKnull.le) bot_le
  have hVa : proj V a ∈ V.1 := (V.1.orthogonalProjectionOnto a).property
  have hmass : ENNReal.ofReal (b * (σ / 4) ^ m) =
      μ ((ball (proj V a) (σ / 4) ∩ (V.1 : Set (Euclidean n))) \ K) := by
    rw [measure_sdiff_null hμK]
    have hV : MeasurableSet (V.1 : Set (Euclidean n)) := V.1.closed_of_finiteDimensional.measurableSet
    have heq : μ (ball (proj V a) (σ / 4) ∩ (V.1 : Set (Euclidean n))) =
        μ (ball (proj V a) (σ / 4)) := by
      dsimp [μ]
      rw [Measure.restrict_apply (isOpen_ball.measurableSet.inter hV),
        Measure.restrict_apply isOpen_ball.measurableSet]
      simp only [inter_assoc, inter_self]
    rw [heq]
    exact (hball _ hVa _ (by positivity)).symm
  have hsum : ENNReal.ofReal (b * (σ / 4) ^ m) ≤
      ∑' i : d.active, ENNReal.ofReal (b * (20 * d.radius i) ^ m) := by
    rw [hmass]
    calc
      μ ((ball (proj V a) (σ / 4) ∩ (V.1 : Set (Euclidean n))) \ K) ≤
          μ (⋃ i : d.active, ball (d.center i) (20 * d.radius i)) := by
        apply measure_mono
        simpa only [iUnion_subtype] using d.cover
      _ ≤ ∑' i : d.active, μ (ball (d.center i) (20 * d.radius i)) := measure_iUnion_le _
      _ = _ := tsum_congr fun i ↦ hball _ (d.center_mem i i.property) _
        (mul_pos (by norm_num) (d.radius_pos i i.property))
  let A : ℝ≥0∞ := ENNReal.ofReal (b * 20 ^ m)
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hAtop : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hleft : ENNReal.ofReal (b * (σ / 4) ^ m) =
      A * ENNReal.ofReal ((1 / 80 ^ m) * σ ^ m) := by
    dsimp [A]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have heq : (80 : ℝ) ^ m = 20 ^ m * 4 ^ m := by rw [← mul_pow]; norm_num
    rw [div_pow, heq]
    field_simp
  have hright : (∑' i : d.active, ENNReal.ofReal (b * (20 * d.radius i) ^ m)) =
      A * (∑' i : d.active, ENNReal.ofReal (d.radius i ^ m)) := by
    simp only [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (show 0 ≤ b * 20 ^ m by positivity),
      ENNReal.tsum_mul_left, A]
  rw [hleft, hright] at hsum
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ A⁻¹ from bot_le)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hA0 hAtop, one_mul] using hh
theorem HoleFamily.disjoint_cylinders {V : Plane m n} {K : Set (Euclidean n)}
    {a : Euclidean n} {σ η : ℝ} (d : HoleFamily V K a σ η)
    {i j : ℕ} (hi : i ∈ d.active) (hj : j ∈ d.active) (hij : i ≠ j) :
    Disjoint {x | dist (proj V x) (d.center i) < 4 * d.radius i}
      {x | dist (proj V x) (d.center j) < 4 * d.radius j} := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hp : proj V x ∈ V.1 := (V.1.orthogonalProjectionOnto x).property
  exact Set.disjoint_left.mp (d.disjoint hi hj hij) ⟨hxi, hp⟩ ⟨hxj, hp⟩
theorem exists_projection_hole_disk_family (m n : ℕ) (hm : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Plane m n) (K : Set (Euclidean n))
      (a : Euclidean n) (σ η : ℝ), IsCompact K → K.Nonempty →
      K ⊆ (V.1 : Set (Euclidean n)) → (Measure.hausdorffMeasure (m : ℝ)) K = 0 → 0 < σ → 0 < η → η < 1 →
      (∀ p : Euclidean n, p ∈ V.1 → p ∈ ball (proj V a) σ → infDist p K ≤ η * σ) →
      ∃ d : HoleFamily V K a σ η,
        ENNReal.ofReal (c * σ ^ m) ≤ ∑' i : d.active, ENNReal.ofReal (d.radius i ^ m) := by
  refine ⟨1 / 80 ^ m, by positivity, ?_⟩
  intro V K a σ η hK hKn hKV hKnull hσ hη hη1 hclose
  obtain ⟨d⟩ := exists_holeFamily_of_compact V K a hK hKn hσ hη hclose
  obtain ⟨b, hb, hball⟩ := planeMeasure_ball_and_sphere V hm
  refine ⟨d, holeFamily_mass_lower_bound V K a hσ hb hKnull ?_ d⟩
  intro x hx r hr
  exact (hball x hx r hr).1
theorem mem_half_ball_of_tube_and_projected_distance
    (V : Plane m n) (a z p : Euclidean n) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : β < 1 / 8)
    (htube : infDist (z - a) (V.1 : Set (Euclidean n)) ≤ β * σ)
    (hp : p ∈ ball (proj V a) (σ / 4))
    (hd : dist (proj V z) p ≤ β * σ) : z ∈ ball a (σ / 2) := by
  have hres : ‖(z - a) - proj V (z - a)‖ =
      infDist (z - a) (V.1 : Set (Euclidean n)) := by
    change ‖(z - a) - V.1.starProjection (z - a)‖ = _
    rw [Submodule.starProjection_minimal, infDist_eq_iInf]
    rfl
  have hpnorm : ‖proj V (z - a)‖ = dist (proj V z) (proj V a) := by
    change ‖V.1.starProjection (z - a)‖ =
      dist (V.1.starProjection z) (V.1.starProjection a)
    rw [map_sub, dist_eq_norm]
  have hnorm : ‖z - a‖ ≤ ‖(z - a) - proj V (z - a)‖ + ‖proj V (z - a)‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((z - a) - proj V (z - a)) (proj V (z - a))
  rw [hres, hpnorm] at hnorm
  have htri := dist_triangle (proj V z) p (proj V a)
  have hp' : dist p (proj V a) < σ / 4 := hp
  have hsmall : β * σ < σ / 8 := by nlinarith
  show dist z a < σ / 2
  rw [dist_eq_norm]
  linarith
theorem projected_distance_le_of_lower_mass (μ : Measure (Euclidean n))
    (V : Plane m n) (G : Set (Euclidean n)) (a p : Euclidean n) {σ η b : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hη1 : η < 1) (hp : p - a ∈ V.1)
    (hnear : p ∈ ball a σ)
    (hlower : ENNReal.ofReal b ≤ μ (ball p (η * σ)))
    (herror : μ (ball a (2 * σ) \ G) < ENNReal.ofReal b) :
    infDist (proj V p) (proj V '' (G ∩ closedBall a (2 * σ))) ≤ η * σ := by
  have hησ : η * σ < σ := mul_lt_of_lt_one_left hσ hη1
  have hball : ball p (η * σ) ⊆ ball a (2 * σ) := by
    intro q hq
    have hqp : dist q p < η * σ := hq
    have hpa : dist p a < σ := hnear
    have hh := dist_triangle q p a
    change dist q a < 2 * σ
    linarith
  have hnonempty : (ball p (η * σ) ∩ G).Nonempty := by
    by_contra hnone
    have hsub : ball p (η * σ) ⊆ ball a (2 * σ) \ G := by
      intro q hq
      exact ⟨hball hq, fun hqG ↦ hnone ⟨q, hq, hqG⟩⟩
    exact (not_lt_of_ge hlower) ((measure_mono hsub).trans_lt herror)
  obtain ⟨q, hqp, hqG⟩ := hnonempty
  have hqimage : proj V q ∈ proj V '' (G ∩ closedBall a (2 * σ)) :=
    ⟨q, ⟨hqG, ball_subset_closedBall (hball hqp)⟩, rfl⟩
  have hdist : dist (proj V p) (proj V q) ≤ dist p q := by
    change dist (V.1.starProjection p) (V.1.starProjection q) ≤ dist p q
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact V.1.norm_starProjection_apply_le (p - q)
  have hdistpq : dist p q < η * σ := by simpa only [mem_ball, dist_comm] using hqp
  exact ((infDist_le_dist_of_mem hqimage).trans hdist).trans hdistpq.le
theorem tsum_hole_radii_bad_indices_le (μ : Measure (Euclidean n))
    (J : Set ℕ) (ρ : ℕ → ℝ) (A : ℕ → Set (Euclidean n))
    (D : Set (Euclidean n)) {δ t σ : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hσ : 0 < σ)
    (hA : ∀ i ∈ J, MeasurableSet (A i))
    (hdisj : J.Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hsub : ∀ i ∈ J, A i ⊆ D)
    (hlower : ∀ i ∈ J, ENNReal.ofReal (δ * ρ i ^ m / 2 ^ m) ≤ μ (A i))
    (hρ : ∀ i ∈ J, 0 ≤ ρ i) (hD : μ D ≤ ENNReal.ofReal (t * σ ^ m)) :
    (∑' i : J, ENNReal.ofReal (ρ i ^ m)) ≤
      ENNReal.ofReal ((2 ^ m / δ) * t * σ ^ m) := by
  have hpair : Pairwise (fun i j : J ↦ Disjoint (A i) (A j)) := by
    intro i j hij
    exact hdisj i.property j.property (fun hh ↦ hij (Subtype.ext hh))
  have hmeasure : (∑' i : J, μ (A i)) ≤ μ D := by
    rw [← measure_iUnion hpair (fun i : J ↦ hA i i.property)]
    exact measure_mono (iUnion_subset fun i : J ↦ hsub i i.property)
  have hcoeff (i : J) : ENNReal.ofReal (ρ i ^ m) ≤
      ENNReal.ofReal (2 ^ m / δ) * μ (A i) := by
    calc
      ENNReal.ofReal (ρ i ^ m) =
          ENNReal.ofReal ((2 ^ m / δ) * (δ * ρ i ^ m / 2 ^ m)) := by
        congr 1
        field_simp [hδ.ne']
      _ = ENNReal.ofReal (2 ^ m / δ) * ENNReal.ofReal (δ * ρ i ^ m / 2 ^ m) :=
        ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (2 ^ m / δ) * μ (A i) :=
        mul_le_mul_of_nonneg_left (hlower i i.property) bot_le
  calc
    (∑' i : J, ENNReal.ofReal (ρ i ^ m)) ≤
        ∑' i : J, ENNReal.ofReal (2 ^ m / δ) * μ (A i) := ENNReal.tsum_le_tsum hcoeff
    _ = ENNReal.ofReal (2 ^ m / δ) * ∑' i : J, μ (A i) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (2 ^ m / δ) * μ D := mul_le_mul_of_nonneg_left hmeasure bot_le
    _ ≤ ENNReal.ofReal (2 ^ m / δ) * ENNReal.ofReal (t * σ ^ m) :=
      mul_le_mul_of_nonneg_left hD bot_le
    _ = ENNReal.ofReal ((2 ^ m / δ) * t * σ ^ m) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
set_option maxHeartbeats 800000 in
theorem exists_column_disjoint_balls :
    ∃ c η₀ : ℝ, 0 < c ∧ 0 < η₀ ∧ ∀ (m n : ℕ) (V W : Plane m n)
      (F : Set (Euclidean n)) (a z p w : Euclidean n) (ρ σ η : ℝ),
      F.Nonempty → 0 < ρ → 0 < σ → 0 < η → η < η₀ → ρ ≤ η * σ →
      z ∈ ball a (σ / 2) → dist (proj V z) p = ρ →
      w ∈ W.1 → ‖w‖ = 1 → ‖proj V w‖ ≤ 32 * η →
      (∀ y : Euclidean n, y - z ∈ W.1 → y ∈ ball z (ρ / (8 * η)) →
        infDist y F < ρ / 8) →
      ∃ Q : Finset (Euclidean n),
        c / η ≤ (Q.card : ℝ) ∧ (↑Q : Set (Euclidean n)) ⊆ F ∧
        (↑Q : Set (Euclidean n)).Pairwise (fun u v ↦ Disjoint
          (ball u (ρ / 8)) (ball v (ρ / 8))) ∧
        ∀ q ∈ Q, ball q (ρ / 8) ⊆ cylinder V p (4 * ρ) ∩ ball a σ := by
  classical
  refine ⟨1 / 32, 1 / 32, by norm_num, by norm_num, ?_⟩
  intro m n V W F a z p w ρ σ η hF hρ hσ hη hηsmall hρσ hz hd hw hnorm hproj happ
  let N : ℕ := ⌈1 / (32 * η)⌉₊
  have hx : 1 < 1 / (32 * η) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hNlow : 1 / (32 * η) ≤ (N : ℝ) := Nat.le_ceil _
  have hNhigh : (N : ℝ) < 1 / (16 * η) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 1 / (32 * η) by positivity)
    dsimp [N]
    have heq : 1 / (16 * η) = 2 * (1 / (32 * η)) := by field_simp; ring
    rw [heq]
    linarith
  let t : Fin N → ℝ := fun i ↦ ((i.val : ℝ) + 1) * ρ
  let y : Fin N → Euclidean n := fun i ↦ z + t i • w
  have htpos (i : Fin N) : 0 < t i := by dsimp [t]; positivity
  have htbound (i : Fin N) : t i < ρ / (16 * η) := by
    have hi : (i.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    have hmul := mul_le_mul_of_nonneg_right hi hρ.le
    have hstrict := mul_lt_mul_of_pos_right hNhigh hρ
    dsimp [t]
    calc
      ((i.val : ℝ) + 1) * ρ ≤ (N : ℝ) * ρ := hmul
      _ < (1 / (16 * η)) * ρ := hstrict
      _ = ρ / (16 * η) := by ring
  have hydist (i : Fin N) : dist (y i) z = t i := by
    simp [y, dist_eq_norm, norm_smul, hnorm, Real.norm_eq_abs, abs_of_pos (htpos i)]
  have hy (i : Fin N) : ∃ q ∈ F, dist (y i) q < ρ / 8 := by
    apply (infDist_lt_iff hF).mp
    apply happ
    · simpa [y] using W.1.smul_mem (t i) hw
    · show dist (y i) z < ρ / (8 * η)
      rw [hydist]
      have : ρ / (16 * η) < ρ / (8 * η) := by
        apply div_lt_div_of_pos_left hρ <;> nlinarith
      exact (htbound i).trans this
  choose q hqF hqclose using hy
  have hsep (i j : Fin N) (hij : i ≠ j) : ρ * (3 / 4) < dist (q i) (q j) := by
    have hysep : ρ ≤ dist (y i) (y j) := by
      have hdij : dist (y i) (y j) = |t i - t j| := by
        rw [dist_eq_norm]
        have heq : y i - y j = (t i - t j) • w := by dsimp [y]; rw [sub_smul]; abel
        rw [heq, norm_smul, hnorm, mul_one, Real.norm_eq_abs]
      rw [hdij]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hi : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
        have hh := mul_le_mul_of_nonneg_right hi hρ.le
        have hneg : t i - t j ≤ 0 := by dsimp [t]; nlinarith
        rw [abs_of_nonpos hneg]
        dsimp [t]
        nlinarith
      · have hi : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
        have hh := mul_le_mul_of_nonneg_right hi hρ.le
        have hpos : 0 ≤ t i - t j := by dsimp [t]; nlinarith
        rw [abs_of_nonneg hpos]
        dsimp [t]
        nlinarith
    have hh := dist_triangle4 (y i) (q i) (q j) (y j)
    rw [dist_comm (q j) (y j)] at hh
    linarith [hqclose i, hqclose j]
  have hinj : Function.Injective q := by
    intro i j heq
    by_contra hne
    have hh := hsep i j hne
    rw [heq, dist_self] at hh
    nlinarith
  let Q : Finset (Euclidean n) := Finset.univ.image q
  have hcard : Q.card = N := by simp [Q, Finset.card_image_of_injective _ hinj]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rw [hcard]
    convert hNlow using 1 <;> ring
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hqF i
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    apply ball_disjoint_ball
    have hh := hsep i j (fun heq ↦ huv (congrArg q heq))
    linarith
  · intro u hu x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hxy : dist x (y i) < ρ / 4 := by
      have hh := dist_triangle x (q i) (y i)
      rw [dist_comm (q i) (y i)] at hh
      have hx' : dist x (q i) < ρ / 8 := hx
      linarith [hqclose i]
    have hprojLip : dist (proj V x) (proj V (y i)) ≤ dist x (y i) := by
      change dist (V.1.starProjection x) (V.1.starProjection (y i)) ≤ dist x (y i)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact V.1.norm_starProjection_apply_le _
    have hprojray : dist (proj V (y i)) (proj V z) = t i * ‖proj V w‖ := by
      change dist (V.1.starProjection (z + t i • w)) (V.1.starProjection z) = _
      rw [map_add, map_smul, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (htpos i)]
      rfl
    have htprod : t i * (32 * η) < 2 * ρ := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 16 * η)).mp (htbound i)
      nlinarith
    constructor
    · change dist (proj V x) p < 4 * ρ
      have hh := dist_triangle4 (proj V x) (proj V (y i)) (proj V z) p
      rw [hd, hprojray] at hh
      have hmul := mul_le_mul_of_nonneg_left hproj (htpos i).le
      linarith
    · show dist x a < σ
      have hh := dist_triangle4 x (y i) z a
      rw [hydist] at hh
      have hz' : dist z a < σ / 2 := hz
      have htσ : t i < σ / 16 := by
        have hh := (lt_div_iff₀ (by positivity : 0 < 16 * η)).mp (htbound i)
        nlinarith
      have hρsmall : ρ < σ / 32 := lt_of_le_of_lt hρσ (by nlinarith)
      linarith
set_option maxHeartbeats 800000 in
theorem false_of_column_mass_exceeds_upper_bound
    (μ : Measure (Euclidean n)) (I : Set ℕ) (ρ : ℕ → ℝ)
    (Q : ℕ → Finset (Euclidean n)) (a : Euclidean n) {δ c₁ c₂ η C σ : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hC : 0 < C) (hσ : 0 < σ)
    (hsmall : C < c₁ * c₂ * δ / (8 ^ m * η))
    (hr : ∀ i ∈ I, 0 < ρ i)
    (hrsum : ENNReal.ofReal (c₂ * σ ^ m) ≤ ∑' i : I, ENNReal.ofReal (ρ i ^ m))
    (hcard : ∀ i ∈ I, c₁ / η ≤ ((Q i).card : ℝ))
    (hdisj : Pairwise (fun u v : {i : ℕ // i ∈ I} × Euclidean n ↦
      u.2 ∈ Q u.1 → v.2 ∈ Q v.1 → Disjoint
        (ball u.2 (ρ u.1 / 8)) (ball v.2 (ρ v.1 / 8))))
    (hsub : ∀ i ∈ I, ∀ q ∈ Q i, ball q (ρ i / 8) ⊆ ball a σ)
    (hlower : ∀ i ∈ I, ∀ q ∈ Q i,
      ENNReal.ofReal (δ * (ρ i / 8) ^ m) ≤ μ (ball q (ρ i / 8)))
    (hupper : μ (ball a σ) ≤ ENNReal.ofReal (C * σ ^ m)) : False := by
  classical
  let T := Σ i : I, ↥(Q i)
  let B : T → Set (Euclidean n) := fun u ↦ ball u.2 (ρ u.1 / 8)
  have hinj : Function.Injective (fun u : T ↦ (u.1, (u.2 : Euclidean n))) := by
    intro u v huv
    rcases u with ⟨i, q⟩
    rcases v with ⟨j, s⟩
    have hij : i = j := congrArg Prod.fst huv
    subst j
    have hqs : q = s := Subtype.ext (congrArg Prod.snd huv)
    subst s
    rfl
  have hpair : Pairwise (fun u v : T ↦ Disjoint (B u) (B v)) := by
    intro u v huv
    have hne : (u.1, (u.2 : Euclidean n)) ≠ (v.1, (v.2 : Euclidean n)) := fun hh ↦ huv (hinj hh)
    change Disjoint (ball (u.2 : Euclidean n) (ρ u.1 / 8))
      (ball (v.2 : Euclidean n) (ρ v.1 / 8))
    exact @hdisj (u.1, (u.2 : Euclidean n)) (v.1, (v.2 : Euclidean n)) hne
      u.2.property v.2.property
  have hmeasure : (∑' u : T, μ (B u)) ≤ μ (ball a σ) := by
    rw [← measure_iUnion hpair (fun _ ↦ isOpen_ball.measurableSet)]
    exact measure_mono (iUnion_subset fun u ↦ hsub u.1 u.1.property u.2 u.2.property)
  let κ : ℝ := c₁ * δ / (8 ^ m * η)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hcol (i : I) : ENNReal.ofReal (κ * ρ i ^ m) ≤
      ∑' q : Q i, μ (B ⟨i, q⟩) := by
    have hρi : 0 < ρ i := hr i i.property
    have hδr : 0 ≤ δ * (ρ i / 8) ^ m := by positivity
    have halgebra : κ * ρ i ^ m = (c₁ / η) * (δ * (ρ i / 8) ^ m) := by
      dsimp [κ]
      rw [div_pow]
      field_simp [hη.ne'] <;> ring
    calc
      ENNReal.ofReal (κ * ρ i ^ m) ≤
          ENNReal.ofReal ((Q i).card * (δ * (ρ i / 8) ^ m)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [halgebra]
        exact mul_le_mul_of_nonneg_right (hcard i i.property) hδr
      _ = (Q i).card * ENNReal.ofReal (δ * (ρ i / 8) ^ m) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ = ∑' q : Q i, ENNReal.ofReal (δ * (ρ i / 8) ^ m) := by
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑' q : Q i, μ (B ⟨i, q⟩) := ENNReal.tsum_le_tsum fun q ↦
        hlower i i.property q q.property
  have hsum : ENNReal.ofReal κ * (∑' i : I, ENNReal.ofReal (ρ i ^ m)) ≤ μ (ball a σ) := by
    calc
      ENNReal.ofReal κ * (∑' i : I, ENNReal.ofReal (ρ i ^ m)) =
          ∑' i : I, ENNReal.ofReal (κ * ρ i ^ m) := by
        simp only [ENNReal.ofReal_mul hκ.le, ENNReal.tsum_mul_left]
      _ ≤ ∑' i : I, ∑' q : Q i, μ (B ⟨i, q⟩) := ENNReal.tsum_le_tsum hcol
      _ = ∑' u : T, μ (B u) := (ENNReal.tsum_sigma' (fun u : T ↦ μ (B u))).symm
      _ ≤ μ (ball a σ) := hmeasure
  have hmass : ENNReal.ofReal (κ * (c₂ * σ ^ m)) ≤ ENNReal.ofReal (C * σ ^ m) := by
    rw [ENNReal.ofReal_mul hκ.le]
    exact ((mul_le_mul_of_nonneg_left hrsum bot_le).trans hsum).trans hupper
  have hthreshold : C < κ * c₂ := by
    convert hsmall using 1 <;> dsimp [κ] <;> ring
  have hstrict : ENNReal.ofReal (C * σ ^ m) < ENNReal.ofReal (κ * (c₂ * σ ^ m)) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hh := mul_lt_mul_of_pos_right hthreshold (pow_pos hσ m)
    simpa only [mul_assoc] using hh
  exact not_lt_of_ge hmass hstrict
theorem HoleFamily.exists_disjoint_charging_balls
    {V : Plane m n} {K : Set (Euclidean n)} {a : Euclidean n} {σ η : ℝ}
    (d : HoleFamily V K a σ η) (hσ : 0 < σ) (hη : η < 1)
    (F G : Set (Euclidean n)) (J : Set ℕ) (hJ : J ⊆ d.active)
    (hbad : ∀ i ∈ J, ∃ q ∈ F ∩ ball a σ,
      dist (proj V q) (d.center i) < d.radius i / 2)
    (hGK : ∀ x ∈ G ∩ ball a (2 * σ), proj V x ∈ K) :
    ∃ q : ℕ → Euclidean n,
      (∀ i ∈ J, q i ∈ F ∩ ball a σ) ∧
      J.Pairwise (fun i j ↦ Disjoint (ball (q i) (d.radius i / 2))
        (ball (q j) (d.radius j / 2))) ∧
      ∀ i ∈ J, ball (q i) (d.radius i / 2) ⊆ ball a (2 * σ) \ G := by
  classical
  have hchoose : ∀ i : ℕ, ∃ q : Euclidean n, i ∈ J →
      q ∈ F ∩ ball a σ ∧ dist (proj V q) (d.center i) < d.radius i / 2 := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨q, hq, hdist⟩ := hbad i hi
      exact ⟨q, fun _ ↦ ⟨hq, hdist⟩⟩
    · exact ⟨a, fun hh ↦ False.elim (hi hh)⟩
  choose q hq using hchoose
  have hballproj (i : ℕ) (hi : i ∈ J) (x : Euclidean n)
      (hx : x ∈ ball (q i) (d.radius i / 2)) :
      dist (proj V x) (d.center i) < d.radius i := by
    have hcontraction : dist (proj V x) (proj V (q i)) ≤ dist x (q i) := by
      change dist (V.1.starProjection x) (V.1.starProjection (q i)) ≤ dist x (q i)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact V.1.norm_starProjection_apply_le _
    have htri := dist_triangle (proj V x) (proj V (q i)) (d.center i)
    have hx' : dist x (q i) < d.radius i / 2 := hx
    linarith [(hq i hi).2]
  refine ⟨q, fun i hi ↦ (hq i hi).1, ?_, ?_⟩
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi' : dist (proj V x) (d.center i) < 4 * d.radius i := by
      have hh := hballproj i hi x hxi
      linarith [d.radius_pos i (hJ hi)]
    have hj' : dist (proj V x) (d.center j) < 4 * d.radius j := by
      have hh := hballproj j hj x hxj
      linarith [d.radius_pos j (hJ hj)]
    exact Set.disjoint_left.mp (d.disjoint_cylinders (hJ hi) (hJ hj) hij) hi' hj'
  · intro i hi x hx
    have hrad : d.radius i < σ :=
      (d.radius_le i (hJ hi)).trans_lt (by nlinarith)
    have hx2 : x ∈ ball a (2 * σ) := by
      have htri := dist_triangle x (q i) a
      have hxq : dist x (q i) < d.radius i / 2 := hx
      have hqa : dist (q i) a < σ := (hq i hi).1.2
      show dist x a < 2 * σ
      linarith
    refine ⟨hx2, ?_⟩
    intro hxG
    have hh : infDist (d.center i) K ≤ dist (d.center i) (proj V x) :=
      infDist_le_dist_of_mem (hGK x ⟨hxG, hx2⟩)
    rw [← d.radius_eq i (hJ hi), dist_comm] at hh
    exact not_lt_of_ge hh (hballproj i hi x hx)
theorem exists_nearest_projected_witness_in_half_ball
    (V : Plane m n) (G : Set (Euclidean n)) (a p : Euclidean n)
    {σ β : ℝ} (hG : IsCompact G) (ha : a ∈ G) (hσ : 0 < σ) (hβ : β < 1 / 8)
    (htube : ∀ z ∈ G ∩ closedBall a (2 * σ),
      infDist (z - a) (V.1 : Set (Euclidean n)) ≤ β * σ)
    (hp : p ∈ ball (proj V a) (σ / 4))
    (hd : infDist p (proj V '' (G ∩ closedBall a (2 * σ))) ≤ β * σ) :
    ∃ z ∈ G ∩ ball a (σ / 2),
      dist (proj V z) p = infDist p (proj V '' (G ∩ closedBall a (2 * σ))) := by
  have hcont : Continuous (proj V) := V.1.starProjection.continuous
  have hK : IsCompact (proj V '' (G ∩ closedBall a (2 * σ))) :=
    (hG.inter_right isClosed_closedBall).image hcont
  have hKn : (proj V '' (G ∩ closedBall a (2 * σ))).Nonempty :=
    ⟨proj V a, a, ⟨ha, mem_closedBall_self (by positivity)⟩, rfl⟩
  obtain ⟨q, hq, hdist⟩ := hK.exists_infDist_eq_dist hKn p
  obtain ⟨z, hz, rfl⟩ := hq
  have heq : dist (proj V z) p = infDist p (proj V '' (G ∩ closedBall a (2 * σ))) := by
    rw [dist_comm]
    exact hdist.symm
  refine ⟨z, ⟨hz.1, ?_⟩, heq⟩
  apply mem_half_ball_of_tube_and_projected_distance V a z p hσ hβ (htube z hz) hp
  rwa [heq]
theorem tsum_sdiff_ge_of_small_discarded_sum {ι : Type*} (f : ι → ℝ≥0∞)
    (I J : Set ι) (hJI : J ⊆ I) {b : ℝ≥0∞} (hb : b ≠ ∞)
    (htotal : b + b ≤ ∑' i : I, f i) (hdiscarded : (∑' i : J, f i) ≤ b) :
    b ≤ ∑' i : ↥(I \ J), f i := by
  classical
  have hsplit : (∑' i : J, f i) + ∑' i : ↥(I \ J), f i = ∑' i : I, f i := by
    rw [tsum_subtype, tsum_subtype, tsum_subtype, ← ENNReal.tsum_add]
    apply tsum_congr
    intro i
    by_cases hj : i ∈ J
    · simp [hj, hJI hj]
    · by_cases hi : i ∈ I <;> simp [hi, hj]
  have hh : b + b ≤ b + ∑' i : ↥(I \ J), f i := by
    calc
      b + b ≤ ∑' i : I, f i := htotal
      _ = (∑' i : J, f i) + ∑' i : ↥(I \ J), f i := hsplit.symm
      _ ≤ b + ∑' i : ↥(I \ J), f i := add_le_add hdiscarded le_rfl
  exact (add_le_add_iff_right_of_ne_top hb).mp hh
theorem projected_distance_le_of_affine_plane_lower_mass
    (μ : Measure (Euclidean n)) (V : Plane m n) (G : Set (Euclidean n))
    (a p : Euclidean n) {σ β b : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hβ1 : β < 1) (hpV : p ∈ V.1)
    (hp : p ∈ ball (proj V a) σ)
    (hlower : ∀ z : Euclidean n, z - a ∈ V.1 → z ∈ ball a σ →
      ENNReal.ofReal b ≤ μ (ball z (β * σ)))
    (herror : μ (ball a (2 * σ) \ G) < ENNReal.ofReal b) :
    infDist p (proj V '' (G ∩ closedBall a (2 * σ))) ≤ β * σ := by
  let z : Euclidean n := a + (p - proj V a)
  have hzV : z - a ∈ V.1 := by
    simpa only [z, proj, add_sub_cancel_left] using
      V.1.sub_mem hpV (V.1.orthogonalProjectionOnto a).property
  have hzball : z ∈ ball a σ := by
    simpa only [z, mem_ball, dist_eq_norm, add_sub_cancel_left] using hp
  have hproj : proj V z = p := by
    change V.1.starProjection (a + (p - V.1.starProjection a)) = p
    rw [map_add, map_sub, V.1.starProjection_eq_self_iff.mpr hpV,
      V.1.starProjection_eq_self_iff.mpr (V.1.starProjection_apply_mem a)]
    abel
  have hh := projected_distance_le_of_lower_mass μ V G a z hσ hβ hβ1 hzV hzball
    (hlower z hzV hzball) herror
  simpa only [hproj] using hh
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.PackingCore
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
set_option maxHeartbeats 3000000 in
theorem false_of_compact_twoSided_approximation
    (hm : 0 < m) (μ : Measure (Euclidean n)) (F : Set (Euclidean n))
    {δ R₀ C : ℝ} (hδ : 0 < δ) (hR₀ : 0 < R₀) (hC : 0 < C)
    (hlower : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < R₀ →
      ENNReal.ofReal (δ * r ^ m) ≤ μ (ball x r))
    (hcompact : ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (G : Set (Euclidean n)) (γ R : ℝ), IsCompact G ∧ G ⊆ F ∧
        0 < γ ∧ 0 < R ∧ R < R₀ ∧ TwoSidedApproximation m μ F G η γ R ∧
        ∀ t : ℝ, 0 < t → ∃ (a : Euclidean n) (R' : ℝ), a ∈ G ∧ 0 < R' ∧
          ∀ r : ℝ, 0 < r → r < R' →
            μ (ball a r) ≤ ENNReal.ofReal (C * r ^ m) ∧
            μ (ball a (2 * r) \ G) ≤ ENNReal.ofReal (t * r ^ m))
    (hproj : ∀ V : Plane m n, (Measure.hausdorffMeasure (m : ℝ)) (proj V '' F) = 0) :
    False := by
  classical
  obtain ⟨c₂, hc₂, hholes⟩ := exists_projection_hole_disk_family m n hm
  obtain ⟨c₁, β₀, hc₁, hβ₀, hcolumns⟩ := exists_column_disjoint_balls
  let β := min (β₀ / 2) (min (1 / 16) (c₁ * c₂ * δ / (4 * 8 ^ m * C)))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ₀' : β < β₀ := (min_le_left _ _).trans_lt (by linarith)
  have hβsmall : β < 1 / 8 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hβbound : β ≤ c₁ * c₂ * δ / (4 * 8 ^ m * C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : C < c₁ * (c₂ / 2) * δ / (8 ^ m * β) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have hb := (le_div_iff₀ (by positivity : 0 < 4 * 8 ^ m * C)).mp hβbound
    have hpos : 0 < 8 ^ m * β * C := by positivity
    nlinarith
  let η := β / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η < 1 := by dsimp [η]; linarith
  obtain ⟨G, γ, R, hG, hGF, hγ, hR, hRR₀, happ, hpoint⟩ := hcompact η hη hη1
  let t := min (γ * β ^ m / 2) (c₂ * δ / (4 * 2 ^ m))
  have ht : 0 < t := by dsimp [t]; positivity
  have htγ : t < γ * β ^ m := (min_le_left _ _).trans_lt (by
    have hh : 0 < γ * β ^ m := by positivity
    linarith)
  have htδ : (2 ^ m / δ) * t ≤ c₂ / 2 := by
    have hh : t ≤ c₂ * δ / (4 * 2 ^ m) := min_le_right _ _
    have hh' := (le_div_iff₀ (by positivity : 0 < (4 : ℝ) * 2 ^ m)).mp hh
    calc
      (2 ^ m / δ) * t = (2 ^ m * t) / δ := by ring
      _ ≤ c₂ / 2 := (div_le_iff₀ hδ).mpr (by nlinarith)
  obtain ⟨a, R', ha, hR', hbase⟩ := hpoint t ht
  let σ := min (R / 4) (R' / 2)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσR : 2 * σ < R := by have := min_le_left (R / 4) (R' / 2); dsimp [σ]; linarith
  have hσR' : σ < R' := (min_le_right _ _).trans_lt (by linarith)
  have hσR₀ : σ < R₀ := (show σ < R by linarith).trans hRR₀
  have hmass := hbase σ hσ hσR'
  obtain ⟨V, htube, _, hplane⟩ := happ.2 a ha (2 * σ) (by positivity) hσR
  have hηeq : η * (2 * σ) = β * σ := by dsimp [η]; ring
  rw [hηeq] at htube hplane
  let K := proj V '' (G ∩ closedBall a (2 * σ))
  have hcont : Continuous (proj V) := V.1.starProjection.continuous
  have hK : IsCompact K := (hG.inter_right isClosed_closedBall).image hcont
  have hKn : K.Nonempty := ⟨proj V a, a, ⟨ha, mem_closedBall_self (by positivity)⟩, rfl⟩
  have hKV : K ⊆ (V.1 : Set (Euclidean n)) := by
    rintro _ ⟨z, _, rfl⟩
    exact (V.1.orthogonalProjectionOnto z).property
  have hKnull : (Measure.hausdorffMeasure (m : ℝ)) K = 0 :=
    measure_mono_null (image_mono (fun z hz ↦ hGF hz.1)) (hproj V)
  have herror : μ (ball a (2 * σ) \ G) < ENNReal.ofReal (γ * (β * σ) ^ m) := by
    apply hmass.2.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    rw [mul_pow]
    have hh := mul_lt_mul_of_pos_right htγ (pow_pos hσ m)
    simpa only [mul_assoc] using hh
  have hclose : ∀ p : Euclidean n, p ∈ V.1 → p ∈ ball (proj V a) σ → infDist p K ≤ β * σ := by
    intro p hpV hp
    apply projected_distance_le_of_affine_plane_lower_mass μ V G a p hσ hβ
      (by linarith) hpV hp ?_ herror
    intro z hzV hz
    exact hplane z hzV (ball_subset_ball (by linarith) hz)
  obtain ⟨d, hdrsum⟩ := hholes V K a σ β hK hKn hKV hKnull hσ hβ (by linarith) hclose
  have hGKtube : ∀ z ∈ G ∩ closedBall a (2 * σ),
      infDist (z - a) (V.1 : Set (Euclidean n)) ≤ β * σ := by
    intro z hz
    apply htube
    refine ⟨hGF hz.1, ?_⟩
    apply closedBall_subset_ball (show 2 * σ < 2 * (2 * σ) by linarith)
    exact hz.2
  have hwitness : ∀ i ∈ d.active, ∃ z ∈ G ∩ ball a (σ / 2),
      dist (proj V z) (d.center i) = d.radius i := by
    intro i hi
    obtain ⟨z, hz, heq⟩ := exists_nearest_projected_witness_in_half_ball V G a (d.center i)
      hG ha hσ hβsmall hGKtube (d.center_near i hi)
      (by rw [← d.radius_eq i hi]; exact d.radius_le i hi)
    refine ⟨z, hz, ?_⟩
    rw [heq, d.radius_eq i hi]
  let J : Set ℕ := {i | i ∈ d.active ∧ ∃ q ∈ F ∩ ball a σ,
    dist (proj V q) (d.center i) < d.radius i / 2}
  have hJ : J ⊆ d.active := fun _ hi ↦ hi.1
  have hGK : ∀ x ∈ G ∩ ball a (2 * σ), proj V x ∈ K :=
    fun x hx ↦ ⟨x, ⟨hx.1, ball_subset_closedBall hx.2⟩, rfl⟩
  obtain ⟨q, hq, hqdisj, hqsub⟩ := d.exists_disjoint_charging_balls hσ (by linarith)
    F G J hJ (fun _ hi ↦ hi.2) hGK
  have hrad (i : ℕ) (hi : i ∈ d.active) : d.radius i < σ :=
    (d.radius_le i hi).trans_lt (by nlinarith)
  have hbadmass : (∑' i : J, ENNReal.ofReal (d.radius i ^ m)) ≤
      ENNReal.ofReal ((c₂ / 2) * σ ^ m) := by
    have hh := tsum_hole_radii_bad_indices_le μ J d.radius
      (fun i ↦ ball (q i) (d.radius i / 2)) (ball a (2 * σ) \ G) hδ ht.le hσ
      (fun _ _ ↦ isOpen_ball.measurableSet) hqdisj hqsub
      (fun i hi ↦ by
        have hl := hlower (q i) (hq i hi).1 (d.radius i / 2)
          (by have := d.radius_pos i (hJ hi); positivity)
          (by have := hrad i (hJ hi); linarith)
        simpa only [div_pow, mul_div_assoc] using hl)
      (fun i hi ↦ (d.radius_pos i (hJ hi)).le) hmass.2
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    have hh' := mul_le_mul_of_nonneg_right htδ (pow_nonneg hσ.le m)
    simpa only [mul_assoc] using hh'
  let I := d.active \ J
  have hretained : ENNReal.ofReal ((c₂ / 2) * σ ^ m) ≤
      ∑' i : I, ENNReal.ofReal (d.radius i ^ m) := by
    apply tsum_sdiff_ge_of_small_discarded_sum (fun i ↦ ENNReal.ofReal (d.radius i ^ m))
      d.active J hJ ENNReal.ofReal_ne_top ?_ hbadmass
    have heq : ENNReal.ofReal ((c₂ / 2) * σ ^ m) + ENNReal.ofReal ((c₂ / 2) * σ ^ m) =
        ENNReal.ofReal (c₂ * σ ^ m) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [heq]
    exact hdrsum
  have hcol : ∀ i ∈ I, ∃ Q : Finset (Euclidean n),
      c₁ / β ≤ (Q.card : ℝ) ∧ (↑Q : Set (Euclidean n)) ⊆ F ∧
      (↑Q : Set (Euclidean n)).Pairwise (fun u v ↦ Disjoint
        (ball u (d.radius i / 8)) (ball v (d.radius i / 8))) ∧
      ∀ q ∈ Q, ball q (d.radius i / 8) ⊆ cylinder V (d.center i) (4 * d.radius i) ∩ ball a σ := by
    intro i hi
    have hiA : i ∈ d.active := hi.1
    have hρ := d.radius_pos i hiA
    obtain ⟨z, hz, hdz⟩ := hwitness i hiA
    let r := d.radius i / (8 * β)
    have hr : 0 < r := by dsimp [r]; positivity
    have hrR : r < R := by
      have hh : r ≤ σ / 8 := by
        dsimp [r]
        apply (div_le_iff₀ (by positivity)).mpr
        have hh := d.radius_le i hiA
        nlinarith
      linarith
    obtain ⟨W, _, hnear, _⟩ := happ.2 z hz.1 r hr hrR
    have happ' : ∀ y : Euclidean n, y - z ∈ W.1 →
        y ∈ ball z (d.radius i / (8 * β)) → infDist y F < d.radius i / 8 := by
      intro y hyW hy
      have hh := hnear y hyW hy
      have heq : η * r = d.radius i / 16 := by dsimp [η, r]; field_simp [hβ.ne']; ring
      rw [heq] at hh
      linarith
    have hempty : Disjoint (F ∩ ball a σ) (cylinder V (d.center i) (d.radius i / 2)) := by
      apply Set.disjoint_left.mpr
      intro q hq hcyl
      exact hi.2 ⟨hiA, q, hq, hcyl⟩
    obtain ⟨w, hw, hnorm, hprojw⟩ := exists_unit_small_projection_of_empty_inner_cylinder
      hm V W F a z (d.center i) happ.1 (d.center_mem i hiA) hρ hσ hβ hβsmall
      (d.radius_le i hiA) hz.2 hdz happ' hempty
    exact hcolumns m n V W F a z (d.center i) w (d.radius i) σ β happ.1 hρ hσ hβ
      hβ₀' (d.radius_le i hiA) hz.2 hdz hw hnorm hprojw happ'
  have hchoose : ∀ i : ℕ, ∃ Q : Finset (Euclidean n), i ∈ I →
      c₁ / β ≤ (Q.card : ℝ) ∧ (↑Q : Set (Euclidean n)) ⊆ F ∧
      (↑Q : Set (Euclidean n)).Pairwise (fun u v ↦ Disjoint
        (ball u (d.radius i / 8)) (ball v (d.radius i / 8))) ∧
      ∀ q ∈ Q, ball q (d.radius i / 8) ⊆ cylinder V (d.center i) (4 * d.radius i) ∩ ball a σ := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨Q, hQ⟩ := hcol i hi
      exact ⟨Q, fun _ ↦ hQ⟩
    · exact ⟨∅, fun hh ↦ False.elim (hi hh)⟩
  choose Q hQ using hchoose
  apply false_of_column_mass_exceeds_upper_bound μ I d.radius Q a hδ hc₁
    (show 0 < c₂ / 2 by positivity) hβ hC hσ hsmall
    (fun i hi ↦ d.radius_pos i hi.1) hretained (fun i hi ↦ (hQ i hi).1) ?_
    (fun i hi q hq ↦ fun x hx ↦ ((hQ i hi).2.2.2 q hq hx).2) ?_ hmass.1
  · intro u v huv hu hv
    by_cases hij : u.1 = v.1
    · have hij' : (u.1 : ℕ) = (v.1 : ℕ) := congrArg Subtype.val hij
      have hne : u.2 ≠ v.2 := by
        intro hh
        exact huv (Prod.ext hij hh)
      rw [← hij'] at hv ⊢
      exact (hQ u.1 u.1.property).2.2.1 hu hv hne
    · have hij' : (u.1 : ℕ) ≠ (v.1 : ℕ) := fun hh ↦ hij (Subtype.ext hh)
      apply (d.disjoint_cylinders u.1.property.1 v.1.property.1 hij').mono
      · intro x hx
        exact ((hQ u.1 u.1.property).2.2.2 u.2 hu hx).1
      · intro x hx
        exact ((hQ v.1 v.1.property).2.2.2 v.2 hv hx).1
  · intro i hi q hq
    exact hlower q ((hQ i hi).2.1 hq) (d.radius i / 8)
      (by have := d.radius_pos i hi.1; positivity)
      (by have := hrad i hi.1; linarith)
end Preiss
end
end

-- Preiss.Density.UpperBallSets
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
def ballPowerUpperBoundSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (m : ℕ) (μ : Measure X) (b R : ℝ) : Set X :=
  {x | ∀ r : ℝ, 0 < r → r < R → μ (ball x r) ≤ ENNReal.ofReal (b * r ^ m)}
theorem isClosed_ballPowerUpperBoundSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (m : ℕ) (μ : Measure X) (b R : ℝ) : IsClosed (ballPowerUpperBoundSet m μ b R) := by
  apply IsSeqClosed.isClosed
  intro x y hx hxy r hr hrR
  apply measure_le_of_pointwise_eventually_mem μ (fun i ↦ ball (x i) r)
  · exact Eventually.of_forall fun i ↦ hx i r hr hrR
  · intro z hz
    exact (tendsto_const_nhds.dist hxy).eventually_lt_const hz
theorem ballPowerUpperBoundSet_mono {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (m : ℕ) (μ : Measure X) {b b' R R' : ℝ} (hb : b ≤ b') (hR : R' ≤ R) :
    ballPowerUpperBoundSet m μ b R ⊆ ballPowerUpperBoundSet m μ b' R' := by
  intro x hx r hr hrR
  exact (hx r hr (hrR.trans_le hR)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le m)))
end Preiss
end

-- Preiss.Rectifiability.WeakApproximation.CompactGeometry
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_compact_twoSided_approximation_of_uniform_lower_bound
    (μ : Measure (Euclidean n)) [IsFiniteMeasure μ] [μ.Regular]
    (F : Set (Euclidean n)) (hF : IsCompact F) (hpos : 0 < μ F)
    {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 0 < R₀)
    (hlow : ∀ a ∈ F, ∀ r : ℝ, 0 < r → r < R₀ →
      ENNReal.ofReal (δ * r ^ m) ≤ μ (ball a r))
    (hw : ∀ᵐ x ∂μ.restrict F, MeasureWeaklyLinearlyApproximableAt m (μ.restrict F) x)
    (hsmall : ∀ᵐ x ∂μ.restrict F, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → (μ.restrict Fᶜ) (ball x r) ≤ ENNReal.ofReal (ε * r ^ m))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ (G : Set (Euclidean n)) (γ R : ℝ),
      IsCompact G ∧ G ⊆ F ∧ 0 < μ G ∧ 0 < γ ∧ 0 < R ∧ R < R₀ ∧
      TwoSidedApproximation m μ F G η γ R := by
  let μF := μ.restrict F
  let ν := μ.restrict Fᶜ
  let ε := min (η / 16) (δ * (η / 2) ^ m / (4 * 4 ^ m))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεη : ε ≤ η / 16 := min_le_left _ _
  have hεcoef : ε * (4 * 4 ^ m) ≤ δ * (η / 2) ^ m :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hcoef : 2 * ε * 4 ^ m < δ * (η / 2) ^ m := by
    have hp : 0 < δ * (η / 2) ^ m := by positivity
    nlinarith
  let q : ℕ → ℝ := fun N ↦ 1 / (N + 1 : ℝ)
  have hq (N : ℕ) : 0 < q N := by dsimp [q]; positivity
  have hqmono {i j : ℕ} (hij : i ≤ j) : q j ≤ q i :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  let S : ℕ → Set (Euclidean n) := fun N ↦
    weakApproximationGoodSet m μF ε (q N) (q N) ∩ ballPowerUpperBoundSet m ν ε (q N)
  have hSm (N : ℕ) : MeasurableSet (S N) :=
    ((isClosed_weakApproximationGoodSet μF hε (hq N) (hq N)).inter
      (isClosed_ballPowerUpperBoundSet m ν ε (q N))).measurableSet
  have hSmono : Monotone S := by
    intro i j hij x hx
    exact ⟨weakApproximationGoodSet_mono μF (hqmono hij) (hqmono hij) hx.1,
      ballPowerUpperBoundSet_mono m ν le_rfl (hqmono hij) hx.2⟩
  have hcover : ∀ᵐ x ∂μF.restrict F, x ∈ ⋃ N, S N := by
    have hh : ∀ᵐ x ∂μF, x ∈ ⋃ N, S N := by
      filter_upwards [hw, hsmall] with x hxw hxs
      obtain ⟨N, hN⟩ := (weaklyLinearlyApproximableAt_iff_goodSet_exhaustion μF x).mp hxw ε hε
      obtain ⟨R, hR, hbound⟩ := hxs ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hR
      refine mem_iUnion.mpr ⟨max N M, ?_⟩
      refine ⟨weakApproximationGoodSet_mono μF (hqmono (le_max_left _ _))
        (hqmono (le_max_left _ _)) hN, ?_⟩
      intro r hr hrM
      exact hbound r hr (hrM.trans ((hqmono (le_max_right _ _)).trans_lt hM))
    exact ae_restrict_of_ae hh
  have hposF : 0 < μF F := by simpa only [μF, Measure.restrict_apply_self] using hpos
  obtain ⟨N, G, hG, hGsub, hGpos⟩ := exists_pos_compact_subset_of_ae_mem_iUnion μF F
    hF.measurableSet hposF S hSm hSmono hcover
  have hGF : G ⊆ F := fun x hx ↦ (hGsub hx).1
  have hGμ : 0 < μ G := hGpos.trans_le (Measure.le_iff'.mp Measure.restrict_le_self G)
  let R := min (q N / 4) (R₀ / 2)
  have hR : 0 < R := lt_min (by positivity) (half_pos hR₀)
  have hRR : R < R₀ := (min_le_right _ _).trans_lt (half_lt_self hR₀)
  refine ⟨G, q N, R, hG, hGF, hGμ, hq N, hR, hRR,
    nonempty_of_measure_ne_zero hpos.ne', ?_⟩
  intro a ha r hr hrR
  have hr₀ : r < R₀ := hrR.trans hRR
  have hr4 : 0 < 4 * r := by positivity
  have hr4q : 4 * r < q N := by have hh := hrR.trans_le (min_le_left _ _); linarith
  have haS := (hGsub ha).2
  obtain ⟨V, hupper, hlower⟩ := haS.1 (4 * r) hr4 hr4q
  have hνupper := haS.2 (4 * r) hr4 hr4q
  have hεr := mul_le_mul_of_nonneg_right hεη hr.le
  have hηr : η * r < r := mul_lt_of_lt_one_left hr hη1
  have hεstrict : ε * (4 * r) < η * r := by nlinarith
  have hεhalf : ε * (4 * r) ≤ η * r / 2 := by nlinarith
  have herror : μ (ball a (4 * r) \ closedTube a V (η * r / 2)) <
      ENNReal.ofReal (δ * (η * r / 2) ^ m) := by
    let A := ball a (4 * r) \ closedTube a V (ε * (4 * r))
    have hsub : ball a (4 * r) \ closedTube a V (η * r / 2) ⊆ A := by
      rintro z ⟨hz, hzt⟩
      exact ⟨hz, fun hh ↦ hzt (hh.trans hεhalf)⟩
    have hsplit : μ A = μF A + ν A := by
      have hh := congrArg (fun ρ : Measure (Euclidean n) ↦ ρ A)
        (Measure.restrict_add_restrict_compl (μ := μ) hF.measurableSet)
      simpa only [Measure.add_apply, μF, ν] using hh.symm
    calc
      μ (ball a (4 * r) \ closedTube a V (η * r / 2)) ≤ μ A := measure_mono hsub
      _ = μF A + ν A := hsplit
      _ ≤ ENNReal.ofReal (ε * (4 * r) ^ m) + ENNReal.ofReal (ε * (4 * r) ^ m) :=
        add_le_add hupper ((measure_mono sdiff_subset).trans hνupper)
      _ = ENNReal.ofReal (2 * (ε * (4 * r) ^ m)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ < ENNReal.ofReal (δ * (η * r / 2) ^ m) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hh := mul_lt_mul_of_pos_right hcoef (pow_pos hr m)
        rw [show η * r / 2 = (η / 2) * r by ring, mul_pow, mul_pow]
        nlinarith
  have hfour : 2 * (2 * r) = 4 * r := by ring
  have hhalf : (η / 2) * (2 * r) / 2 = η * r / 2 := by ring
  have hfull : (η / 2) * (2 * r) = η * r := by ring
  have hlow' : ∀ z ∈ F, ENNReal.ofReal (δ * ((η / 2) * (2 * r) / 2) ^ m) ≤
      μ (ball z ((η / 2) * (2 * r) / 2)) := by
    intro z hz
    rw [hhalf]
    apply hlow z hz _ (by positivity)
    have hh : η * r < r := mul_lt_of_lt_one_left hr hη1
    linarith
  have htube := subset_tube_of_lower_mass_and_small_outside_mass μ F a V hδ (half_pos hη)
    (by linarith : η / 2 ≤ 1) (show 0 < 2 * r by positivity) hlow'
    (by simpa only [hfour, hhalf] using herror)
  refine ⟨V, by simpa only [hfull] using htube, ?_, ?_⟩
  · intro z hz hzr
    have hzr4 : z ∈ ball a (4 * r) := ball_subset_ball (by linarith) hzr
    have hmass : 0 < μF (closedBall z (ε * (4 * r))) :=
      (ENNReal.ofReal_pos.mpr (mul_pos (hq N) (pow_pos hr4 m))).trans_le (hlower z hz hzr4)
    have hmass' : μ (closedBall z (ε * (4 * r)) ∩ F) ≠ 0 := by
      rw [← Measure.restrict_apply isClosed_closedBall.measurableSet]
      exact hmass.ne'
    obtain ⟨w, hwball, hwF⟩ := nonempty_of_measure_ne_zero hmass'
    exact (infDist_le_dist_of_mem hwF).trans_lt
      ((show dist z w ≤ ε * (4 * r) by simpa only [mem_closedBall, dist_comm] using hwball).trans_lt hεstrict)
  · intro z hz hzr
    have hzr4 : z ∈ ball a (4 * r) := ball_subset_ball (by linarith) hzr
    calc
      ENNReal.ofReal (q N * (η * r) ^ m) ≤ ENNReal.ofReal (q N * (4 * r) ^ m) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (hq N).le
        exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ η * r) (by nlinarith : η * r ≤ 4 * r) m
      _ ≤ μF (closedBall z (ε * (4 * r))) := hlower z hz hzr4
      _ ≤ μ (closedBall z (ε * (4 * r))) := Measure.le_iff'.mp Measure.restrict_le_self _
      _ ≤ μ (ball z (η * r)) := measure_mono (closedBall_subset_ball hεstrict)
end Preiss
end
end

-- Preiss.Density.Vanishing
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
theorem tendsto_scaled_ball_mass_div_pow_zero_of_upperDensity_eq_zero
    {X : Type*} [PseudoMetricSpace X] (m : ℕ) (ν : OuterMeasure X) (x : X)
    {c : ℝ} (hc : 0 < c)
    (hzero : dimensional_upper_density ν (m : ℝ) x = 0) :
    Tendsto (fun r : ℝ ↦ ν (ball x (c * r)) / ENNReal.ofReal (r ^ m))
      (𝓝[>] 0) (𝓝 0) := by
  have hlo : dimensional_lower_density ν (m : ℝ) x = 0 :=
    le_antisymm ((lower_le_upper_density (μ := ν) (m : ℝ) x).trans_eq hzero) bot_le
  have ht : Tendsto (dimensional_density_ratio ν (m : ℝ) x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_liminf_eq_limsup hlo hzero
  have hscale : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using (tendsto_const_nhds.mul hid)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hc hr
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 * c) ^ m)
  have hA0 : A ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) m)).ne'
  have hAinf : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hmajor : Tendsto (fun r : ℝ ↦ A * dimensional_density_ratio ν (m : ℝ) x (c * r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ENNReal.Tendsto.const_mul (ht.comp hscale) (Or.inr hAinf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · exact Eventually.of_forall fun _ ↦ bot_le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [dimensional_density_ratio_closedBall ν (m : ℝ) x (mul_pos hc hr).le]
    have hden : ENNReal.ofReal ((2 * (c * r)) ^ (m : ℝ)) = A * ENNReal.ofReal (r ^ m) := by
      rw [Real.rpow_natCast, ← mul_assoc, mul_pow, ENNReal.ofReal_mul (by positivity)]
    rw [hden, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hA0 hAinf]
    exact ENNReal.div_le_div_right (ν.mono ball_subset_closedBall) _
end Preiss
end
end

-- Preiss.Rectifiability.WeakApproximation.Density
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem negligibleDeletionAt_of_upperDensity_restrict_compl_eq_zero
    (μ : Measure (Euclidean n)) (F : Set (Euclidean n)) (hF : MeasurableSet F)
    (x : Euclidean n)
    (hzero : dimensional_upper_density (μ.restrict Fᶜ).toOuterMeasure (m : ℝ) x = 0) :
    negligibleDeletionAt m μ F x := by
  have h := tendsto_scaled_ball_mass_div_pow_zero_of_upperDensity_eq_zero m
    (μ.restrict Fᶜ).toOuterMeasure x (show (0 : ℝ) < 2 by norm_num) hzero
  change Tendsto (fun r : ℝ ↦ (μ.restrict Fᶜ) (ball x (2 * r)) / ENNReal.ofReal (r ^ m))
    (𝓝[>] 0) (𝓝 0) at h
  simpa only [negligibleDeletionAt, Measure.restrict_apply isOpen_ball.measurableSet, sdiff_eq] using h
end Preiss
end
end

-- Preiss.Density.LowerBounds
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
theorem lower_density_ge_of_ball_power_lower_bound
    {X : Type*} [PseudoMetricSpace X] (m : ℕ) (μ : OuterMeasure X) (x : X)
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (hball : ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (a * r ^ m) ≤ μ (ball x r)) :
    ENNReal.ofReal (a / 2 ^ m) ≤ dimensional_lower_density μ (m : ℝ) x := by
  refine le_liminf_of_le (h := ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with r hrange
  have hr : 0 < r := hrange.1
  rw [dimensional_density_ratio_closedBall μ (m : ℝ) x hr.le]
  have hden : ENNReal.ofReal ((2 * r) ^ (m : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top)).mpr
  have heq : ENNReal.ofReal (a / 2 ^ m) * ENNReal.ofReal ((2 * r) ^ (m : ℝ)) =
      ENNReal.ofReal (a * r ^ m) := by
    rw [← ENNReal.ofReal_mul (div_nonneg ha (by positivity)), Real.rpow_natCast, mul_pow]
    congr 1
    field_simp
  rw [heq]
  exact (hball r hr hrange.2).trans (measure_mono ball_subset_closedBall)
end Preiss
end

-- Preiss.Density.UpperBounds
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem exists_closedBall_power_bound_of_upperDensity_lt
    {X : Type*} [PseudoMetricSpace X] (m : ℕ) (ν : OuterMeasure X) (x : X)
    {b : ℝ} (hb : 0 < b)
    (h : dimensional_upper_density ν (m : ℝ) x < ENNReal.ofReal b) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ν (closedBall x r) ≤ ENNReal.ofReal ((b * 2 ^ m) * r ^ m) := by
  obtain ⟨R, hR, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_lt_of_upper_density_lt (m : ℝ) x (ENNReal.ofReal b) h)
  refine ⟨R, hR, ?_⟩
  intro r hr hrR
  have hratio := hbound ⟨hr, hrR⟩
  change dimensional_density_ratio ν (m : ℝ) x r < ENNReal.ofReal b at hratio
  rw [dimensional_density_ratio_closedBall ν (m : ℝ) x hr.le] at hratio
  have hden : ENNReal.ofReal ((2 * r) ^ (m : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hmul := (ENNReal.div_lt_iff (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top)).mp hratio
  have heq : ENNReal.ofReal b * ENNReal.ofReal ((2 * r) ^ (m : ℝ)) =
      ENNReal.ofReal ((b * 2 ^ m) * r ^ m) := by
    rw [← ENNReal.ofReal_mul hb.le, Real.rpow_natCast, mul_pow, mul_assoc]
  exact hmul.le.trans_eq heq
theorem exists_closedBall_upper_bound_of_upperDensity_lt_top
    (μ : Measure (Euclidean n)) (x : Euclidean n)
    (h : dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ m) := by
  obtain ⟨u, hu, hutop⟩ := exists_between h
  have hup : 0 < u.toReal :=
    ENNReal.toReal_pos (lt_of_le_of_lt bot_le hu).ne' hutop.ne
  obtain ⟨R, hR, hbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_lt_of_upper_density_lt (m : ℝ) x u hu)
  refine ⟨u.toReal * 2 ^ m, R, by positivity, hR, ?_⟩
  intro r hr hrR
  have hratio := hbound ⟨hr, hrR⟩
  change dimensional_density_ratio μ.toOuterMeasure (m : ℝ) x r < u at hratio
  rw [dimensional_density_ratio_closedBall _ _ _ hr.le] at hratio
  have hden : ENNReal.ofReal ((2 * r) ^ (m : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact Real.rpow_pos_of_pos (by positivity) _
  have hmul := (ENNReal.div_lt_iff (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top)).mp hratio
  have heq : u * ENNReal.ofReal ((2 * r) ^ (m : ℝ)) =
      ENNReal.ofReal ((u.toReal * 2 ^ m) * r ^ m) := by
    calc
      _ = ENNReal.ofReal (u.toReal * (2 * r) ^ (m : ℝ)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hutop.ne]
      _ = _ := by rw [Real.rpow_natCast, mul_pow, mul_assoc]
  exact hmul.le.trans_eq heq
theorem exists_goodBallSet_mem_of_closedBall_upper_bound
    (μ : Measure (Euclidean n)) (x : Euclidean n) (C R : ℝ)
    (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r < R →
      μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ m)) :
    ∃ j k : ℕ, x ∈ goodBallSet (m : ℝ) ((j : ℝ) + 1) k μ := by
  obtain ⟨j, hj⟩ := exists_nat_gt (C * 2 ^ m)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < R / 2 by positivity)
  refine ⟨j, k, ?_⟩
  intro y w hw hwk hxy
  have h2w : 2 * w < R := by linarith [hwk.trans hk]
  have hsub : closedBall y w ⊆ closedBall x (2 * w) := by
    intro z hz
    rw [mem_closedBall] at hz hxy ⊢
    calc
      dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
      _ ≤ w + w := add_le_add hz (by simpa only [dist_comm] using hxy)
      _ = 2 * w := by ring
  calc
    μ (closedBall y w) ≤ μ (closedBall x (2 * w)) := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * (2 * w) ^ m) := hbound _ (by positivity) h2w
    _ ≤ ENNReal.ofReal (((j : ℝ) + 1) * w ^ (m : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_natCast, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hw.le m)
theorem exists_goodBallSet_mem_of_upperDensity_lt_top
    (μ : Measure (Euclidean n)) (x : Euclidean n)
    (h : dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞) :
    ∃ j k : ℕ, x ∈ goodBallSet (m : ℝ) ((j : ℝ) + 1) k μ := by
  obtain ⟨C, R, _, hR, hbound⟩ := exists_closedBall_upper_bound_of_upperDensity_lt_top μ x h
  exact exists_goodBallSet_mem_of_closedBall_upper_bound μ x C R hR hbound
end Preiss
end

-- Preiss.Rectifiability.MarstrandMattila.HausdorffInputs
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem ae_upperPowerBoundAt_restrict_hausdorff (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hfin : Measure.hausdorffMeasure (m : ℝ) E < ∞) :
    ∀ᵐ x ∂((Measure.hausdorffMeasure (m : ℝ)).restrict E),
      UpperPowerBoundAt m ((Measure.hausdorffMeasure (m : ℝ)).restrict E) x := by
  have hEcar : MeasurableSet[(OuterMeasure.mkMetric (X := Euclidean n)
      (fun r : ℝ≥0∞ ↦ r ^ (m : ℝ))).caratheodory] E :=
    (OuterMeasure.mkMetric'_isMetric _).le_caratheodory _ hE
  have hnull := hausdorffMeasure_upperDensity_le_one_ae_mem (s := (m : ℝ))
    (by positivity) E hEcar hfin.ne
  apply (ae_restrict_iff' hE).mpr
  have he : ∀ᵐ x ∂(Measure.hausdorffMeasure (m : ℝ)),
      ¬(x ∈ E ∧ 1 < dimensional_upper_density
        ((Measure.hausdorffMeasure (m : ℝ)).restrict E).toOuterMeasure (m : ℝ) x) :=
    ae_iff.mpr (by simpa only [not_not] using hnull)
  filter_upwards [he] with x hx hxE
  have hle : dimensional_upper_density
      ((Measure.hausdorffMeasure (m : ℝ)).restrict E).toOuterMeasure (m : ℝ) x ≤ 1 :=
    le_of_not_gt fun hh ↦ hx ⟨hxE, hh⟩
  obtain ⟨C, R, hC, hR, hball⟩ := exists_closedBall_upper_bound_of_upperDensity_lt_top
    ((Measure.hausdorffMeasure (m : ℝ)).restrict E) x (hle.trans_lt (by simp))
  exact ⟨C, R, hC, hR, fun r hr hrR ↦ (measure_mono ball_subset_closedBall).trans (hball r hr hrR)⟩
theorem lower_density_pos_of_weakApproximation (μ : Measure (Euclidean n)) (x : Euclidean n)
    (h : MeasureWeaklyLinearlyApproximableAt m μ x) :
    0 < dimensional_lower_density μ.toOuterMeasure (m : ℝ) x := by
  obtain ⟨a, R, ha, hR, hball⟩ := lower_power_bound_of_weakApproximation μ x h
  exact (ENNReal.ofReal_pos.mpr (div_pos ha (by positivity))).trans_le
    (lower_density_ge_of_ball_power_lower_bound m μ.toOuterMeasure x ha.le hR hball)
theorem ae_weaklyLinearlyApproximableAt_subset {E F : Set (Euclidean n)}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hFE : F ⊆ E)
    (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞) (h : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), WeaklyLinearlyApproximableAt m E x) :
    ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict F), WeaklyLinearlyApproximableAt m F x := by
  have hEFcar : MeasurableSet[(Hs_outer (X := Euclidean n) (m : ℝ)).caratheodory] (E \ F) :=
    (OuterMeasure.mkMetric'_isMetric _).le_caratheodory _ (hE.diff hF)
  have hEFfin : (Hs_outer (X := Euclidean n) (m : ℝ)) (E \ F) < ∞ := by
    rw [← hausdorff_measure_eq_outer (m : ℝ) (E \ F)]
    exact (measure_mono sdiff_subset).trans_lt hfin
  have hnull := hausdorffMeasure_upperDensity_eq_zero_ae_notMem (s := (m : ℝ))
    (by positivity) hEFcar hEFfin
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  haveI : IsFiniteMeasure (H.restrict E) := isFiniteMeasure_restrict.mpr hfin.ne
  have houter : (H.restrict (E \ F)).toOuterMeasure =
      OuterMeasure.restrict (E \ F) (OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (m : ℝ))) := by
    rw [Measure.restrict_toOuterMeasure_eq_toOuterMeasure_restrict (hE.diff hF)]
    simp only [H, Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
  have hcompl : (H.restrict E).restrict Fᶜ = H.restrict (E \ F) := by
    rw [Measure.restrict_restrict hF.compl]
    simp only [Set.sdiff_eq, inter_comm]
  have he : ∀ᵐ x ∂H, ¬(x ∉ E \ F ∧ dimensional_upper_density
      (H.restrict (E \ F)).toOuterMeasure (m : ℝ) x ≠ 0) := by
    rw [houter]
    exact ae_iff.mpr (by simpa only [not_not] using hnull)
  apply (ae_restrict_iff' hF).mpr
  have hw := (ae_restrict_iff' hE).mp h
  filter_upwards [hw, he] with x hx hex hxF
  have hzero : dimensional_upper_density (H.restrict (E \ F)).toOuterMeasure (m : ℝ) x = 0 := by
    by_contra hne
    exact hex ⟨fun hxEF ↦ hxEF.2 hxF, hne⟩
  have hdel : negligibleDeletionAt m (H.restrict E) F x := by
    apply negligibleDeletionAt_of_upperDensity_restrict_compl_eq_zero _ F hF x
    simpa only [hcompl] using hzero
  have hres := weakApproximation_restrict_of_negligible_sdiff (H.restrict E) F hF x
    (hx (hFE hxF)) hdel
  simpa only [WeaklyLinearlyApproximableAt, H, Measure.restrict_restrict_of_subset hFE] using hres
theorem exists_upper_mass_small_sdiff_point (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E G : Set (Euclidean n)),
      MeasurableSet E → MeasurableSet G → G ⊆ E → (Measure.hausdorffMeasure (m : ℝ)) E < ∞ → 0 < (Measure.hausdorffMeasure (m : ℝ)) G →
      ∀ t : ℝ, 0 < t → ∃ (a : Euclidean n) (R : ℝ), a ∈ G ∧ 0 < R ∧
        ∀ r : ℝ, 0 < r → r < R →
          ((Measure.hausdorffMeasure (m : ℝ))).restrict E (ball a r) ≤ ENNReal.ofReal (C * r ^ m) ∧
          (Measure.hausdorffMeasure (m : ℝ)) ((E \ G) ∩ ball a (2 * r)) ≤ ENNReal.ofReal (t * r ^ m) := by
  refine ⟨2 * 2 ^ m, by positivity, ?_⟩
  intro E G hE hG hGE hfin hpos t ht
  have hEcar : MeasurableSet[(Hs_outer (X := Euclidean n) (m : ℝ)).caratheodory] E :=
    (OuterMeasure.mkMetric'_isMetric _).le_caratheodory _ hE
  have hinside := hausdorffMeasure_upperDensity_le_one_ae_mem (s := (m : ℝ))
    (by positivity) E hEcar hfin.ne
  have hEGcar : MeasurableSet[(Hs_outer (X := Euclidean n) (m : ℝ)).caratheodory] (E \ G) :=
    (OuterMeasure.mkMetric'_isMetric _).le_caratheodory _ (hE.diff hG)
  have hEGfin : (Hs_outer (X := Euclidean n) (m : ℝ)) (E \ G) < ∞ := by
    rw [← hausdorff_measure_eq_outer (m : ℝ) (E \ G)]
    exact (measure_mono sdiff_subset).trans_lt hfin
  have houtside := hausdorffMeasure_upperDensity_eq_zero_ae_notMem (s := (m : ℝ))
    (by positivity) hEGcar hEGfin
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let ν : OuterMeasure (Euclidean n) :=
    OuterMeasure.restrict (E \ G) (OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (m : ℝ)))
  have hI : ∀ᵐ x ∂H, ¬(x ∈ E ∧ 1 < dimensional_upper_density (H.restrict E).toOuterMeasure (m : ℝ) x) :=
    ae_iff.mpr (by simpa only [not_not] using hinside)
  have hO : ∀ᵐ x ∂H, ¬(x ∉ E \ G ∧ dimensional_upper_density ν (m : ℝ) x ≠ 0) :=
    ae_iff.mpr (by simpa only [not_not] using houtside)
  have hgood : ∀ᵐ x ∂H.restrict G,
      dimensional_upper_density (H.restrict E).toOuterMeasure (m : ℝ) x ≤ 1 ∧
      dimensional_upper_density ν (m : ℝ) x = 0 := by
    apply (ae_restrict_iff' hG).mpr
    filter_upwards [hI, hO] with x hxI hxO hxG
    refine ⟨le_of_not_gt fun hh ↦ hxI ⟨hGE hxG, hh⟩, ?_⟩
    by_contra hne
    exact hxO ⟨fun hxEG ↦ hxEG.2 hxG, hne⟩
  obtain ⟨a, haG, haI, haO⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' hgood
  have hlt : dimensional_upper_density (H.restrict E).toOuterMeasure (m : ℝ) a <
      ENNReal.ofReal 2 := haI.trans_lt (by norm_num)
  obtain ⟨R₁, hR₁, hupper⟩ := exists_closedBall_power_bound_of_upperDensity_lt
    m (H.restrict E).toOuterMeasure a (show (0 : ℝ) < 2 by norm_num) hlt
  have hvan := tendsto_scaled_ball_mass_div_pow_zero_of_upperDensity_eq_zero m ν a
    (show (0 : ℝ) < 2 by norm_num) haO
  obtain ⟨R₂, hR₂, herror⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hvan.eventually_lt_const (ENNReal.ofReal_pos.mpr ht))
  refine ⟨a, min R₁ R₂, haG, lt_min hR₁ hR₂, ?_⟩
  intro r hr hrR
  refine ⟨(measure_mono ball_subset_closedBall).trans
    (hupper r hr (hrR.trans_le (min_le_left _ _))), ?_⟩
  have he := herror ⟨hr, hrR.trans_le (min_le_right _ _)⟩
  have hden : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
  have hmul := (ENNReal.div_lt_iff (Or.inl hden) (Or.inl ENNReal.ofReal_ne_top)).mp he
  have hmass : ν (ball a (2 * r)) = H ((E \ G) ∩ ball a (2 * r)) := by
    dsimp only [ν]
    rw [OuterMeasure.restrict_apply]
    have hH : H.toOuterMeasure = OuterMeasure.mkMetric (fun w : ℝ≥0∞ ↦ w ^ (m : ℝ)) := by
      simp only [H, Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
    rw [← hH]
    change H (ball a (2 * r) ∩ (E \ G)) = H ((E \ G) ∩ ball a (2 * r))
    rw [inter_comm]
  rw [hmass, ← ENNReal.ofReal_mul ht.le] at hmul
  exact hmul.le
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.CompactSelection
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_nested_compact_twoSided_approximation
    (E : Set (Euclidean n)) (hE : MeasurableSet E)
    (hpos : 0 < (Measure.hausdorffMeasure (m : ℝ)) E) (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞)
    (hu : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), UpperPowerBoundAt m (((Measure.hausdorffMeasure (m : ℝ))).restrict E) x)
    (hw : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), WeaklyLinearlyApproximableAt m E x) :
    ∃ (F : Set (Euclidean n)) (δ R₀ : ℝ), IsCompact F ∧ F ⊆ E ∧
      0 < (Measure.hausdorffMeasure (m : ℝ)) F ∧ 0 < δ ∧ 0 < R₀ ∧
      (∀ a ∈ F, ∀ r : ℝ, 0 < r → r < R₀ →
        ENNReal.ofReal (δ * r ^ m) ≤ ((Measure.hausdorffMeasure (m : ℝ))).restrict E (ball a r)) ∧
      ∀ η : ℝ, 0 < η → η < 1 → ∃ (G : Set (Euclidean n)) (γ R : ℝ),
        IsCompact G ∧ G ⊆ F ∧ 0 < (Measure.hausdorffMeasure (m : ℝ)) G ∧ 0 < γ ∧ 0 < R ∧ R < R₀ ∧
        TwoSidedApproximation m (((Measure.hausdorffMeasure (m : ℝ))).restrict E) F G η γ R := by
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let μ := H.restrict E
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin.ne
  let q : ℕ → ℝ := fun N ↦ 1 / (N + 1 : ℝ)
  have hq (N : ℕ) : 0 < q N := by dsimp [q]; positivity
  have hqmono {i j : ℕ} (hij : i ≤ j) : q j ≤ q i :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  let S : ℕ → Set (Euclidean n) := fun N ↦ weakApproximationGoodSet m μ 1 (q N) (q N)
  have hSm (N : ℕ) : MeasurableSet (S N) :=
    (isClosed_weakApproximationGoodSet μ zero_lt_one (hq N) (hq N)).measurableSet
  have hSmono : Monotone S := fun _ _ hij ↦ weakApproximationGoodSet_mono μ (hqmono hij) (hqmono hij)
  have hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃ N, S N := by
    have hh : ∀ᵐ x ∂μ, MeasureWeaklyLinearlyApproximableAt m μ x := hw
    filter_upwards [ae_restrict_of_ae hh] with x hx
    obtain ⟨N, hN⟩ := (weaklyLinearlyApproximableAt_iff_goodSet_exhaustion μ x).mp hx 1 zero_lt_one
    exact mem_iUnion.mpr ⟨N, hN⟩
  have hposE : 0 < μ E := by simpa only [μ, H, Measure.restrict_apply_self] using hpos
  obtain ⟨N, F, hF, hFsub, hFposμ⟩ :=
    exists_pos_compact_subset_of_ae_mem_iUnion μ E hE hposE S hSm hSmono hcover
  have hFE : F ⊆ E := fun x hx ↦ (hFsub hx).1
  have hFμeq : μ F = H F := by
    dsimp only [μ]
    rw [Measure.restrict_apply hF.measurableSet, inter_eq_left.mpr hFE]
  have hFpos : 0 < H F := by simpa only [hFμeq] using hFposμ
  let δ := q N / 2 ^ m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlow : ∀ a ∈ F, ∀ r : ℝ, 0 < r → r < q N →
      ENNReal.ofReal (δ * r ^ m) ≤ μ (ball a r) := by
    intro a ha r hr hrR
    obtain ⟨V, _, hlower⟩ := (hFsub ha).2 (r / 2) (half_pos hr) ((half_lt_self hr).trans hrR)
    have hb : ENNReal.ofReal (q N * (r / 2) ^ m) ≤ μ (closedBall a (r / 2)) := by
      simpa only [one_mul] using hlower a (by simp) (mem_ball_self (half_pos hr))
    have heq : δ * r ^ m = q N * (r / 2) ^ m := by dsimp [δ]; rw [div_pow]; ring
    rw [heq]
    exact hb.trans (measure_mono (closedBall_subset_ball (half_lt_self hr)))
  have hrestrict : μ.restrict F = H.restrict F := Measure.restrict_restrict_of_subset hFE
  have hwF : ∀ᵐ x ∂μ.restrict F, MeasureWeaklyLinearlyApproximableAt m (μ.restrict F) x := by
    rw [hrestrict]
    simpa only [WeaklyLinearlyApproximableAt, H] using ae_weaklyLinearlyApproximableAt_subset hE hF.measurableSet hFE hfin hw
  let ν := μ.restrict Fᶜ
  have hνouter : ν.toOuterMeasure = OuterMeasure.restrict (E \ F)
      (OuterMeasure.mkMetric (fun r : ℝ≥0∞ ↦ r ^ (m : ℝ))) := by
    dsimp only [ν, μ]
    rw [Measure.restrict_restrict hF.measurableSet.compl]
    have hset : Fᶜ ∩ E = E \ F := by rw [Set.sdiff_eq, inter_comm]
    rw [hset, Measure.restrict_toOuterMeasure_eq_toOuterMeasure_restrict (hE.diff hF.measurableSet)]
    simp only [H, Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
  have hEFcar : MeasurableSet[(Hs_outer (X := Euclidean n) (m : ℝ)).caratheodory] (E \ F) :=
    (OuterMeasure.mkMetric'_isMetric _).le_caratheodory _ (hE.diff hF.measurableSet)
  have hEFfin : (Hs_outer (X := Euclidean n) (m : ℝ)) (E \ F) < ∞ := by
    rw [← hausdorff_measure_eq_outer (m : ℝ) (E \ F)]
    exact (measure_mono sdiff_subset).trans_lt hfin
  have hnull := hausdorffMeasure_upperDensity_eq_zero_ae_notMem (s := (m : ℝ))
    (by positivity) hEFcar hEFfin
  have hO : ∀ᵐ x ∂H, ¬(x ∉ E \ F ∧ dimensional_upper_density ν.toOuterMeasure (m : ℝ) x ≠ 0) := by
    rw [hνouter]
    exact ae_iff.mpr (by simpa only [not_not] using hnull)
  have hsmall : ∀ᵐ x ∂μ.restrict F, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → (μ.restrict Fᶜ) (ball x r) ≤ ENNReal.ofReal (ε * r ^ m) := by
    rw [hrestrict]
    apply (ae_restrict_iff' hF.measurableSet).mpr
    filter_upwards [hO] with x hx hxF ε hε
    have hzero : dimensional_upper_density ν.toOuterMeasure (m : ℝ) x = 0 := by
      by_contra hne
      exact hx ⟨fun hxEF ↦ hxEF.2 hxF, hne⟩
    have hb : 0 < ε / 2 ^ m := by positivity
    have hlt : dimensional_upper_density ν.toOuterMeasure (m : ℝ) x <
        ENNReal.ofReal (ε / 2 ^ m) := by rw [hzero]; exact ENNReal.ofReal_pos.mpr hb
    obtain ⟨R, hR, hbound⟩ := exists_closedBall_power_bound_of_upperDensity_lt m ν.toOuterMeasure x hb hlt
    refine ⟨R, hR, ?_⟩
    intro r hr hrR
    have hh := hbound r hr hrR
    rw [div_mul_cancel₀ _ (show (2 : ℝ) ^ m ≠ 0 by positivity)] at hh
    exact (measure_mono ball_subset_closedBall).trans hh
  refine ⟨F, δ, q N, hF, hFE, hFpos, hδ, hq N, hlow, ?_⟩
  intro η hη hη1
  obtain ⟨G, γ, R, hG, hGF, hGposμ, hγ, hR, hRR, happ⟩ :=
    exists_compact_twoSided_approximation_of_uniform_lower_bound μ F hF hFposμ hδ (hq N) hlow hwF hsmall hη hη1
  have hGE := hGF.trans hFE
  have hGμeq : μ G = H G := by
    dsimp only [μ]
    rw [Measure.restrict_apply hG.measurableSet, inter_eq_left.mpr hGE]
  refine ⟨G, γ, R, hG, hGF, ?_, hγ, hR, hRR, happ⟩
  simpa only [hGμeq] using hGposμ
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.PackingContradiction
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem false_of_null_projections_and_uniform_weakApproximation
    (hm : 0 < m) (hmn : m ≤ n) (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hpos : 0 < (Measure.hausdorffMeasure (m : ℝ)) E) (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞)
    (hu : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), UpperPowerBoundAt m (((Measure.hausdorffMeasure (m : ℝ))).restrict E) x)
    (hw : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), WeaklyLinearlyApproximableAt m E x)
    (hproj : ∀ V : Plane m n, (Measure.hausdorffMeasure (m : ℝ)) (proj V '' E) = 0) : False := by
  let H : Measure (Euclidean n) := Measure.hausdorffMeasure (m : ℝ)
  let μ := H.restrict E
  obtain ⟨C, hC, hpoint⟩ := exists_upper_mass_small_sdiff_point m n
  obtain ⟨F, δ, R₀, hF, hFE, hFpos, hδ, hR₀, hlower, hselect⟩ :=
    exists_nested_compact_twoSided_approximation E hE hpos hfin hu hw
  apply false_of_compact_twoSided_approximation hm μ F hδ hR₀ hC hlower ?_ ?_
  · intro η hη hη1
    obtain ⟨G, γ, R, hG, hGF, hGpos, hγ, hR, hRR₀, happ⟩ := hselect η hη hη1
    refine ⟨G, γ, R, hG, hGF, hγ, hR, hRR₀, happ, ?_⟩
    intro t ht
    obtain ⟨a, R', ha, hR', hbound⟩ := hpoint E G hE hG.isClosed.measurableSet
      (hGF.trans hFE) hfin hGpos t ht
    refine ⟨a, R', ha, hR', ?_⟩
    intro r hr hrR'
    refine ⟨(hbound r hr hrR').1, ?_⟩
    dsimp only [μ]
    rw [Measure.restrict_apply (isOpen_ball.measurableSet.diff hG.isClosed.measurableSet)]
    have heq : (ball a (2 * r) \ G) ∩ E = (E \ G) ∩ ball a (2 * r) := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [heq]
    exact (hbound r hr hrR').2
  · intro V
    exact measure_mono_null (image_mono hFE) (hproj V)
end Preiss
end
end

-- Preiss.Rectifiability.MarstrandMattila.SetCriterion
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem countablyRectifiable_of_ae_weaklyLinearlyApproximableAt
    (hm : 0 < m) (hmn : m ≤ n) (E : Set (Euclidean n))
    (hE : MeasurableSet E) (hfin : (Measure.hausdorffMeasure (m : ℝ)) E < ∞)
    (hw : ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict E), WeaklyLinearlyApproximableAt m E x) :
    CountablyRectifiable m E := by
  obtain ⟨R, U, hR, hU, _, hRU, hRrect, hUpure⟩ :=
    exists_rectifiable_purelyUnrectifiable_partition E hE hfin
  have hUE : U ⊆ E := by
    intro x hx
    rw [← hRU]
    exact Or.inr hx
  have hUfin : (Measure.hausdorffMeasure (m : ℝ)) U < ∞ :=
    (measure_mono hUE).trans_lt hfin
  have hUw := ae_weaklyLinearlyApproximableAt_subset hE hU hUE hfin hw
  have hUnull : (Measure.hausdorffMeasure (m : ℝ)) U = 0 := by
    by_contra hne
    have hpos : 0 < (Measure.hausdorffMeasure (m : ℝ)) U := pos_iff_ne_zero.mpr hne
    exact false_of_null_projections_and_uniform_weakApproximation hm hmn U hU hpos hUfin
      (ae_upperPowerBoundAt_restrict_hausdorff U hU hUfin) hUw
      (measure_projection_eq_zero_of_purelyUnrectifiable_weakApproximation hm hmn U hU hUfin hUpure hUw)
  apply countablyRectifiable_of_sdiff_null hRrect
  apply measure_mono_null ?_ hUnull
  intro x hx
  have hxRU : x ∈ R ∪ U := by rw [hRU]; exact hx.1
  exact hxRU.resolve_left hx.2
end Preiss
end
end

-- Preiss.Density.HausdorffComparison
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem absolutelyContinuous_hausdorff_of_upper_density_finite
    (μ : Measure (Euclidean n))
    (h : ∀ᵐ x ∂μ, dimensional_upper_density μ.toOuterMeasure (m : ℝ) x < ∞) :
    μ ≪ (Measure.hausdorffMeasure (m : ℝ)) := by
  let S : ℕ × ℕ → Set (Euclidean n) := fun i => goodBallSet (m : ℝ) ((i.1 : ℝ) + 1) i.2 μ
  have hS (i : ℕ × ℕ) : MeasurableSet (S i) := (isClosed_goodBallSet _ _ _ μ).measurableSet
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ i, S i := by
    filter_upwards [h] with x hx
    obtain ⟨j, k, hjk⟩ := exists_goodBallSet_mem_of_upperDensity_lt_top μ x hx
    exact mem_iUnion.mpr ⟨(j, k), hjk⟩
  intro t ht
  have hnull (i : ℕ × ℕ) : μ (t ∩ S i) = 0 := by
    have hbound : μ.restrict (S i) ≤ ENNReal.ofReal ((i.1 : ℝ) + 1) •
        (Measure.hausdorffMeasure (m : ℝ)).restrict (S i) := by
      apply measure_restrict_le_hausdorff_of_uniform_ball_upper_bound m μ (S i) (hS i)
        ((i.1 : ℝ) + 1) (1 / ((i.2 : ℝ) + 1)) (by positivity) (by positivity)
      intro x hx r hr hrR
      exact (measure_mono ball_subset_closedBall).trans
        (by simpa only [Real.rpow_natCast] using hx x r hr hrR (mem_closedBall_self hr.le))
    have hle := Measure.le_iff'.mp hbound t
    have htS : (Measure.hausdorffMeasure (m : ℝ)) (t ∩ S i) = 0 :=
      measure_mono_null inter_subset_left ht
    simpa only [Measure.restrict_apply' (hS i), Measure.smul_apply, smul_eq_mul,
      htS, mul_zero, nonpos_iff_eq_zero] using hle
  have hnullUnion : μ (⋃ i, t ∩ S i) = 0 := measure_iUnion_null hnull
  have hnullOutside : μ (⋃ i, S i)ᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcover] with x hx
    exact fun hxnot => hxnot hx
  apply measure_mono_null (t := (⋃ i, t ∩ S i) ∪ (⋃ i, S i)ᶜ) ?_
    (measure_union_null hnullUnion hnullOutside)
  intro x hx
  by_cases hxc : x ∈ ⋃ i, S i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hxc
    exact Or.inl (mem_iUnion.mpr ⟨i, hx, hi⟩)
  · exact Or.inr hxc
end Preiss
end
end

-- Preiss.Density.FinitePieces
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem exists_goodSet_mem_of_density_bounds (μ : Measure (Euclidean n))
    (x : Euclidean n) (h : HasPositiveFiniteDensitiesAt m μ x) :
    ∃ (p q : ℚ) (k : ℕ), 0 < (p : ℝ) ∧ 0 < (q : ℝ) ∧
      x ∈ goodSet (m : ℝ) (p : ℝ) (q : ℝ) k μ := by
  have hratio : 0 < RatioOfDensities (m : ℝ) μ x :=
    ENNReal.div_pos h.1.ne' h.2.ne
  obtain ⟨θ, _, hθ, hθratio⟩ := ENNReal.lt_iff_exists_real_btwn.mp hratio
  have hx : x ∈ positiveFiniteDensitySet (m : ℝ) μ :=
    ⟨h.1, lower_le_upper_density (m : ℝ) x, h.2⟩
  obtain ⟨p, q, k, hp, hq, _, _, hxg⟩ :=
    exists_goodSet_mem hx (ENNReal.ofReal_pos.mp hθ) hθratio
  exact ⟨p, q, k, hp, hq, hxg⟩
theorem exists_finite_hausdorff_pieces_of_density_bounds
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (h : ∀ᵐ x ∂μ, HasPositiveFiniteDensitiesAt m μ x) :
    ∃ S : ℕ → Set (Euclidean n), (∀ j, MeasurableSet (S j)) ∧
      (∀ j, Bornology.IsBounded (S j)) ∧
      (∀ j, (Measure.hausdorffMeasure (m : ℝ)) (S j) < ∞) ∧
      μ (⋃ j, S j)ᶜ = 0 ∧ ∀ j, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ENNReal.ofReal a • (Measure.hausdorffMeasure (m : ℝ)).restrict (S j) ≤ μ.restrict (S j) ∧
        μ.restrict (S j) ≤ ENNReal.ofReal b • (Measure.hausdorffMeasure (m : ℝ)).restrict (S j) := by
  classical
  let I := {p : ℚ // 0 < (p : ℝ)} × {q : ℚ // 0 < (q : ℝ)} × ℕ × ℕ
  let T : I → Set (Euclidean n) := fun i ↦
    goodSet (m : ℝ) (i.1.val : ℝ) (i.2.1.val : ℝ) i.2.2.1 μ ∩
      closedBall 0 (i.2.2.2 : ℝ)
  have hT (i : I) : MeasurableSet (T i) :=
    ((isClosed_goodSet _ _ _ _ μ).inter isClosed_closedBall).measurableSet
  have hTb (i : I) : Bornology.IsBounded (T i) :=
    isBounded_closedBall.subset inter_subset_right
  obtain ⟨C, hC, hlower⟩ := hausdorff_restrict_le_measure_of_ball_bounds m n
  have hlo (i : I) : (Measure.hausdorffMeasure (m : ℝ)).restrict (T i) ≤
      ENNReal.ofReal (C / ((i.1.val : ℝ) / 2 ^ m)) • μ.restrict (T i) := by
    apply hlower μ (T i) ((i.1.val : ℝ) / 2 ^ m) (1 / (i.2.2.1 + 1 : ℝ))
      (hT i) (div_pos i.1.property (by positivity)) (by positivity)
    intro x hx r hr hrR
    have hhalf : r / 2 < 1 / (i.2.2.1 + 1 : ℝ) := by linarith
    have hb := (hx.1 (r / 2) (by positivity) hhalf).1
    have heq : (i.1.val : ℝ) * (r / 2) ^ (m : ℝ) =
        ((i.1.val : ℝ) / 2 ^ m) * r ^ m := by
      rw [Real.rpow_natCast, div_pow]
      ring
    rw [heq] at hb
    exact hb.trans (measure_mono (closedBall_subset_ball (by linarith : r / 2 < r)))
  have hhi (i : I) : μ.restrict (T i) ≤
      ENNReal.ofReal (i.2.1.val : ℝ) • (Measure.hausdorffMeasure (m : ℝ)).restrict (T i) := by
    apply measure_restrict_le_hausdorff_of_uniform_ball_upper_bound m μ (T i) (hT i)
      (i.2.1.val : ℝ) (1 / (i.2.2.1 + 1 : ℝ)) i.2.1.property (by positivity)
    intro x hx r hr hrR
    exact (measure_mono ball_subset_closedBall).trans
      (by simpa only [Real.rpow_natCast] using (hx.1 r hr hrR).2)
  have hfinite (i : I) : (Measure.hausdorffMeasure (m : ℝ)) (T i) < ∞ := by
    have hi := Measure.le_iff'.mp (hlo i) (T i)
    simp only [Measure.restrict_apply' (hT i), inter_self, Measure.smul_apply, smul_eq_mul] at hi
    have hμfin : μ (T i) < ∞ := (hTb i).measure_lt_top
    exact hi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμfin)
  have hI : (Set.univ : Set I).Nonempty :=
    ⟨(⟨1, by norm_num⟩, ⟨1, by norm_num⟩, 0, 0), mem_univ _⟩
  obtain ⟨e, he⟩ := (Set.to_countable (Set.univ : Set I)).exists_eq_range hI
  have hsurj : Function.Surjective e := by
    intro i
    have hi : i ∈ Set.range e := by rw [← he]; exact mem_univ _
    exact hi
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ j, T (e j) := by
    filter_upwards [h] with x hx
    obtain ⟨p, q, k, hp, hq, hxg⟩ := exists_goodSet_mem_of_density_bounds μ x hx
    obtain ⟨l, hl⟩ := exists_nat_gt ‖x‖
    let i : I := (⟨p, hp⟩, ⟨q, hq⟩, k, l)
    obtain ⟨j, hj⟩ := hsurj i
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [hj]
    exact ⟨hxg, by simpa only [mem_closedBall, dist_zero_right] using hl.le⟩
  refine ⟨fun j ↦ T (e j), fun j ↦ hT (e j), fun j ↦ hTb (e j),
    fun j ↦ hfinite (e j), ?_, ?_⟩
  · apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hcover] with x hx
    exact fun hxnot ↦ hxnot hx
  · intro j
    let d : ℝ := C / (((e j).1.val : ℝ) / 2 ^ m)
    have hd : 0 < d := div_pos hC (div_pos (e j).1.property (by positivity))
    refine ⟨1 / d, ((e j).2.1.val : ℝ), one_div_pos.mpr hd, (e j).2.1.property, ?_, hhi (e j)⟩
    apply Measure.le_iff'.mpr
    intro A
    rw [Measure.smul_apply, smul_eq_mul]
    have hi := Measure.le_iff'.mp (hlo (e j)) A
    simp only [Measure.smul_apply, smul_eq_mul] at hi
    change (Measure.hausdorffMeasure (m : ℝ)).restrict (T (e j)) A ≤
      ENNReal.ofReal d * μ.restrict (T (e j)) A at hi
    calc
      ENNReal.ofReal (1 / d) * (Measure.hausdorffMeasure (m : ℝ)).restrict (T (e j)) A
          ≤ ENNReal.ofReal (1 / d) * (ENNReal.ofReal d * μ.restrict (T (e j)) A) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ = μ.restrict (T (e j)) A := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel hd.ne', ENNReal.ofReal_one, one_mul]
end Preiss
end
end

-- Preiss.Tangent.ApproximationScaling
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem dimensionalBlowup_apply_lt_iff (μ : Measure (Euclidean n)) (x : Euclidean n)
    {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {S : Set (Euclidean n)} (hS : MeasurableSet S) :
    dimensionalBlowup m μ x r S < ENNReal.ofReal a ↔
      μ ((fun y => r⁻¹ • (y - x)) ⁻¹' S) < ENNReal.ofReal (a * r ^ m) := by
  have hD : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
  rw [dimensionalBlowup, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) hS, ← ENNReal.div_eq_inv_mul,
    ENNReal.div_lt_iff (Or.inl hD) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul ha]
theorem le_dimensionalBlowup_apply_iff (μ : Measure (Euclidean n)) (x : Euclidean n)
    {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) {S : Set (Euclidean n)} (hS : MeasurableSet S) :
    ENNReal.ofReal a ≤ dimensionalBlowup m μ x r S ↔
      ENNReal.ofReal (a * r ^ m) ≤ μ ((fun y => r⁻¹ • (y - x)) ⁻¹' S) := by
  have hD : ENNReal.ofReal (r ^ m) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr m)).ne'
  rw [dimensionalBlowup, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) hS, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hD) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul ha]
theorem weakApproximation_scale_of_normalized_bounds
    (μ : Measure (Euclidean n)) (x : Euclidean n) (V : Plane m n)
    {r η a : ℝ} (hr : 0 < r) (hη : 0 < η) (ha : 0 ≤ a)
    (hup : dimensionalBlowup m μ x r
      (closedBall 0 1 ∩ {z | η ≤ infDist z (V.1 : Set (Euclidean n))}) < ENNReal.ofReal η)
    (hlo : ∀ z : Euclidean n, z ∈ V.1 → z ∈ closedBall 0 1 →
      ENNReal.ofReal a ≤ dimensionalBlowup m μ x r (ball z η)) :
    μ (ball x r \ {z | infDist (z-x) (V.1 : Set (Euclidean n)) ≤ η*r}) <
      ENNReal.ofReal (η*r^m) ∧
    ∀ z : Euclidean n, z-x ∈ V.1 → z ∈ ball x r →
      ENNReal.ofReal (a*r^m) ≤ μ (ball z (η*r)) := by
  let K : Set (Euclidean n) := closedBall 0 1 ∩
    {z | η ≤ infDist z (V.1 : Set (Euclidean n))}
  have hK : MeasurableSet K := measurableSet_closedBall.inter
    (isClosed_le continuous_const (continuous_infDist_pt _)).measurableSet
  have hnorm (z : Euclidean n) : ‖r⁻¹ • (z-x)‖ = r⁻¹ * ‖z-x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  constructor
  · have hmass := (dimensionalBlowup_apply_lt_iff μ x hr hη.le hK).mp hup
    apply lt_of_le_of_lt (measure_mono ?_) hmass
    intro z hz
    have hzball : ‖z-x‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz.1
    have hzaway : η*r < infDist (z-x) (V.1 : Set (Euclidean n)) := lt_of_not_ge hz.2
    change r⁻¹ • (z-x) ∈ K
    constructor
    · rw [mem_closedBall, dist_zero_right, hnorm]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hzball) |>.le
    · rw [Set.mem_setOf_eq, infDist_smul_plane, Real.norm_of_nonneg (inv_pos.mpr hr).le]
      exact (le_inv_mul_iff₀ hr).mpr (by nlinarith)
  · intro z hzV hzB
    let w : Euclidean n := r⁻¹ • (z-x)
    have hwV : w ∈ V.1 := V.1.smul_mem _ hzV
    have hwB : w ∈ closedBall 0 1 := by
      rw [mem_closedBall, dist_zero_right]
      change ‖r⁻¹ • (z-x)‖ ≤ 1
      rw [hnorm]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa only [one_mul, mul_one, mem_ball, dist_eq_norm] using hzB) |>.le
    have hmass := (le_dimensionalBlowup_apply_iff μ x hr ha measurableSet_ball).mp (hlo w hwV hwB)
    have hcenter : x + r • w = z := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    change ENNReal.ofReal (a*r^m) ≤ μ (blowUpMap x r ⁻¹' ball w η) at hmass
    rw [blowUpMap_preimage_ball' x w hr η, hcenter, mul_comm r η] at hmass
    exact hmass
end Preiss
end
end

-- Preiss.Analysis.SequentialScale
section
open Filter Topology
namespace Preiss
theorem exists_uniform_scale_of_subsequence_property
    (P : ℝ → ℝ → Prop)
    (hmono : ∀ {a b r : ℝ}, 0 < a → a ≤ b → P b r → P a r)
    (hseq : ∀ (r : ℕ → ℝ), (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ᶠ i in atTop, P a (r (φ i))) :
    ∃ a : ℝ, 0 < a ∧ ∃ R : ℝ, 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → P a r := by
  classical
  by_contra h
  push_neg at h
  let ε (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  have hε (i : ℕ) : 0 < ε i := by dsimp [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hr hrε hbad using fun i => h (ε i) (hε i) (ε i) (hε i)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun i => (hr i).le) (fun i => (hrε i).le) hε0
  obtain ⟨φ, hφ, a, ha, hev⟩ := hseq r hr hr0
  have hsmall : ∀ᶠ i in atTop, ε (φ i) < a :=
    (hε0.comp hφ.tendsto_atTop).eventually_lt_const ha
  obtain ⟨i, hi, hia⟩ := (hev.and hsmall).exists
  exact hbad (φ i) (hmono (hε _) hia.le hi)
end Preiss
end

-- Preiss.Analysis.Vague.CompactMass
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {n : ℕ}
theorem tendsto_mass_compact_null_of_vague
    (ν : ℕ → Measure (Euclidean n)) (μ : Measure (Euclidean n))
    (hν : ∀ i, (ν i).Regular) (hμ : μ.Regular)
    (hlim : Measure.WeaklyConverges ν μ) {K : Set (Euclidean n)}
    (hK : IsCompact K) (hzero : μ K = 0) :
    Tendsto (fun i => ν i K) atTop (𝓝 0) := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds ν μ hν hμ).mp hlim
  apply tendsto_of_le_liminf_of_limsup_le
    (show (0 : ℝ≥0∞) ≤ atTop.liminf (fun i => ν i K) from zero_le)
  simpa only [hzero] using hb.1 K hK
theorem eventually_uniform_ball_mass_lower_bound_of_vague
    (ν : ℕ → Measure (Euclidean n)) (μ : Measure (Euclidean n))
    (hν : ∀ i, (ν i).Regular) (hμ : μ.Regular)
    (hlim : Measure.WeaklyConverges ν μ) {K : Set (Euclidean n)}
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ z ∈ K, 0 < μ (ball z (η / 2))) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, ∀ z ∈ K,
      ENNReal.ofReal a ≤ ν i (ball z η) := by
  classical
  letI : μ.Regular := hμ
  by_cases hne : K.Nonempty
  swap
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro i z hz
    exact False.elim (hne ⟨z, hz⟩)
  let a (z : K) : ℝ := (μ (ball z.val (η / 2))).toReal / 2
  have ha (z : K) : 0 < a z :=
    div_pos (ENNReal.toReal_pos (hpos z z.property).ne' measure_ball_ne_top) (by norm_num)
  have halt (z : K) : ENNReal.ofReal (a z) < μ (ball z.val (η / 2)) := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal (ha z).le measure_ball_ne_top).mpr
    dsimp [a]
    have hp := ENNReal.toReal_pos (hpos z z.property).ne' measure_ball_ne_top
    linarith
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds ν μ hν hμ).mp hlim
  have hev (z : K) : ∀ᶠ i in atTop,
      ENNReal.ofReal (a z) < ν i (ball z.val (η / 2)) :=
    eventually_lt_of_lt_liminf ((halt z).trans_le (hb.2 _ isOpen_ball))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun z : K => ball z.val (η / 2)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (by linarith)⟩)
  have hsne : s.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨w, hw, _⟩ := mem_iUnion₂.mp (hs hz)
    exact ⟨w, hw⟩
  refine ⟨s.inf' hsne a, (Finset.lt_inf'_iff _).mpr (fun z _ => ha z), ?_⟩
  have hall : ∀ᶠ i in atTop, ∀ z ∈ s,
      ENNReal.ofReal (a z) < ν i (ball z.val (η / 2)) :=
    (Filter.eventually_all_finset s).mpr (fun z _ => hev z)
  filter_upwards [hall] with i hi z hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hs hz)
  have hsub : ball w.val (η / 2) ⊆ ball z η := by
    intro y hy
    have h1 := mem_ball.mp hy
    have h2 := mem_ball.mp hzw
    have htriangle := dist_triangle y w.val z
    rw [dist_comm w.val z] at htriangle
    exact mem_ball.mpr (by linarith)
  exact (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hw)).trans
    ((hi w hw).le.trans (measure_mono hsub))
end Preiss
end
end

-- Preiss.Tangent.FlatApproximation
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem tendsto_mass_outside_tube_of_flat_limit
    (ν : ℕ → Measure (Euclidean n)) (hν : ∀ i, (ν i).Regular)
    (V : Plane m n) {c : ℝ≥0∞} (hc : 0 < c) (hcfin : c < ∞)
    (hlim : Measure.WeaklyConverges ν (flatOn V c)) {η R : ℝ}
    (hη : 0 < η) (hR : 0 < R) :
    Tendsto (fun i ↦ ν i (closedBall 0 R ∩
      {z | η ≤ infDist z (V.1 : Set (Euclidean n))})) atTop (𝓝 0) := by
  let K : Set (Euclidean n) := closedBall 0 R ∩
    {z | η ≤ infDist z (V.1 : Set (Euclidean n))}
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt _))
  apply tendsto_mass_compact_null_of_vague ν (flatOn V c) hν
    (regular_flatOn V hcfin.ne) hlim hK
  have hempty : K ∩ (V.1 : Set (Euclidean n)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hd : infDist z (V.1 : Set (Euclidean n)) = 0 := infDist_zero_of_mem hz.2
    exact (not_le_of_gt hη) (hd ▸ hz.1.2)
  rw [flatOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hK.measurableSet,
    hempty, measure_empty, mul_zero]
theorem eventually_ball_mass_lower_bound_of_flat_limit
    (ν : ℕ → Measure (Euclidean n)) (hν : ∀ i, (ν i).Regular)
    (V : Plane m n) {c : ℝ≥0∞} (hc : 0 < c) (hcfin : c < ∞)
    (hlim : Measure.WeaklyConverges ν (flatOn V c)) {η R : ℝ}
    (hη : 0 < η) (hR : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in atTop, ∀ z : Euclidean n,
      z ∈ V.1 → z ∈ closedBall 0 R → ENNReal.ofReal a ≤ ν i (ball z η) := by
  have hK : IsCompact (closedBall (0 : Euclidean n) R ∩ (V.1 : Set (Euclidean n))) :=
    (isCompact_closedBall 0 R).inter_right V.1.closed_of_finiteDimensional
  obtain ⟨a, ha, he⟩ := eventually_uniform_ball_mass_lower_bound_of_vague ν (flatOn V c)
    hν (regular_flatOn V hcfin.ne) hlim hK hη
    (fun z hz => flatOn_ball_pos V hc hz.2 (by linarith))
  refine ⟨a, ha, ?_⟩
  filter_upwards [he] with i hi z hzV hzB
  exact hi z ⟨hzB, hzV⟩
theorem weaklyLinearlyApproximableAt_of_all_tangents_flat
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] (x : Euclidean n)
    (hd : HasPositiveFiniteDensitiesAt m μ x)
    (ht : ∀ ν, IsTangentMeasure μ ν x → IsFlat m ν) :
    MeasureWeaklyLinearlyApproximableAt m μ x := by
  intro η hη
  let P (a r : ℝ) : Prop := 0 < r → ∃ V : Plane m n,
    μ (ball x r \ {z | infDist (z-x) (V.1 : Set (Euclidean n)) ≤ η*r}) <
      ENNReal.ofReal (η*r^m) ∧
    ∀ z : Euclidean n, z-x ∈ V.1 → z ∈ ball x r →
      ENNReal.ofReal (a*r^m) ≤ μ (ball z (η*r))
  have hmono : ∀ {a b r : ℝ}, 0 < a → a ≤ b → P b r → P a r := by
    intro a b r ha hab hb hr
    obtain ⟨V, hup, hlo⟩ := hb hr
    refine ⟨V, hup, ?_⟩
    intro z hzV hzB
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hab (pow_nonneg hr.le m))).trans (hlo z hzV hzB)
  have hseq : ∀ (r : ℕ → ℝ), (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ᶠ i in atTop, P a (r (φ i)) := by
    intro r hr hr0
    obtain ⟨φ, hν, hφ, hreg, hne, hlim, htan⟩ :=
      exists_dimensional_tangent_subseq_of_density_bounds μ x hd r hr hr0
    obtain ⟨V, c, hc, hcfin, heq⟩ := ht hν htan
    change hν = flatOn V c at heq
    subst hν
    have hregseq (i : ℕ) : (dimensionalBlowup m μ x (r (φ i))).Regular :=
      regular_dimensionalBlowup μ inferInstance x (hr (φ i))
    obtain ⟨a, ha, hlo⟩ := eventually_ball_mass_lower_bound_of_flat_limit _ hregseq V hc hcfin
      hlim hη (show (0 : ℝ) < 1 by norm_num)
    have hup := (tendsto_mass_outside_tube_of_flat_limit _ hregseq V hc hcfin hlim hη
      (show (0 : ℝ) < 1 by norm_num)).eventually_lt_const (ENNReal.ofReal_pos.mpr hη)
    refine ⟨φ, hφ, a, ha, ?_⟩
    filter_upwards [hup, hlo] with i hiup hilow
    intro hri
    exact ⟨V, weakApproximation_scale_of_normalized_bounds μ x V hri hη ha.le hiup hilow⟩
  obtain ⟨a, ha, R, hR, hP⟩ := exists_uniform_scale_of_subsequence_property P hmono hseq
  exact ⟨a, ha, R, hR, fun r hr hrR => hP r hr hrR hr⟩
end Preiss
end
end

-- Preiss.Tangent.Restriction
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {n : ℕ}
theorem ae_isTangentMeasure_iff_of_absolutelyContinuous
    (μ ν : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνμ : ν ≪ μ) :
    ∀ᵐ x ∂ν, ∀ ξ, IsTangentMeasure μ ξ x ↔ IsTangentMeasure ν ξ x := by
  let φ : Euclidean n → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hφint : Integrable φ μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (ν := μ) (measure_ne_top ν univ))
  apply isTangentMeasure_iff_ae_of_density μ ν inferInstance inferInstance φ
    (fun x ↦ ENNReal.toReal_nonneg) hφint.locallyIntegrable
  intro B hB
  dsimp only [φ]
  rw [Measure.setIntegral_toReal_rnDeriv' hνμ hB]
  exact (ENNReal.ofReal_toReal (measure_ne_top ν B)).symm
end Preiss
end

-- Preiss.Density.AbsoluteContinuous
section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace Preiss
variable {m n : ℕ}
theorem ae_hasPositiveFiniteDensitiesAt_of_absolutelyContinuous
    (μ ν : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hνμ : ν ≪ μ) (hd : ∀ᵐ x ∂μ, HasPositiveFiniteDensitiesAt m μ x) :
    ∀ᵐ x ∂ν, HasPositiveFiniteDensitiesAt m ν x := by
  have hRNpos : ∀ᵐ x ∂ν, 0 < ν.rnDeriv μ x := Measure.rnDeriv_pos hνμ
  have hRNfin : ∀ᵐ x ∂ν, ν.rnDeriv μ x < ∞ :=
    hνμ.ae_le (Measure.rnDeriv_lt_top ν μ)
  filter_upwards [hνμ.ae_le hd, hRNpos, hRNfin,
    hνμ.ae_le (Besicovitch.ae_tendsto_rnDeriv ν μ)] with x hx hpos hfin ht
  obtain ⟨c, hc, hclow⟩ := exists_between hx.1
  obtain ⟨d, hdupp, hdtop⟩ := exists_between hx.2
  obtain ⟨a, ha, haRN⟩ := exists_between hpos
  obtain ⟨b, hbRN, hbtop⟩ := exists_between hfin
  have hrat : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      a * c ≤ dimensional_density_ratio ν.toOuterMeasure (m : ℝ) x r ∧
      dimensional_density_ratio ν.toOuterMeasure (m : ℝ) x r ≤ b * d := by
    filter_upwards [eventually_gt_of_lower_density_gt (m : ℝ) x c hclow,
      eventually_lt_of_upper_density_lt (m : ℝ) x d hdupp,
      ht.eventually (Ioo_mem_nhds haRN hbRN), self_mem_nhdsWithin] with r hrc hrd hrRN hr
    have hμ0 : μ (closedBall x r) ≠ 0 := by
      intro hz
      rw [dimensional_density_ratio_closedBall _ _ _ hr.le] at hrc
      change c < μ (closedBall x r) / ENNReal.ofReal ((2 * r) ^ (m : ℝ)) at hrc
      rw [hz, ENNReal.zero_div] at hrc
      exact (not_lt_of_ge hc.le) hrc
    have hμtop : μ (closedBall x r) ≠ ∞ :=
      (isCompact_closedBall x r).measure_lt_top.ne
    have heq : dimensional_density_ratio ν.toOuterMeasure (m : ℝ) x r =
        (ν (closedBall x r) / μ (closedBall x r)) *
          dimensional_density_ratio μ.toOuterMeasure (m : ℝ) x r := by
      rw [dimensional_density_ratio_closedBall _ _ _ hr.le,
        dimensional_density_ratio_closedBall _ _ _ hr.le]
      change ν (closedBall x r) / ENNReal.ofReal ((2 * r) ^ (m : ℝ)) =
        (ν (closedBall x r) / μ (closedBall x r)) *
          (μ (closedBall x r) / ENNReal.ofReal ((2 * r) ^ (m : ℝ)))
      simp only [div_eq_mul_inv]
      calc
        _ = ν (closedBall x r) *
            ((μ (closedBall x r))⁻¹ * μ (closedBall x r) *
              (ENNReal.ofReal ((2 * r) ^ (m : ℝ)))⁻¹) := by
          rw [ENNReal.inv_mul_cancel hμ0 hμtop, one_mul]
        _ = _ := by ac_rfl
    rw [heq]
    exact ⟨mul_le_mul' hrRN.1.le hrc.le, mul_le_mul' hrRN.2.le hrd.le⟩
  refine ⟨(ENNReal.mul_pos ha.ne' hc.ne').trans_le ?_, ?_⟩
  · exact le_liminf_of_le (h := hrat.mono fun _ h ↦ h.1)
  · exact (limsup_le_of_le (h := hrat.mono fun _ h ↦ h.2)).trans_lt
      (ENNReal.mul_lt_top hbtop hdtop)
end Preiss
end

-- Preiss.Rectifiability.MarstrandMattila.MeasureCriterion
section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Preiss
variable {m n : ℕ}
theorem ae_density_bounds_and_flat_tangents_restrict_hausdorff
    (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (S : Set (Euclidean n)) (hS : MeasurableSet S) (hfin : (Measure.hausdorffMeasure (m : ℝ)) S < ∞)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : ENNReal.ofReal a • ((Measure.hausdorffMeasure (m : ℝ))).restrict S ≤ μ.restrict S)
    (hhi : μ.restrict S ≤ ENNReal.ofReal b • ((Measure.hausdorffMeasure (m : ℝ))).restrict S)
    (hd : ∀ᵐ x ∂μ, HasPositiveFiniteDensitiesAt m μ x)
    (ht : ∀ᵐ x ∂μ, ∀ ν, IsTangentMeasure μ ν x → IsFlat m ν) :
    ∀ᵐ x ∂(((Measure.hausdorffMeasure (m : ℝ))).restrict S), HasPositiveFiniteDensitiesAt m (((Measure.hausdorffMeasure (m : ℝ))).restrict S) x ∧
      ∀ ν, IsTangentMeasure (((Measure.hausdorffMeasure (m : ℝ))).restrict S) ν x → IsFlat m ν := by
  let H : Measure (Euclidean n) := (Measure.hausdorffMeasure (m : ℝ)).restrict S
  haveI : IsFiniteMeasure H := isFiniteMeasure_restrict.mpr hfin.ne
  have hHμ : H ≪ μ :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr ha).ne').trans
      (Measure.absolutelyContinuous_of_le (hlo.trans Measure.restrict_le_self))
  filter_upwards [ae_hasPositiveFiniteDensitiesAt_of_absolutelyContinuous μ H hHμ hd,
    ae_isTangentMeasure_iff_of_absolutelyContinuous μ H hHμ, hHμ.ae_le ht] with x hx hmatch hflat
  exact ⟨hx, fun ν hν ↦ hflat ν ((hmatch ν).mpr hν)⟩
theorem isRectifiableMeasure_of_ae_density_bounds_and_flat_tangents
    (hm : 0 < m) (hmn : m ≤ n) (μ : Measure (Euclidean n)) [IsLocallyFiniteMeasure μ]
    (hd : ∀ᵐ x ∂μ, HasPositiveFiniteDensitiesAt m μ x)
    (ht : ∀ᵐ x ∂μ, ∀ ν, IsTangentMeasure μ ν x → IsFlat m ν) :
    IsRectifiableMeasure m μ := by
  obtain ⟨S, hS, _, hfin, hcover, hcompare⟩ := exists_finite_hausdorff_pieces_of_density_bounds μ hd
  apply isRectifiableMeasure_of_countable_restrict μ S hS hcover
  intro j
  obtain ⟨a, b, ha, hb, hlo, hhi⟩ := hcompare j
  let H := (Measure.hausdorffMeasure (m : ℝ) : Measure (Euclidean n)).restrict (S j)
  haveI : IsFiniteMeasure H := isFiniteMeasure_restrict.mpr (hfin j).ne
  have htransfer := ae_density_bounds_and_flat_tangents_restrict_hausdorff μ (S j) (hS j)
    (hfin j) ha hb hlo hhi hd ht
  have hw : ∀ᵐ x ∂H, WeaklyLinearlyApproximableAt m (S j) x := by
    filter_upwards [htransfer] with x hx
    exact weaklyLinearlyApproximableAt_of_all_tangents_flat H x hx.1 hx.2
  have hrect := countablyRectifiable_of_ae_weaklyLinearlyApproximableAt hm hmn (S j)
    (hS j) (hfin j) hw
  refine ⟨(Measure.absolutelyContinuous_of_le_smul hhi).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self), S j, hrect, ?_⟩
  rw [Measure.restrict_apply (hS j).compl, compl_inter_self, measure_empty]
end Preiss
end
end

end

section
/-
基于 human-ai-mathematics/kls-lean 的 Analysis.Lipschitz 与 Analysis.Whitney，
Apache 2.0。调整了模块组织及局部证明以匹配本项目。
-/

-- FunctionalInequalities.Analysis.Lipschitz.Componentwise
section
noncomputable section
open Module
open scoped NNReal
namespace FunctionalInequalities.Analysis
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem lipschitzWith_coord (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W))) {u : V → W}
    {K : ℝ≥0} (hu : LipschitzWith K u) (i : Fin (finrank ℝ W)) :
    LipschitzWith K (fun y => e (u y) i) := by
  intro a b
  calc edist (e (u a) i) (e (u b) i) ≤ edist (e (u a)) (e (u b)) := PiLp.edist_apply_le _ _ i
    _ = edist (u a) (u b) := e.edist_map _ _
    _ ≤ K * edist a b := hu a b
section CoordinateDerivatives
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
theorem differentiableAt_of_coord (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)))
    {u : V → W} {x : V} (h : ∀ i, DifferentiableAt ℝ (fun y => e (u y) i) x) :
    DifferentiableAt ℝ u x := by
  have h1 : DifferentiableAt ℝ (fun y => (fun i => e (u y) i : Fin (finrank ℝ W) → ℝ)) x :=
    differentiableAt_pi.2 h
  have h2 : DifferentiableAt ℝ (fun y => e (u y)) x :=
    (((EuclideanSpace.equiv (Fin (finrank ℝ W)) ℝ).symm :
      (Fin (finrank ℝ W) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W))).differentiableAt).comp
      x h1
  have h3 : DifferentiableAt ℝ (fun y => e.symm (e (u y))) x :=
    (e.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt (x := e (u x))).comp x h2
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h3
theorem fderiv_coord_apply (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)))
    {u : V → W} {x : V} (hu : DifferentiableAt ℝ u x) (i : Fin (finrank ℝ W)) (w : V) :
    fderiv ℝ (fun y => e (u y) i) x w = e (fderiv ℝ u x w) i := by
  have hd : HasFDerivAt (fun y => e (u y) i)
      ((EuclideanSpace.proj i).comp
        ((e.toLinearIsometry.toContinuousLinearMap).comp (fderiv ℝ u x))) x := by
    exact (EuclideanSpace.proj i).hasFDerivAt.comp x
      ((e.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).comp x hu.hasFDerivAt)
  rw [hd.fderiv]
  rfl
theorem eq_and_fderiv_eq_of_coord (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)))
    {u v : V → W} {x : V} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hval : ∀ i, e (v x) i = e (u x) i)
    (hder : ∀ i, fderiv ℝ (fun y => e (v y) i) x = fderiv ℝ (fun y => e (u y) i) x) :
    v x = u x ∧ fderiv ℝ v x = fderiv ℝ u x := by
  refine ⟨e.injective (PiLp.ext hval),
    ContinuousLinearMap.ext fun w => e.injective (PiLp.ext fun i => ?_)⟩
  rw [← fderiv_coord_apply e hv i w, ← fderiv_coord_apply e hu i w, hder i]
end CoordinateDerivatives
end FunctionalInequalities.Analysis
end
end

-- FunctionalInequalities.Analysis.Lipschitz.Refinement
section
noncomputable section
open MeasureTheory Set
namespace FunctionalInequalities.Analysis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem exists_common_refinement (m : ℕ) (S : Fin m → ℕ → Set V)
    (hSm : ∀ i j, MeasurableSet (S i j))
    (hSd : ∀ i, Pairwise (fun a b => Disjoint (S i a) (S i b)))
    (hSnull : ∀ i, (volume : Measure V) (⋃ j, S i j)ᶜ = 0) :
    ∃ T : ℕ → Set V, (∀ n, MeasurableSet (T n)) ∧
      Pairwise (fun a b => Disjoint (T a) (T b)) ∧
      (volume : Measure V) (⋃ n, T n)ᶜ = 0 ∧
      ∀ n, ∃ f : Fin m → ℕ, T n ⊆ ⋂ i, S i (f i) := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat (Fin m → ℕ)
  refine ⟨fun n => ⋃ f ∈ {f : Fin m → ℕ | c f = n}, ⋂ i, S i (f i), fun n => ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.biUnion (Set.to_countable _) fun f _ =>
      MeasurableSet.iInter fun i => hSm i (f i)
  · intro a b hab
    rw [Set.disjoint_left]
    rintro x hxa hxb
    obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 hxa
    obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hxb
    have hfg : f ≠ g := by
      rintro rfl
      exact hab (hf.symm.trans hg)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hfg
    exact Set.disjoint_left.1 (hSd i hi) (Set.mem_iInter.1 hxf i) (Set.mem_iInter.1 hxg i)
  · refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null (fun i => hSnull i))
    by_contra hxn
    simp only [Set.mem_iUnion, not_exists] at hxn
    have hall : ∀ i, ∃ j, x ∈ S i j := by
      intro i
      have h := hxn i
      rw [Set.mem_compl_iff, not_not] at h
      exact Set.mem_iUnion.1 h
    choose f hf using hall
    exact hx (Set.mem_iUnion.2 ⟨c f, Set.mem_iUnion₂.2 ⟨f, rfl, Set.mem_iInter.2 hf⟩⟩)
  · intro n
    by_cases h : ∃ f : Fin m → ℕ, c f = n
    · obtain ⟨f, hf⟩ := h
      refine ⟨f, fun x hx => ?_⟩
      obtain ⟨g, hg, hxg⟩ := Set.mem_iUnion₂.1 hx
      exact hc (hg.trans hf.symm) ▸ hxg
    · refine ⟨fun _ => 0, fun x hx => ?_⟩
      obtain ⟨g, hg, -⟩ := Set.mem_iUnion₂.1 hx
      exact absurd ⟨g, hg⟩ h
end FunctionalInequalities.Analysis
end
end

-- FunctionalInequalities.Analysis.Lipschitz.Jet
section
noncomputable section
open Set Metric MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace FunctionalInequalities.Analysis.LipschitzJet
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def goodSet (u : V → ℝ) (ε δ : ℝ) : Set V :=
  {x | ∀ i : ℕ, ‖denseSeq V i‖ < δ →
    ‖u (x + denseSeq V i) - u x - fderiv ℝ u x (denseSeq V i)‖ ≤ ε * ‖denseSeq V i‖}
theorem measurableSet_goodSet {u : V → ℝ} (hu : Continuous u) (ε δ : ℝ) :
    MeasurableSet (goodSet u ε δ) := by
  simp only [goodSet, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _hi
  exact measurableSet_le
    (((hu.measurable.comp (measurable_id.add_const (denseSeq V i))).sub hu.measurable).sub
      (measurable_fderiv_apply_const ℝ u (denseSeq V i))).norm measurable_const
section GoodSets
omit [MeasurableSpace V] [BorelSpace V]
theorem goodSet_iff {u : V → ℝ} (hu : Continuous u) {ε δ : ℝ} {x : V} :
    x ∈ goodSet u ε δ ↔ ∀ h : V, ‖h‖ < δ →
      ‖u (x + h) - u x - fderiv ℝ u x h‖ ≤ ε * ‖h‖ := by
  refine ⟨fun hx => ?_, fun hx i => hx _⟩
  have hc : IsClosed {h : V | ‖h‖ < δ →
      ‖u (x + h) - u x - fderiv ℝ u x h‖ ≤ ε * ‖h‖} := by
    simp only [imp_iff_not_or, not_lt]
    exact (isClosed_le continuous_const continuous_norm).union
      (isClosed_le (((hu.comp (continuous_const.add continuous_id)).sub continuous_const).sub
        (fderiv ℝ u x).continuous).norm (continuous_const.mul continuous_norm))
  intro h
  exact (denseRange_denseSeq V).induction_on h hc hx
theorem exists_goodSet {u : V → ℝ} {x : V} (hx : DifferentiableAt ℝ u x)
    {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, x ∈ goodSet u ε ((m : ℝ) + 1)⁻¹ := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 (hx.hasFDerivAt.isLittleO.def hε)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun i hi => ?_⟩
  have hq : x + denseSeq V i ∈ ball x δ := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using hi.trans (by simpa using hm)
  simpa only [mem_ofPred_eq, add_sub_cancel_left] using hd hq
theorem goodSet_mono {u : V → ℝ} {ε δ δ' : ℝ} (h : δ' ≤ δ) :
    goodSet u ε δ ⊆ goodSet u ε δ' :=
  fun _ hx i hi => hx i (hi.trans_le h)
end GoodSets
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuousOn_fderiv {u : V → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) {S : Set V}
    (hR : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S, ∀ h : V, ‖h‖ < δ →
        ‖u (x + h) - u x - fderiv ℝ u x h‖ ≤ ε * ‖h‖) :
    ContinuousOn (fderiv ℝ u) S := by
  apply (Metric.uniformContinuousOn_iff.2 ?_).continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hRδ⟩ := hR (ε / 8) (by positivity)
  refine ⟨ε * δ / (16 * (K + 1)), by positivity, ?_⟩
  intro x hx y hy hxy
  have hbound : ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_shell (c := (2 : ℝ)) hδ (by positivity) (by norm_num)
    intro h hlo hhi
    norm_num at hlo
    have h1 := hRδ x hx h hhi
    have h2 := hRδ y hy h hhi
    have h3 := hu.norm_sub_le (x + h) (y + h)
    have h4 := hu.norm_sub_le x y
    simp only [add_sub_add_right_eq_sub] at h3
    have heq : (fderiv ℝ u x - fderiv ℝ u y) h =
        -(u (x + h) - u x - fderiv ℝ u x h) +
        (u (y + h) - u y - fderiv ℝ u y h) +
        (u (x + h) - u (y + h)) - (u x - u y) := by
      simp only [sub_apply]; ring
    have hnorm : ‖(fderiv ℝ u x - fderiv ℝ u y) h‖ ≤
        ε / 8 * ‖h‖ + ε / 8 * ‖h‖ + K * ‖x - y‖ + K * ‖x - y‖ := by
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (by simpa only [norm_neg] using h1) h2)) h3)) h4)
    have hsmall : 16 * (K + 1) * ‖x - y‖ < ε * δ := by
      rw [dist_eq_norm] at hxy
      have := (lt_div_iff₀ (by positivity : 0 < 16 * ((K : ℝ) + 1))).1 hxy
      nlinarith
    have hK : (0 : ℝ) ≤ K := K.coe_nonneg
    have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  rw [dist_eq_norm]
  exact hbound.trans_lt (by linarith)
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem exists_compact_uniform_cover (μ : Measure V) [Measure.InnerRegularCompactLTTop μ]
    {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ∞) (B : ℕ → ℕ → Set V)
    (hB : ∀ n m, MeasurableSet (B n m)) (hmono : ∀ n, Monotone (B n))
    (hcover : ∀ n, A ⊆ ⋃ m, B n m) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C, C ⊆ A ∧ IsCompact C ∧ μ (A \ C) < ε ∧ ∀ n, ∃ m, C ⊆ B n m := by
  classical
  obtain ⟨d, hd, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε).ne' ℕ
  have hchoice : ∀ n, ∃ m, μ (A \ B n m) < d n := by
    intro n
    obtain ⟨m, hm⟩ :=
      exists_measure_iInter_lt (fun m => (hA.diff (hB n m)).nullMeasurableSet) (hd n)
        ⟨0, ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)⟩
        (by
          ext x
          simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
          intro hx
          obtain ⟨m, hxm⟩ := mem_iUnion.1 (hcover n (hx 0).1)
          exact (hx m).2 hxm)
    refine ⟨m, (measure_mono ?_).trans_lt hm⟩
    intro x hx
    simp only [mem_iInter]
    exact fun j hj => ⟨hx.1, fun h => hx.2 (hmono n hj h)⟩
  choose m hm using hchoice
  let T := A ∩ ⋂ n, B n (m n)
  have hT : MeasurableSet T := hA.inter (MeasurableSet.iInter fun n => hB n (m n))
  have hTA : T ⊆ A := inter_subset_left
  have hloss : μ (A \ T) < ε / 2 := by
    calc
      _ ≤ μ (⋃ n, A \ B n (m n)) :=
        measure_mono
          (by
            intro x hx
            have : ¬∀ n, x ∈ B n (m n) := by intro hall; exact hx.2 ⟨hx.1, mem_iInter.2 hall⟩
            obtain ⟨n, hn⟩ := not_forall.1 this
            exact mem_iUnion.2 ⟨n, hx.1, hn⟩)
      _ ≤ ∑' n, μ (A \ B n (m n)) := measure_iUnion_le _
      _ ≤ ∑' n, d n := ENNReal.tsum_le_tsum (fun n => (hm n).le)
      _ < ε / 2 := hsum
  obtain ⟨C, hCT, hC, hCloss⟩ :=
    hT.exists_isCompact_sdiff_lt (ne_top_of_le_ne_top hfin (measure_mono hTA))
      (ENNReal.half_pos hε).ne'
  refine ⟨C, hCT.trans hTA, hC, ?_, fun n => ⟨m n, fun x hx => mem_iInter.1 (hCT hx).2 n⟩⟩
  calc
    _ ≤ μ ((A \ T) ∪ (T \ C)) := measure_mono (by intro x hx; by_cases h : x ∈ T <;> simp_all)
    _ ≤ μ (A \ T) + μ (T \ C) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hloss hCloss
    _ = ε := ENNReal.add_halves ε
theorem exists_compact_jets (μ : Measure V) [Measure.IsAddHaarMeasure μ]
    {u : V → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∃ S : ℕ → Set V, μ (⋃ j, S j)ᶜ = 0 ∧
      ∀ j, IsCompact (S j) ∧ (∀ x ∈ S j, DifferentiableAt ℝ u x) ∧
        ContinuousOn (fderiv ℝ u) (S j) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ S j, ∀ y ∈ S j, ‖y - x‖ < δ →
            ‖u y - u x - fderiv ℝ u x (y - x)‖ ≤ ε * ‖y - x‖ := by
  classical
  let D := {x | DifferentiableAt ℝ u x}
  let A : ℕ → Set V := fun m => D ∩ compactCovering V m
  let B : ℕ → ℕ → Set V := fun n m => goodSet u ((n : ℝ) + 1)⁻¹ ((m : ℝ) + 1)⁻¹
  have hA : ∀ m, MeasurableSet (A m) := fun m =>
    (measurableSet_of_differentiableAt ℝ u).inter (isCompact_compactCovering V m).measurableSet
  have hfin : ∀ m, μ (A m) ≠ ∞ := fun m =>
    ne_top_of_le_ne_top (isCompact_compactCovering V m).measure_lt_top.ne
      (measure_mono inter_subset_right)
  have hB : ∀ n m, MeasurableSet (B n m) := fun n m => measurableSet_goodSet hu.continuous _ _
  have hmono : ∀ n, Monotone (B n) := by
    intro n i j hij
    apply goodSet_mono
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hcover : ∀ m n, A m ⊆ ⋃ k, B n k := by
    intro m n x hx
    exact mem_iUnion.2 (exists_goodSet hx.1 (by positivity))
  choose C hCA hC hCloss hCB using fun m k : ℕ =>
    exists_compact_uniform_cover μ (hA m) (hfin m) B hB hmono (hcover m)
      (ε := ((k : ℝ≥0∞) + 1)⁻¹) (by simp)
  have hR : ∀ m k, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ C m k, ∀ h : V, ‖h‖ < δ →
        ‖u (x + h) - u x - fderiv ℝ u x h‖ ≤ ε * ‖h‖ := by
    intro m k ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, hq⟩ := hCB m k n
    refine ⟨((q : ℝ) + 1)⁻¹, by positivity, ?_⟩
    intro x hx h hh
    have hle := (goodSet_iff hu.continuous).1 (hq hx) h hh
    exact hle.trans (mul_le_mul_of_nonneg_right (by simpa using hn.le) (norm_nonneg h))
  let S : ℕ → Set V := fun j => C j.unpair.1 j.unpair.2
  have hnull : ∀ m, μ (A m \ ⋃ j, S j) = 0 := by
    intro m
    have hle : ∀ k : ℕ, μ (A m \ ⋃ j, S j) ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
      intro k
      refine (measure_mono (sdiff_subset_sdiff_right ?_)).trans (hCloss m k).le
      exact subset_iUnion_of_subset (Nat.pair m k) (by simp [S])
    by_contra hne
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hne
    exact (not_le.2 hk) ((hle k).trans (ENNReal.inv_le_inv.2 (by simp)))
  refine ⟨S, ?_, fun j => ⟨hC _ _, fun x hx => (hCA _ _ hx).1,
    continuousOn_fderiv hu (hR _ _), ?_⟩⟩
  · have hD : μ Dᶜ = 0 := ae_iff.1 (hu.ae_differentiableAt (μ := μ))
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hD (measure_iUnion_null hnull))
    by_cases hd : x ∈ D
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (iUnion_compactCovering V ▸ mem_univ x)
      exact Or.inr (mem_iUnion.2 ⟨m, ⟨hd, hm⟩, hx⟩)
    · exact Or.inl hd
  · intro ε hε
    obtain ⟨δ, hδ, hr⟩ := hR j.unpair.1 j.unpair.2 ε hε
    refine ⟨δ, hδ, fun x hx y _hy hxy => ?_⟩
    simpa only [add_sub_cancel] using hr x hx (y - x) hxy
end FunctionalInequalities.Analysis.LipschitzJet
end
end

-- FunctionalInequalities.Analysis.Whitney.FirstOrderJet
section
noncomputable section
open Metric Set
open scoped ContDiff
namespace FunctionalInequalities.Analysis
section Jet
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem uniform_jet_remainder_of_contDiff {S : Set V} {f : V → ℝ} {F : V → V →L[ℝ] ℝ}
    (hS : IsCompact S) {v : V → ℝ} (hv : ContDiff ℝ 1 v) (hvf : Set.EqOn v f S)
    (hvF : ∀ x ∈ S, fderiv ℝ v x = F x) :
    ∀ ε : ℝ,
      0 < ε →
        ∃ δ : ℝ,
          0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ → ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖ := by
  intro ε hε
  have hcont : Continuous (fderiv ℝ v) :=
    hv.continuous_fderiv
      one_ne_zero
  have hKcompact : IsCompact (Metric.cthickening 1 S) :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening
      (hS.isBounded.cthickening)
  obtain ⟨δ₀, hδ₀, hunif⟩ :=
    Metric.uniformContinuousOn_iff.1
      (hKcompact.uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  refine
    ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun x hx y hy hxy => ?_⟩
  have hseg : ∀ z ∈ segment ℝ x y, z ∈ Metric.cthickening 1 S ∧ dist z x < δ₀ := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hzx : a • x + b • y - x = b • (y - x) := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      module
    have hdist : dist (a • x + b • y) x = b * ‖y - x‖ := by
      rw [dist_eq_norm, hzx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    have hble : b * ‖y - x‖ ≤ ‖y - x‖ := by nlinarith [norm_nonneg (y - x), hb, hab, ha]
    refine ⟨?_, ?_⟩
    · refine Metric.mem_cthickening_of_dist_le _ x 1 S hx ?_
      exact le_trans (hdist ▸ hble) (le_of_lt (lt_of_lt_of_le hxy (min_le_right _ _)))
    · exact
        hdist ▸
          lt_of_le_of_lt hble
            (lt_of_lt_of_le hxy (min_le_left _ _))
  have hxK : x ∈ Metric.cthickening 1 S := Metric.self_subset_cthickening _ hx
  have hbound :
    ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt (fun w => v w - fderiv ℝ v x w) (fderiv ℝ v z - fderiv ℝ v x)
        (segment ℝ x y) z := by
    intro z _
    exact
      ((hv.differentiable one_ne_zero z).hasFDerivAt.sub
          (fderiv ℝ v x).hasFDerivAt).hasFDerivWithinAt
  have hnorm : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ v z - fderiv ℝ v x‖ ≤ ε := by
    intro z hz
    have := hunif z (hseg z hz).1 x hxK (hseg z hz).2
    rw [dist_eq_norm] at this
    exact this.le
  have hmv :=
    (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hbound hnorm
      (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y)
  have hgoal : ‖v y - fderiv ℝ v x y - (v x - fderiv ℝ v x x)‖ ≤ ε * ‖y - x‖ := hmv
  have hrw : v y - fderiv ℝ v x y - (v x - fderiv ℝ v x x) = f y - f x - F x (y - x) := by
    rw [hvf hx, hvf hy, hvF x hx, map_sub]
    ring
  rw [hrw] at hgoal
  exact hgoal
end Jet
end FunctionalInequalities.Analysis
end
end

-- FunctionalInequalities.Analysis.Whitney.Extension
section
noncomputable section
open Set Metric Filter Asymptotics
open scoped Topology ContDiff
namespace FunctionalInequalities.Analysis.WhitneyJet
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def affine (f : V → ℝ) (F : V → V →L[ℝ] ℝ) (a y : V) : ℝ :=
  f a + F a (y - a)
theorem norm_affine_sub_le (f : V → ℝ) (F : V → V →L[ℝ] ℝ) (a x y : V) :
    ‖affine f F a y - affine f F x y‖ ≤
      ‖f a - f x - F x (a - x)‖ + ‖F a - F x‖ * ‖y - a‖ := by
  have heq : affine f F a y - affine f F x y =
      (f a - f x - F x (a - x)) + (F a - F x) (y - a) := by
    simp only [affine, sub_apply, map_sub]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add_right ((F a - F x).le_opNorm _) _)
omit [NormedSpace ℝ V] in
theorem dist_nearest_le {S : Set V} {x y a : V} (hx : x ∈ S)
    (ha : infDist y S = dist y a) : dist a x ≤ 2 * dist y x := by
  have hnear : dist y a ≤ dist y x := ha ▸ infDist_le_dist_of_mem hx
  calc
    dist a x ≤ dist a y + dist y x := dist_triangle _ _ _
    _ ≤ 2 * dist y x := by rw [dist_comm a y]; linarith
theorem hasFDerivWithinAt {S : Set V} {f : V → ℝ} {F : V → V →L[ℝ] ℝ}
    (hR : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ →
        ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖)
    {x : V} (hx : x ∈ S) : HasFDerivWithinAt f (F x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := hR ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hyd
  exact hb x hx y hy (by simpa [mem_ball, dist_eq_norm] using hyd)
theorem hasFDerivAt_of_nearby_affine {S : Set V} (hS : IsCompact S)
    {f v : V → ℝ} {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ →
        ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖)
    (hv : EqOn v f S)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∉ S, ∀ a ∈ S, infDist y S = dist y a → infDist y S < δ →
        ‖v y - affine f F a y‖ ≤ ε * infDist y S)
    {x : V} (hx : x ∈ S) : HasFDerivAt v (F x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε => ?_
  have he : 0 < ε / 4 := by positivity
  obtain ⟨δR, hδR, hrem⟩ := hR (ε / 4) he
  obtain ⟨δF, hδF, hder⟩ := Metric.continuousWithinAt_iff.1 (hF x hx) (ε / 4) he
  obtain ⟨δA, hδA, happ⟩ := happrox (ε / 4) he
  let δ := min (δR / 2) (min (δF / 2) δA)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hδA)
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hyδ : dist y x < δ := hy
  have hyR : dist y x < δR / 2 := hyδ.trans_le (min_le_left _ _)
  have hyF : dist y x < δF / 2 :=
    hyδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyA : dist y x < δA :=
    hyδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [hv hx]
  by_cases hys : y ∈ S
  · rw [hv hys]
    exact (hrem x hx y hys (by rw [← dist_eq_norm]; linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · obtain ⟨a, haS, ha⟩ := hS.exists_infDist_eq_dist ⟨x, hx⟩ y
    have hnear : infDist y S ≤ dist y x := infDist_le_dist_of_mem hx
    have hax := dist_nearest_le hx ha
    have haR : ‖a - x‖ < δR := by rw [← dist_eq_norm]; linarith
    have haF : ‖F a - F x‖ ≤ ε / 4 := by
      have := hder haS (show dist a x < δF by linarith)
      exact (by simpa only [dist_eq_norm] using this.le)
    have hrem' := hrem x hx a haS haR
    have happ' := happ y hys a haS ha (hnear.trans_lt hyA)
    have hcomp := norm_affine_sub_le f F a x y
    have hsum := norm_sub_le_norm_sub_add_norm_sub (v y) (affine f F a y) (affine f F x y)
    have heq : v y - f x - F x (y - x) = v y - affine f F x y := by
      simp only [affine]; ring
    rw [heq]
    have hcomp' : ‖affine f F a y - affine f F x y‖ ≤
        ε / 4 * ‖a - x‖ + ε / 4 * ‖y - a‖ :=
      hcomp.trans (add_le_add hrem' (mul_le_mul_of_nonneg_right haF (norm_nonneg _)))
    simp only [← dist_eq_norm] at hcomp' hsum happ' ⊢
    have h1 : ε / 4 * infDist y S ≤ ε / 4 * dist y x :=
      mul_le_mul_of_nonneg_left hnear he.le
    have h2 : ε / 4 * dist a x ≤ ε / 4 * (2 * dist y x) :=
      mul_le_mul_of_nonneg_left hax he.le
    have h3 : ε / 4 * dist y a ≤ ε / 4 * dist y x := by
      rw [← ha]; exact h1
    linarith
theorem continuousAt_of_nearby_field {S : Set V} (hS : IsCompact S)
    {F D : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S) (hD : EqOn D F S)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∉ S, ∀ a ∈ S, infDist y S = dist y a → infDist y S < δ →
        ‖D y - F a‖ ≤ ε)
    {x : V} (hx : x ∈ S) : ContinuousAt D x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δF, hδF, hder⟩ := Metric.continuousWithinAt_iff.1 (hF x hx) (ε / 3) he
  obtain ⟨δA, hδA, happ⟩ := happrox (ε / 3) he
  refine ⟨min (δF / 2) δA, lt_min (by positivity) hδA, fun y hy => ?_⟩
  have hyF : dist y x < δF / 2 := hy.trans_le (min_le_left _ _)
  have hyA : dist y x < δA := hy.trans_le (min_le_right _ _)
  rw [hD hx]
  by_cases hys : y ∈ S
  · rw [hD hys]
    exact (hder hys (by linarith)).trans (by linarith)
  · obtain ⟨a, haS, ha⟩ := hS.exists_infDist_eq_dist ⟨x, hx⟩ y
    have hax := dist_nearest_le hx ha
    have hnear : infDist y S ≤ dist y x := infDist_le_dist_of_mem hx
    have h1 := happ y hys a haS ha (hnear.trans_lt hyA)
    have h2 := hder haS (show dist a x < δF by linarith)
    rw [← dist_eq_norm] at h1
    have := dist_triangle (D y) (F a) (F x)
    linarith
theorem contDiff_of_nearby_jet {S : Set V} (hS : IsCompact S) {f v : V → ℝ}
    {F D : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (hR :
      ∀ ε : ℝ,
        0 < ε →
          ∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ → ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖)
    (hv : EqOn v f S) (hD : EqOn D F S) (hdiff : ∀ x ∉ S, HasFDerivAt v (D x) x)
    (hDc : ContinuousOn D Sᶜ)
    (happrox :
      ∀ ε : ℝ,
        0 < ε →
          ∃ δ : ℝ,
            0 < δ ∧
              ∀ y ∉ S,
                ∀ a ∈ S,
                  infDist y S = dist y a →
                    infDist y S < δ →
                      ‖v y - affine f F a y‖ ≤ ε * infDist y S ∧ ‖D y - F a‖ ≤ ε) :
    ContDiff ℝ 1 v ∧ ∀ x ∈ S, fderiv ℝ v x = F x := by
  have hvalue :
    ∀ ε : ℝ,
      0 < ε →
        ∃ δ : ℝ,
          0 < δ ∧
            ∀ y ∉ S,
              ∀ a ∈ S,
                infDist y S = dist y a →
                  infDist y S < δ → ‖v y - affine f F a y‖ ≤ ε * infDist y S := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := happrox ε hε
    exact ⟨δ, hδ, fun y hy a ha hn hd => (h y hy a ha hn hd).1⟩
  have hfield :
    ∀ ε : ℝ,
      0 < ε →
        ∃ δ : ℝ,
          0 < δ ∧
            ∀ y ∉ S, ∀ a ∈ S, infDist y S = dist y a → infDist y S < δ → ‖D y - F a‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := happrox ε hε
    exact ⟨δ, hδ, fun y hy a ha hn hd => (h y hy a ha hn hd).2⟩
  have hboundary : ∀ x ∈ S, HasFDerivAt v (F x) x := fun _ hx =>
    hasFDerivAt_of_nearby_affine hS hF hR hv hvalue hx
  refine ⟨contDiff_one_iff_hasFDerivAt.2 ⟨D, ?_, ?_⟩, fun x hx => (hboundary x hx).fderiv⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ S
    · exact continuousAt_of_nearby_field hS hF hD hfield hx
    · exact (hDc x hx).continuousAt (hS.isClosed.isOpen_compl.mem_nhds hx)
  · intro x
    by_cases hx : x ∈ S
    · rw [hD hx]; exact hboundary x hx
    · exact hdiff x hx
theorem exists_contDiff_of_compl_approx {S : Set V} (hS : IsCompact S) {f w : V → ℝ}
    {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (hR :
      ∀ ε : ℝ,
        0 < ε →
          ∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ → ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖)
    (hw : ContDiffOn ℝ 1 w Sᶜ)
    (happrox :
      ∀ ε : ℝ,
        0 < ε →
          ∃ δ : ℝ,
            0 < δ ∧
              ∀ y ∉ S,
                ∀ a ∈ S,
                  infDist y S = dist y a →
                    infDist y S < δ →
                      ‖w y - affine f F a y‖ ≤ ε * infDist y S ∧ ‖fderiv ℝ w y - F a‖ ≤ ε) :
    ∃ v : V → ℝ, ContDiff ℝ 1 v ∧ EqOn v f S ∧ ∀ x ∈ S, fderiv ℝ v x = F x := by
  classical
  let v := S.piecewise f w
  let D := S.piecewise F (fderiv ℝ w)
  have hv : EqOn v f S := fun x hx => piecewise_eq_of_mem S f w hx
  have hD : EqOn D F S := fun x hx => piecewise_eq_of_mem S F (fderiv ℝ w) hx
  have hvout : ∀ x ∉ S, v =ᶠ[𝓝 x] w := by
    intro x hx
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact piecewise_eq_of_notMem S f w hy
  have hdiff : ∀ x ∉ S, HasFDerivAt v (D x) x := by
    intro x hx
    dsimp [D]
    rw [piecewise_eq_of_notMem S F (fderiv ℝ w) hx]
    exact
      ((hw.differentiableOn one_ne_zero x hx).differentiableAt
            (hS.isClosed.isOpen_compl.mem_nhds hx)).hasFDerivAt.congr_of_eventuallyEq
        (hvout x hx)
  have hDc : ContinuousOn D Sᶜ :=
    (hw.continuousOn_fderiv_of_isOpen hS.isClosed.isOpen_compl le_rfl).congr
      (fun x hx => piecewise_eq_of_notMem S F (fderiv ℝ w) hx)
  have happ :
    ∀ ε : ℝ,
      0 < ε →
        ∃ δ : ℝ,
          0 < δ ∧
            ∀ y ∉ S,
              ∀ a ∈ S,
                infDist y S = dist y a →
                  infDist y S < δ →
                    ‖v y - affine f F a y‖ ≤ ε * infDist y S ∧ ‖D y - F a‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := happrox ε hε
    refine ⟨δ, hδ, fun y hy a ha hn hd => ?_⟩
    simpa only [v, D, piecewise_eq_of_notMem S f w hy,
      piecewise_eq_of_notMem S F (fderiv ℝ w) hy] using h y hy a ha hn hd
  have h := contDiff_of_nearby_jet hS hF hR hv hD hdiff hDc happ
  exact ⟨v, h.1, hv, h.2⟩
end FunctionalInequalities.Analysis.WhitneyJet
end
end

-- FunctionalInequalities.Analysis.Whitney.Cover
section
noncomputable section
open Set Metric MeasureTheory Module Measure
open scoped Topology ENNReal
namespace FunctionalInequalities.Analysis.WhitneyCover
section Metric
variable {V : Type*} [MetricSpace V] (S : Set V)
def radius (x : V) : ℝ := min 1 (infDist x S) / 20
theorem radius_nonneg (x : V) : 0 ≤ radius S x := by
  exact div_nonneg (le_min zero_le_one infDist_nonneg) (by norm_num)
theorem radius_le (x : V) : radius S x ≤ 1 / 20 := by
  exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
theorem twenty_mul_radius_le (x : V) : 20 * radius S x ≤ infDist x S := by
  dsimp [radius]
  linarith [min_le_right (1 : ℝ) (infDist x S)]
theorem radius_pos (hS : IsClosed S) (hne : S.Nonempty) {x : V} (hx : x ∉ S) :
    0 < radius S x := by
  exact div_pos (lt_min zero_lt_one ((hS.notMem_iff_infDist_pos hne).1 hx)) (by norm_num)
theorem twenty_mul_radius_le_add (x y : V) : 20 * radius S x ≤ 20 * radius S y + dist x y := by
  have h := abs_min_sub_min_le_max (1 : ℝ) (infDist x S) 1 (infDist y S)
  simp only [sub_self, abs_zero] at h
  rw [max_eq_right (abs_nonneg (infDist x S - infDist y S))] at h
  have hdist : |infDist x S - infDist y S| ≤ dist x y := by
    simpa only [Real.dist_eq, one_mul, NNReal.coe_one] using
      (lipschitz_infDist_pt S).dist_le_mul x y
  have hsub := (le_abs_self (min 1 (infDist x S) - min 1 (infDist y S))).trans (h.trans hdist)
  dsimp [radius]
  linarith
theorem closedBall_subset_compl {x : V} (hx : 0 < radius S x) :
    closedBall x (8 * radius S x) ⊆ Sᶜ := by
  intro y hy hys
  have h1 := infDist_le_dist_of_mem (x := x) hys
  have h2 := twenty_mul_radius_le S x
  have h3 : dist x y ≤ 8 * radius S x := by simpa only [mem_closedBall, dist_comm] using hy
  linarith
theorem radius_comparable_of_inter {y z : V}
    (h : (closedBall z (8 * radius S z) ∩ ball y (radius S y)).Nonempty) :
    radius S y / 2 ≤ radius S z ∧ radius S z ≤ 2 * radius S y ∧ dist z y ≤ 20 * radius S y := by
  obtain ⟨w, hwz, hwy⟩ := h
  have hzy : dist z y ≤ 8 * radius S z + radius S y := by
    have hz : dist z w ≤ 8 * radius S z := by simpa only [mem_closedBall, dist_comm] using hwz
    have hy : dist w y < radius S y := hwy
    linarith [dist_triangle z w y]
  have h1 := twenty_mul_radius_le_add S z y
  have h2 := twenty_mul_radius_le_add S y z
  rw [dist_comm y z] at h2
  have h0 := radius_nonneg S y
  constructor
  · linarith
  constructor <;> linarith
end Metric
section FiniteDimension
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem card_le_of_separated (s : Finset V) {y : V} {r : ℝ} (hr : 0 < r)
    (hs : ∀ z ∈ s, dist z y ≤ 20 * r)
    (hsep : ∀ z ∈ s, ∀ w ∈ s, z ≠ w → r / 2 ≤ dist z w) :
    s.card ≤ 81 ^ finrank ℝ V := by
  classical
  borelize V
  let μ : Measure V := Measure.addHaar
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let ρ : ℝ := 81 * δ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let A := ⋃ z ∈ s, ball z δ
  have hdisj : (s : Set V).PairwiseDisjoint (fun z => ball z δ) := by
    intro z hz w hw hzw
    apply ball_disjoint_ball
    have := hsep z hz w hw hzw
    dsimp [δ]
    linarith
  have hsub : A ⊆ ball y ρ := by
    apply iUnion₂_subset
    intro z hz
    apply ball_subset_ball'
    have := hs z hz
    dsimp [δ, ρ]
    linarith
  have hvol : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) * μ (ball 0 1) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ V) * μ (ball 0 1) := by
    calc
      _ = μ A := by
        rw [show A = ⋃ z ∈ s, ball z δ from rfl, measure_biUnion_finset hdisj
          (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball y ρ) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos y hρ
  have hvol' : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ V) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ V) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hvol'
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hreal
  have hpow : 0 < δ ^ finrank ℝ V := pow_pos hδ _
  dsimp [ρ] at hreal
  rw [mul_pow] at hreal
  have hcard : (s.card : ℝ) ≤ (81 : ℝ) ^ finrank ℝ V := by nlinarith
  exact_mod_cast hcard
theorem card_inter_le {S C : Set V}
    (hpos : ∀ z ∈ C, 0 < radius S z)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    {y : V} (hy : 0 < radius S y) (s : Finset V)
    (hs : ∀ z ∈ s, z ∈ C ∧
      (closedBall z (8 * radius S z) ∩ ball y (radius S y)).Nonempty) :
    s.card ≤ 81 ^ finrank ℝ V := by
  apply card_le_of_separated s hy
  · intro z hz
    exact (radius_comparable_of_inter S (hs z hz).2).2.2
  · intro z hz w hw hzw
    have hrad := (radius_comparable_of_inter S (hs z hz).2).1
    have hnot : w ∉ ball z (radius S z) := by
      intro hmem
      exact Set.disjoint_left.1 (hdisj (hs z hz).1 (hs w hw).1 hzw)
        hmem (mem_ball_self (hpos w (hs w hw).1))
    have hdist : radius S z ≤ dist z w := by
      simpa only [mem_ball, not_lt, dist_comm] using hnot
    exact hrad.trans hdist
theorem finite_inter {S C : Set V}
    (hpos : ∀ z ∈ C, 0 < radius S z)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    {y : V} (hy : 0 < radius S y) :
    {z ∈ C | (closedBall z (8 * radius S z) ∩ ball y (radius S y)).Nonempty}.Finite := by
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (81 ^ finrank ℝ V + 1)
  have := card_inter_le hpos hdisj hy s (fun z hz => hs hz)
  omega
theorem exists_cover {S : Set V} (hS : IsClosed S) (hne : S.Nonempty) :
    ∃ C : Set V, C ⊆ Sᶜ ∧ C.Countable ∧
      C.PairwiseDisjoint (fun z => ball z (radius S z)) ∧
      Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z) ∧
      (∀ z ∈ C, closedBall z (8 * radius S z) ⊆ Sᶜ) ∧
      (LocallyFinite fun z : C =>
        {y : ↥(Sᶜ) | (y : V) ∈ closedBall (z : V) (8 * radius S z)}) ∧
      ∀ y ∉ S, ∀ s : Finset V,
        (∀ z ∈ s, z ∈ C ∧ y ∈ closedBall z (8 * radius S z)) →
          s.card ≤ 81 ^ finrank ℝ V := by
  obtain ⟨C, hC, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    Sᶜ (fun x : V => x) (radius S) (1 / 20) (fun x _ => radius_le S x) 5 (by norm_num)
  have hpos : ∀ z ∈ C, 0 < radius S z := fun z hz => radius_pos S hS hne (hC hz)
  have hcount := hdisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun z hz => ⟨z, mem_ball_self (hpos z hz)⟩)
  refine ⟨C, hC, hcount, hdisj, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨z, hz, hball⟩ := hcover y hy
      exact mem_iUnion₂.2 ⟨z, hz, hball (mem_ball_self (radius_pos S hS hne hy))⟩
    · apply iUnion₂_subset
      intro z hz y hy
      apply closedBall_subset_compl S (hpos z hz)
      have hy' : dist y z < 5 * radius S z := hy
      show dist y z ≤ 8 * radius S z
      linarith [hpos z hz]
  · exact fun z hz => closedBall_subset_compl S (hpos z hz)
  · intro y
    refine ⟨{w : ↥(Sᶜ) | (w : V) ∈ ball (y : V) (radius S y)}, ?_, ?_⟩
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ (radius_pos S hS hne y.property))
    · have hfin := finite_inter hpos hdisj (radius_pos S hS hne y.property)
      apply (hfin.preimage Subtype.val_injective.injOn).subset
      intro z hz
      obtain ⟨w, hwz, hwy⟩ := hz
      exact ⟨z.property, ⟨w, hwz, hwy⟩⟩
  · intro y hy s hs
    apply card_inter_le hpos hdisj (radius_pos S hS hne hy) s
    intro z hz
    exact ⟨(hs z hz).1, ⟨y, (hs z hz).2, mem_ball_self (radius_pos S hS hne hy)⟩⟩
end FiniteDimension
end FunctionalInequalities.Analysis.WhitneyCover
end
end

-- FunctionalInequalities.Analysis.Whitney.Bump
section
noncomputable section
open Set Metric Function
open scoped ContDiff Topology
namespace FunctionalInequalities.Analysis.WhitneyCover
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def baseBump : ContDiffBump (0 : V) := ⟨5, 8, by norm_num, by norm_num⟩
def bump (z : V) (r : ℝ) (y : V) : ℝ := (baseBump (V := V)) (r⁻¹ • (y - z))
theorem contDiff_bump (z : V) (r : ℝ) : ContDiff ℝ ∞ (bump z r) := by
  exact (baseBump (V := V)).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
theorem bump_nonneg (z : V) (r : ℝ) (y : V) : 0 ≤ bump z r y :=
  (baseBump (V := V)).nonneg
theorem bump_le_one (z : V) (r : ℝ) (y : V) : bump z r y ≤ 1 :=
  (baseBump (V := V)).le_one
theorem bump_eq_one {z y : V} {r : ℝ} (hr : 0 < r) (hy : dist y z ≤ 5 * r) :
    bump z r y = 1 := by
  apply (baseBump (V := V)).one_of_mem_closedBall
  change dist (r⁻¹ • (y - z)) 0 ≤ 5
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  rw [← div_eq_inv_mul, div_le_iff₀ hr, ← dist_eq_norm]
  exact hy
theorem bump_eq_zero {z y : V} {r : ℝ} (hr : 0 < r) (hy : 8 * r ≤ dist y z) :
    bump z r y = 0 := by
  apply (baseBump (V := V)).zero_of_le_dist
  change 8 ≤ dist (r⁻¹ • (y - z)) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  rw [← div_eq_inv_mul, le_div_iff₀ hr, ← dist_eq_norm]
  exact hy
theorem tsupport_bump_subset (z : V) {r : ℝ} (hr : 0 < r) :
    tsupport (bump z r) ⊆ closedBall z (8 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra h
  have hz := bump_eq_zero hr (le_of_lt (not_le.1 h))
  exact hy hz
theorem exists_derivative_bound [FiniteDimensional ℝ V] :
    ∃ M : ℝ, 0 < M ∧ ∀ z : V, ∀ r : ℝ, 0 < r → ∀ y : V,
      ‖fderiv ℝ (bump z r) y‖ ≤ M / r := by
  have hb : ContDiff ℝ 1 ((baseBump (V := V)) : V → ℝ) := (baseBump (V := V)).contDiff
  obtain ⟨M, hM⟩ := ((baseBump (V := V)).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z r hr y => ?_⟩
  have hlin : HasFDerivAt (fun y : V => r⁻¹ • (y - z))
      (r⁻¹ • ContinuousLinearMap.id ℝ V) y :=
    ((hasFDerivAt_id y).sub_const z).const_smul _
  have hd := (hb.differentiable one_ne_zero _).hasFDerivAt.comp y hlin
  change ‖fderiv ℝ (((baseBump (V := V)) : V → ℝ) ∘ (fun y => r⁻¹ • (y - z))) y‖ ≤ _
  rw [hd.fderiv]
  have hop : ‖r⁻¹ • ContinuousLinearMap.id ℝ V‖ ≤ r⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.2 hr.le)).trans_eq
      (mul_one _)
  calc
    _ ≤ ‖fderiv ℝ ((baseBump (V := V)) : V → ℝ) (r⁻¹ • (y - z))‖ *
        ‖r⁻¹ • ContinuousLinearMap.id ℝ V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max M 1 * r⁻¹ := mul_le_mul ((hM _).trans (le_max_left _ _)) hop
      (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))
    _ = max M 1 / r := (div_eq_mul_inv _ _).symm
end FunctionalInequalities.Analysis.WhitneyCover
end
end

-- FunctionalInequalities.Analysis.Whitney.Partition
section
noncomputable section
open Set Metric Function Filter
open scoped ContDiff Topology
namespace FunctionalInequalities.Analysis.WhitneyCover
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def bumpFamily (S C : Set V) (z y : V) : ℝ := by
  classical
  exact if z ∈ C then bump z (radius S z) y else 0
def bumpSum (S C : Set V) (y : V) : ℝ := ∑ᶠ z, bumpFamily S C z y
def weight (S C : Set V) (z y : V) : ℝ := bumpFamily S C z y / bumpSum S C y
theorem contDiff_bumpFamily (S C : Set V) (z : V) : ContDiff ℝ ∞ (bumpFamily S C z) := by
  classical
  unfold bumpFamily
  split_ifs
  · exact contDiff_bump z (radius S z)
  · exact contDiff_const
theorem bumpFamily_nonneg (S C : Set V) (z y : V) : 0 ≤ bumpFamily S C z y := by
  classical by_cases hz : z ∈ C <;> simp [bumpFamily, hz, bump_nonneg]
theorem bumpFamily_le_one (S C : Set V) (z y : V) : bumpFamily S C z y ≤ 1 := by
  classical by_cases hz : z ∈ C <;> simp [bumpFamily, hz, bump_le_one]
theorem bumpSum_eq_sum {S C : Set V} {t : Finset V} {y : V}
    (h : ∀ z ∉ t, bumpFamily S C z y = 0) :
    bumpSum S C y = ∑ z ∈ t, bumpFamily S C z y := by
  apply finsum_eq_finsetSum_of_support_subset
  intro z hz
  by_contra hzt
  exact hz (h z hzt)
theorem norm_fderiv_div_le {b B : V → ℝ} {y : V}
    (hb : DifferentiableAt ℝ b y) (hB : DifferentiableAt ℝ B y)
    (hb0 : 0 ≤ b y) (hb1 : b y ≤ 1) (hB1 : 1 ≤ B y) :
    ‖fderiv ℝ (fun x => b x / B x) y‖ ≤ ‖fderiv ℝ b y‖ + ‖fderiv ℝ B y‖ := by
  have hB0 : 0 < B y := zero_lt_one.trans_le hB1
  have hi := (hasDerivAt_inv hB0.ne').comp_hasFDerivAt y hB.hasFDerivAt
  have hiBound : ‖(-(B y ^ 2)⁻¹) • fderiv ℝ B y‖ ≤ ‖fderiv ℝ B y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    have hsq : 1 ≤ B y ^ 2 := by nlinarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ hsq) (norm_nonneg (fderiv ℝ B y))
  have hprod := hb.hasFDerivAt.fun_mul hi
  simp only [Function.comp_def] at hprod
  simp only [div_eq_mul_inv]
  rw [hprod.fderiv]
  have hnorm := norm_add_le (b y • (-(B y ^ 2)⁻¹ • fderiv ℝ B y))
    ((B y)⁻¹ • fderiv ℝ b y)
  have h1 : ‖b y • (-(B y ^ 2)⁻¹ • fderiv ℝ B y)‖ ≤ ‖fderiv ℝ B y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    simpa only [one_mul] using mul_le_mul hb1 hiBound (norm_nonneg _) zero_le_one
  have h2 : ‖(B y)⁻¹ • fderiv ℝ b y‖ ≤ ‖fderiv ℝ b y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB0)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ hB1) (norm_nonneg (fderiv ℝ b y))
  exact hnorm.trans (by linarith)
section Cover
variable [FiniteDimensional ℝ V] {S C : Set V}
theorem exists_local_finset (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z))) {y : V} (hy : y ∉ S) :
    ∃ t : Finset V, (∀ z ∈ t, z ∈ C) ∧ t.card ≤ 81 ^ Module.finrank ℝ V ∧
      (∀ z ∈ t, radius S y / 2 ≤ radius S z ∧ radius S z ≤ 2 * radius S y ∧
        dist z y ≤ 20 * radius S y) ∧
      ∀ w ∈ ball y (radius S y), ∀ z ∉ t, bumpFamily S C z w = 0 := by
  classical
  have hpos : ∀ z ∈ C, 0 < radius S z := fun z hz => radius_pos S hS hne (hC hz)
  have hfin := finite_inter hpos hdisj (radius_pos S hS hne hy)
  refine ⟨hfin.toFinset, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (hfin.mem_toFinset.1 hz).1
  · exact card_inter_le hpos hdisj (radius_pos S hS hne hy) _
      (fun z hz => hfin.mem_toFinset.1 hz)
  · intro z hz
    exact radius_comparable_of_inter S (hfin.mem_toFinset.1 hz).2
  · intro w hw z hz
    by_cases hzC : z ∈ C
    · simp only [bumpFamily, if_pos hzC]
      apply bump_eq_zero (hpos z hzC)
      by_contra h
      apply hz
      exact hfin.mem_toFinset.2 ⟨hzC, ⟨w, le_of_lt (not_le.1 h), hw⟩⟩
    · simp [bumpFamily, hzC]
theorem contDiffAt_bumpSum (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z))) {y : V} (hy : y ∉ S) :
    ContDiffAt ℝ ∞ (bumpSum S C) y := by
  obtain ⟨t, -, -, -, ht⟩ := exists_local_finset hS hne hC hdisj hy
  apply
    (ContDiff.sum
        (fun z (_ : z ∈ t) => contDiff_bumpFamily S C z)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds y (radius_pos S hS hne hy)] with w hw
  exact bumpSum_eq_sum (ht w hw)
theorem one_le_bumpSum (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z)) {y : V} (hy : y ∉ S) :
    1 ≤ bumpSum S C y := by
  classical
  obtain ⟨t, -, -, -, ht⟩ := exists_local_finset hS hne hC hdisj hy
  have hym : y ∈ ball y (radius S y) := mem_ball_self (radius_pos S hS hne hy)
  have hz := hy
  change y ∈ Sᶜ at hz
  rw [hcover] at hz
  obtain ⟨z, hzC, hyz⟩ := mem_iUnion₂.1 hz
  have hb : bumpFamily S C z y = 1 := by
    simp only [bumpFamily, if_pos hzC]
    exact bump_eq_one (radius_pos S hS hne (hC hzC)) (le_of_lt hyz)
  have hzt : z ∈ t := by
    by_contra h
    have := ht y hym z h
    linarith
  rw [bumpSum_eq_sum (ht y hym), ← hb]
  exact Finset.single_le_sum (fun i _ => bumpFamily_nonneg S C i y) hzt
theorem contDiffOn_weight (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z)) (z : V) :
    ContDiffOn ℝ ∞ (weight S C z) Sᶜ := by
  intro y hy
  exact
    ((contDiff_bumpFamily S C z).contDiffAt.div (contDiffAt_bumpSum hS hne hC hdisj hy)
        (ne_of_gt
          (lt_of_lt_of_le zero_lt_one
            (one_le_bumpSum hS hne hC hdisj hcover hy)))).contDiffWithinAt
theorem weight_nonneg (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z)) (z : V) {y : V} (hy : y ∉ S) :
    0 ≤ weight S C z y :=
  div_nonneg (bumpFamily_nonneg S C z y)
    (zero_le_one.trans (one_le_bumpSum hS hne hC hdisj hcover hy))
theorem sum_weight_eq_one (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z)) {y : V} (hy : y ∉ S) :
    ∑ᶠ z, weight S C z y = 1 := by
  classical
  obtain ⟨t, -, -, -, ht⟩ := exists_local_finset hS hne hC hdisj hy
  have hym : y ∈ ball y (radius S y) := mem_ball_self (radius_pos S hS hne hy)
  have hsupport : support (fun z => weight S C z y) ⊆ (t : Set V) := by
    intro z hz
    by_contra hzt
    exact hz (by simp [weight, ht y hym z hzt])
  rw [finsum_eq_finsetSum_of_support_subset _ hsupport]
  simp only [weight, ← Finset.sum_div, ← bumpSum_eq_sum (ht y hym)]
  exact div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_bumpSum hS hne hC hdisj hcover hy)))
omit [FiniteDimensional ℝ V] in
theorem tsupport_weight_subset (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    {z : V} (hz : z ∈ C) : tsupport (weight S C z) ⊆ closedBall z (8 * radius S z) := by
  classical
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  by_contra hyb
  have hb := bump_eq_zero (radius_pos S hS hne (hC hz)) (le_of_lt (not_le.1 hyb))
  exact hy (by simp [weight, bumpFamily, hz, hb])
theorem exists_weight_derivative_bound (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z)) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∉ S, ∀ z : V,
      ‖fderiv ℝ (weight S C z) y‖ ≤ K / radius S y := by
  classical
  obtain ⟨M, hM, hMb⟩ := exists_derivative_bound (V := V)
  let N : ℝ := (81 ^ Module.finrank ℝ V : ℕ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨2 * M * (N + 1), by positivity, fun y hy z => ?_⟩
  have hry := radius_pos S hS hne hy
  obtain ⟨t, htC, htN, htrad, ht⟩ := exists_local_finset hS hne hC hdisj hy
  have htN' : (t.card : ℝ) ≤ N := by dsimp [N]; exact_mod_cast htN
  have hdb : ∀ i ∈ t, ‖fderiv ℝ (bumpFamily S C i) y‖ ≤ 2 * M / radius S y := by
    intro i hi
    have hri := radius_pos S hS hne (hC (htC i hi))
    have heq : bumpFamily S C i = bump i (radius S i) := by
      funext w; simp [bumpFamily, htC i hi]
    rw [heq]
    apply (hMb i _ hri y).trans
    rw [div_le_div_iff₀ hri hry]
    nlinarith [(htrad i hi).1]
  have hsum := HasFDerivAt.fun_sum (u := t)
    (fun i (_ : i ∈ t) => ((contDiff_bumpFamily S C i).differentiable (by simp) y).hasFDerivAt)
  have hlocal : bumpSum S C =ᶠ[𝓝 y] fun w => ∑ i ∈ t, bumpFamily S C i w := by
    filter_upwards [ball_mem_nhds y hry] with w hw
    exact bumpSum_eq_sum (ht w hw)
  have hD := hsum.congr_of_eventuallyEq hlocal
  have hDB : ‖fderiv ℝ (bumpSum S C) y‖ ≤ N * (2 * M / radius S y) := by
    rw [hD.fderiv]
    calc
      _ ≤ ∑ i ∈ t, ‖fderiv ℝ (bumpFamily S C i) y‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ t, 2 * M / radius S y := Finset.sum_le_sum hdb
      _ = (t.card : ℝ) * (2 * M / radius S y) := by simp
      _ ≤ N * (2 * M / radius S y) := mul_le_mul_of_nonneg_right htN' (by positivity)
  by_cases hzt : z ∈ t
  · have h := norm_fderiv_div_le
      ((contDiff_bumpFamily S C z).differentiable (by simp) y) hD.differentiableAt
      (bumpFamily_nonneg S C z y) (bumpFamily_le_one S C z y)
      (one_le_bumpSum hS hne hC hdisj hcover hy)
    change ‖fderiv ℝ (fun w => bumpFamily S C z w / bumpSum S C w) y‖ ≤ _
    apply h.trans
    have heq : 2 * M / radius S y + N * (2 * M / radius S y) =
        2 * M * (N + 1) / radius S y := by ring
    rw [← heq]
    exact add_le_add (hdb z hzt) hDB
  · have heq : weight S C z =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [ball_mem_nhds y hry] with w hw
      simp [weight, ht w hw z hzt]
    rw [((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq heq).fderiv, norm_zero]
    positivity
end Cover
end FunctionalInequalities.Analysis.WhitneyCover
end
end

-- FunctionalInequalities.Analysis.Whitney.Construction
section
noncomputable section
open Set Metric Function Filter
open scoped ContDiff Topology
namespace FunctionalInequalities.Analysis.WhitneyJet
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem hasFDerivAt_affine (f : V → ℝ) (F : V → V →L[ℝ] ℝ) (a y : V) :
    HasFDerivAt (affine f F a) (F a) y := by
  change HasFDerivAt (fun w => f a + F a (w - a)) (F a) y
  simp_rw [map_sub]
  exact ((F a).hasFDerivAt.sub_const (F a a)).const_add (f a)
theorem contDiff_affine (f : V → ℝ) (F : V → V →L[ℝ] ℝ) (a : V) :
    ContDiff ℝ ∞ (affine f F a) := by
  exact contDiff_const.add ((F a).contDiff.comp (contDiff_id.sub contDiff_const))
def candidate (S C : Set V) (p : V → V) (f : V → ℝ) (F : V → V →L[ℝ] ℝ) (y : V) : ℝ :=
  ∑ᶠ z, WhitneyCover.weight S C z y * affine f F (p z) y
open WhitneyCover
theorem candidate_eq_sum {S C : Set V} (p : V → V) (f : V → ℝ) (F : V → V →L[ℝ] ℝ)
    {t : Finset V} {y : V} (ht : ∀ z ∉ t, bumpFamily S C z y = 0) :
    candidate S C p f F y = ∑ z ∈ t, weight S C z y * affine f F (p z) y := by
  apply finsum_eq_finsetSum_of_support_subset
  intro z hz
  by_contra hzt
  exact hz (by simp [weight, ht z hzt])
section FiniteDimension
variable [FiniteDimensional ℝ V] {S C : Set V}
theorem contDiffOn_candidate (hS : IsClosed S) (hne : S.Nonempty) (hC : C ⊆ Sᶜ)
    (hdisj : C.PairwiseDisjoint (fun z => ball z (radius S z)))
    (hcover : Sᶜ = ⋃ z ∈ C, ball z (5 * radius S z))
    (p : V → V) (f : V → ℝ) (F : V → V →L[ℝ] ℝ) :
    ContDiffOn ℝ ∞ (candidate S C p f F) Sᶜ := by
  intro y hy
  obtain ⟨t, -, -, -, ht⟩ := exists_local_finset hS hne hC hdisj hy
  have hsum : ContDiffAt ℝ ∞ (fun w => ∑ z ∈ t, weight S C z w * affine f F (p z) w) y := by
    apply ContDiffAt.sum
    intro z _
    exact ((contDiffOn_weight hS hne hC hdisj hcover z).contDiffAt
      (hS.isOpen_compl.mem_nhds hy)).mul (contDiff_affine f F (p z)).contDiffAt
  apply (hsum.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [ball_mem_nhds y (radius_pos S hS hne hy)] with w hw
  exact candidate_eq_sum p f F (ht w hw)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem dist_anchor_le {y z a : V} (hdy : infDist y S < 1 / 2)
    (hz : radius S z ≤ 2 * radius S y ∧ dist z y ≤ 20 * radius S y)
    (ha : infDist z S = dist z a) : dist a y ≤ 3 * infDist y S := by
  have hry : 20 * radius S y = infDist y S := by
    dsimp [radius]
    rw [min_eq_right (by linarith : infDist y S ≤ 1)]
    ring
  have hmin : min 1 (infDist z S) < 1 := by
    have hrz := hz.1
    dsimp [radius] at hrz
    have hm : min 1 (infDist y S) ≤ infDist y S := min_le_right _ _
    linarith
  have hdz : infDist z S ≤ 1 := by
    by_contra h
    rw [min_eq_left (le_of_lt (not_le.1 h))] at hmin
    exact (lt_irrefl 1) hmin
  have hrz : 20 * radius S z = infDist z S := by
    dsimp [radius]; rw [min_eq_right hdz]; ring
  have hdist := dist_triangle a z y
  rw [dist_comm a z, ← ha] at hdist
  linarith [hz.1, hz.2]
omit [FiniteDimensional ℝ V] in
theorem derivative_sum_sub (t : Finset V) (φ : V → ℝ) (D : V → V →L[ℝ] ℝ)
    (A : V → ℝ) (G : V → V →L[ℝ] ℝ) (a : ℝ) (L : V →L[ℝ] ℝ)
    (hφ : ∑ i ∈ t, φ i = 1) (hD : ∑ i ∈ t, D i = 0) :
    (∑ i ∈ t, (φ i • G i + A i • D i)) - L =
      (∑ i ∈ t, φ i • (G i - L)) + (∑ i ∈ t, (A i - a) • D i) := by
  have h1 : (∑ i ∈ t, φ i • (G i - L)) = (∑ i ∈ t, φ i • G i) - L := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ, one_smul]
  have h2 : (∑ i ∈ t, (A i - a) • D i) = ∑ i ∈ t, A i • D i := by
    calc
      _ = ∑ i ∈ t, (A i • D i - a • D i) :=
        Finset.sum_congr rfl (fun i _ => sub_smul (A i) a (D i))
      _ = (∑ i ∈ t, A i • D i) - a • (∑ i ∈ t, D i) := by
        rw [Finset.sum_sub_distrib, Finset.smul_sum]
      _ = _ := by rw [hD, smul_zero, sub_zero]
  rw [h1, h2, Finset.sum_add_distrib]
  module
theorem exists_compl_approx (hS : IsCompact S) (hne : S.Nonempty) {f : V → ℝ}
    {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (hR :
      ∀ ε : ℝ,
        0 < ε →
          ∃ δ : ℝ,
            0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ → ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖) :
    ∃ w : V → ℝ,
      ContDiffOn ℝ 1 w Sᶜ ∧
        ∀ ε : ℝ,
          0 < ε →
            ∃ δ : ℝ,
              0 < δ ∧
                ∀ y ∉ S,
                  ∀ a ∈ S,
                    infDist y S = dist y a →
                      infDist y S < δ →
                        ‖w y - affine f F a y‖ ≤ ε * infDist y S ∧ ‖fderiv ℝ w y - F a‖ ≤ ε := by
  classical
  obtain ⟨C, hC, -, hdisj, hcover, -, -, -⟩ := exists_cover hS.isClosed hne
  choose p hpS hpdist using fun z : V => hS.exists_infDist_eq_dist hne z
  obtain ⟨K, hK, hKder⟩ := exists_weight_derivative_bound hS.isClosed hne hC hdisj hcover
  let N : ℝ := (81 ^ Module.finrank ℝ V : ℕ)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  let w := candidate S C p f F
  have hw := contDiffOn_candidate hS.isClosed hne hC hdisj hcover p f F
  refine ⟨w, hw.of_le (by simp), fun ε hε => ?_⟩
  let η := ε / (8 + 140 * N * K)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δR, hδR, hrem⟩ := hR η hη
  obtain ⟨δF, hδF, hder⟩ :=
    Metric.uniformContinuousOn_iff.1 (hS.uniformContinuousOn_of_continuous hF) η hη
  refine
    ⟨min (1 / 2) (min (δR / 4) (δF / 4)),
      lt_min (by norm_num) (lt_min (by positivity) (by positivity)), ?_⟩
  intro y hy a ha hnear hyd
  have hry := radius_pos S hS.isClosed hne hy
  have hdy := (hS.isClosed.notMem_iff_infDist_pos hne).1 hy
  have hyd1 : infDist y S < 1 / 2 := hyd.trans_le (min_le_left _ _)
  have hydR : 4 * infDist y S < δR := by
    have := hyd.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hydF : 4 * infDist y S < δF := by
    have := hyd.trans_le ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hscale : 20 * radius S y = infDist y S := by
    dsimp [radius];
    rw [min_eq_right (by linarith : infDist y S ≤ 1)]; ring
  obtain ⟨t, htC, htN, htrad, ht⟩ := exists_local_finset hS.isClosed hne hC hdisj hy
  have htN' : (t.card : ℝ) ≤ N := by dsimp [N]; exact_mod_cast htN
  have hym : y ∈ ball y (radius S y) := mem_ball_self hry
  have hφzero : ∀ q ∈ ball y (radius S y), ∀ z ∉ t, weight S C z q = 0 := by
    intro q hq z hz;
    simp [weight, ht q hq z hz]
  have hsum1 : ∀ q ∈ ball y (radius S y), ∑ z ∈ t, weight S C z q = 1 := by
    intro q hq
    have hqS : q ∉ S :=
      closedBall_subset_compl S hry
        (show dist q y ≤ 8 * radius S y by have : dist q y < radius S y := hq; linarith)
    rw [← sum_weight_eq_one hS.isClosed hne hC hdisj hcover hqS]
    symm
    apply finsum_eq_finsetSum_of_support_subset
    intro z hz
    by_contra hzt
    exact hz (hφzero q hq z hzt)
  have hφder : ∀ z, HasFDerivAt (weight S C z) (fderiv ℝ (weight S C z) y) y := by
    intro z
    exact
      ((contDiffOn_weight hS.isClosed hne hC hdisj hcover z).differentiableOn (by simp) y
              hy).differentiableAt
          (hS.isClosed.isOpen_compl.mem_nhds hy) |>.hasFDerivAt
  have hsumD : ∑ z ∈ t, fderiv ℝ (weight S C z) y = 0 := by
    have h :=
      (HasFDerivAt.fun_sum (fun z (_ : z ∈ t) => hφder z)).congr_of_eventuallyEq
        (show (fun _ : V => (1 : ℝ)) =ᶠ[𝓝 y] (fun q => ∑ z ∈ t, weight S C z q) by
          filter_upwards [ball_mem_nhds y hry] with q hq
          exact (hsum1 q hq).symm)
    simpa using h.fderiv.symm
  have hlocal : w =ᶠ[𝓝 y] fun q => ∑ z ∈ t, weight S C z q * affine f F (p z) q := by
    filter_upwards [ball_mem_nhds y hry] with q hq
    exact candidate_eq_sum p f F (ht q hq)
  have hDw :=
    (HasFDerivAt.fun_sum
          (fun z (_ : z ∈ t) =>
            (hφder z).fun_mul (hasFDerivAt_affine f F (p z) y))).congr_of_eventuallyEq
      hlocal
  have hpnear : ∀ z ∈ t, dist (p z) y ≤ 3 * infDist y S ∧ dist (p z) a ≤ 4 * infDist y S := by
    intro z hz
    have h1 := dist_anchor_le hyd1 (htrad z hz).2 (hpdist z)
    refine ⟨h1, ?_⟩
    have := dist_triangle (p z) y a
    rw [← hnear] at this
    linarith
  have hG : ∀ z ∈ t, ‖F (p z) - F a‖ ≤ η := by
    intro z hz
    have := hder (p z) (hpS z) a ha ((hpnear z hz).2.trans_lt hydF)
    simpa only [dist_eq_norm] using this.le
  have hA : ∀ z ∈ t, ‖affine f F (p z) y - affine f F a y‖ ≤ 7 * η * infDist y S := by
    intro z hz
    have h1 :=
      hrem a ha (p z) (hpS z) (by rw [← dist_eq_norm]; exact (hpnear z hz).2.trans_lt hydR)
    have h2 := norm_affine_sub_le f F (p z) a y
    have h3 := mul_le_mul_of_nonneg_right (hG z hz) (norm_nonneg (y - p z))
    have h4 := mul_le_mul_of_nonneg_left (hpnear z hz).2 hη.le
    have h5 := mul_le_mul_of_nonneg_left (hpnear z hz).1 hη.le
    simp only [dist_eq_norm] at h4 h5
    rw [norm_sub_rev y (p z)] at h2 h3
    linarith
  have hvalue : ‖w y - affine f F a y‖ ≤ 7 * η * infDist y S := by
    have heq :
      w y - affine f F a y = ∑ z ∈ t, weight S C z y * (affine f F (p z) y - affine f F a y) := by
      rw [hlocal.self_of_nhds]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1 y hym, one_mul]
    rw [heq]
    calc
      _ ≤ ∑ z ∈ t, ‖weight S C z y * (affine f F (p z) y - affine f F a y)‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ t, weight S C z y * (7 * η * infDist y S) := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (weight_nonneg hS.isClosed hne hC hdisj hcover z hy)]
        exact
          mul_le_mul_of_nonneg_left (hA z hz)
            (weight_nonneg hS.isClosed hne hC hdisj hcover z hy)
      _ = _ := by rw [← Finset.sum_mul, hsum1 y hym, one_mul]
  have hgradient : ‖fderiv ℝ w y - F a‖ ≤ η + 140 * N * K * η := by
    rw [hDw.fderiv,
      derivative_sum_sub t (fun z => weight S C z y) (fun z => fderiv ℝ (weight S C z) y)
        (fun z => affine f F (p z) y) (fun z => F (p z)) (affine f F a y) (F a) (hsum1 y hym)
        hsumD]
    have hfirst : ‖∑ z ∈ t, weight S C z y • (F (p z) - F a)‖ ≤ η := by
      calc
        _ ≤ ∑ z ∈ t, ‖weight S C z y • (F (p z) - F a)‖ := norm_sum_le _ _
        _ ≤ ∑ z ∈ t, weight S C z y * η := by
          apply Finset.sum_le_sum
          intro z hz
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (weight_nonneg hS.isClosed hne hC hdisj hcover z hy)]
          exact
            mul_le_mul_of_nonneg_left (hG z hz)
              (weight_nonneg hS.isClosed hne hC hdisj hcover z hy)
        _ = _ := by rw [← Finset.sum_mul, hsum1 y hym, one_mul]
    have hsecond :
      ‖∑ z ∈ t, (affine f F (p z) y - affine f F a y) • fderiv ℝ (weight S C z) y‖ ≤
        140 * N * K * η := by
      calc
        _ ≤ ∑ z ∈ t, ‖(affine f F (p z) y - affine f F a y) • fderiv ℝ (weight S C z) y‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _z ∈ t, (7 * η * infDist y S) * (K / radius S y) := by
          apply Finset.sum_le_sum
          intro z hz
          rw [norm_smul]
          exact mul_le_mul (hA z hz) (hKder y hy z) (norm_nonneg _) (by positivity)
        _ = (t.card : ℝ) * (140 * K * η) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [← hscale]
          field_simp
          ring
        _ ≤ N * (140 * K * η) := mul_le_mul_of_nonneg_right htN' (by positivity)
        _ = _ := by ring
    exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  have hηε : (8 + 140 * N * K) * η = ε := by
    dsimp [η]
    field_simp
  have hvalueε : 7 * η ≤ ε := by
    have : 0 ≤ 140 * N * K * η := by positivity
    nlinarith
  have hgradε : η + 140 * N * K * η ≤ ε := by nlinarith
  exact ⟨hvalue.trans (mul_le_mul_of_nonneg_right hvalueε hdy.le), hgradient.trans hgradε⟩
theorem exists_contDiff_extension (hS : IsCompact S)
    {f : V → ℝ} {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F S)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ < δ →
        ‖f y - f x - F x (y - x)‖ ≤ ε * ‖y - x‖) :
    ∃ v : V → ℝ, ContDiff ℝ 1 v ∧ EqOn v f S ∧
      ∀ x ∈ S, fderiv ℝ v x = F x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, contDiff_const, by simp, by simp⟩
  · obtain ⟨w, hw, happ⟩ := exists_compl_approx hS hne hF hR
    exact exists_contDiff_of_compl_approx hS hF hR hw happ
end FiniteDimension
end FunctionalInequalities.Analysis.WhitneyJet
end
end

-- FunctionalInequalities.Analysis.Lipschitz.C1Pieces
section
noncomputable section
open Set MeasureTheory
open scoped ContDiff NNReal
namespace FunctionalInequalities.Analysis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem exists_contDiff_pieces {u : V → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∃ (S : ℕ → Set V) (v : ℕ → V → ℝ),
      (∀ j, MeasurableSet (S j)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧
          (volume : Measure V) (⋃ j, S j)ᶜ = 0 ∧
            (∀ j, ContDiff ℝ 1 (v j)) ∧
              ∀ j,
                ∀ x ∈ S j,
                  DifferentiableAt ℝ u x ∧ v j x = u x ∧ fderiv ℝ (v j) x = fderiv ℝ u x := by
  classical
  obtain ⟨C, hCnull, hC⟩ := LipschitzJet.exists_compact_jets (volume : Measure V) hu
  choose v hv hval hder using fun j =>
    WhitneyJet.exists_contDiff_extension (hC j).1 (hC j).2.2.1 (hC j).2.2.2
  refine
    ⟨disjointed C, v, MeasurableSet.disjointed (fun j => (hC j).1.measurableSet),
      disjoint_disjointed C, ?_, hv, ?_⟩
  · simpa only [iUnion_disjointed] using hCnull
  · intro j x hx
    have hxC := disjointed_subset C j hx
    exact ⟨(hC j).2.1 x hxC, hval j hxC, hder j x hxC⟩
end FunctionalInequalities.Analysis
end
end

-- FunctionalInequalities.Analysis.Lipschitz.VectorPieces
section
noncomputable section
open MeasureTheory Module Set
open scoped ContDiff NNReal
namespace FunctionalInequalities.Analysis
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
theorem exists_contDiff_pieces_vector {u : V → W} {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∃ (S : ℕ → Set V) (v : ℕ → V → W),
      (∀ j, MeasurableSet (S j)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      (volume : Measure V) (⋃ j, S j)ᶜ = 0 ∧ (∀ j, ContDiff ℝ 1 (v j)) ∧
      ∀ j, ∀ x ∈ S j, DifferentiableAt ℝ u x ∧
        v j x = u x ∧ fderiv ℝ (v j) x = fderiv ℝ u x := by
  classical
  set e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) := (stdOrthonormalBasis ℝ W).repr with he
  set L : (Fin (finrank ℝ W) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) :=
    ((EuclideanSpace.equiv (Fin (finrank ℝ W)) ℝ).symm :
      (Fin (finrank ℝ W) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W))) with hL
  choose S w hSm hSd hSnull hwC hjet using fun i : Fin (finrank ℝ W) =>
    exists_contDiff_pieces (lipschitzWith_coord e hu i)
  obtain ⟨T, hTm, hTd, hTnull, hTsub⟩ :=
    exists_common_refinement (finrank ℝ W) S hSm hSd hSnull
  choose f hf using hTsub
  have hvC : ∀ n, ContDiff ℝ 1 (fun y => e.symm (L (fun i => w i (f n i) y))) := by
    intro n
    have hpi : ContDiff ℝ 1 (fun y => (fun i => w i (f n i) y : Fin (finrank ℝ W) → ℝ)) :=
      contDiff_pi.2 fun i => hwC i (f n i)
    exact e.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp (L.contDiff.comp hpi)
  refine ⟨T, fun n y => e.symm (L (fun i => w i (f n i) y)), hTm, hTd, hTnull, hvC, ?_⟩
  · intro n x hx
    have hcoord := fun i => hjet i (f n i) x (Set.mem_iInter.1 (hf n hx) i)
    have hdu : DifferentiableAt ℝ u x := differentiableAt_of_coord e fun i => (hcoord i).1
    have hev : ∀ (y : V) (i : Fin (finrank ℝ W)),
        e (e.symm (L (fun i => w i (f n i) y))) i = w i (f n i) y := by
      intro y i
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    refine ⟨hdu, eq_and_fderiv_eq_of_coord e hdu ((hvC n).differentiable one_ne_zero x)
      (fun i => ?_) (fun i => ?_)⟩
    · rw [hev x i]
      exact (hcoord i).2.1
    · have hfun : (fun y => e (e.symm (L (fun i => w i (f n i) y))) i) = w i (f n i) :=
        funext fun y => hev y i
      rw [hfun]
      exact (hcoord i).2.2
end FunctionalInequalities.Analysis
end
end

end

section

open MeasureTheory Filter Metric Set OMA.S_mo_377580 Preiss
open scoped ENNReal NNReal Topology ContDiff MeasureTheory

namespace OMA
variable {m n : ℕ}

theorem straighten (hmn : m ≤ n) (V : Plane m n) :
    ∃ A : E n ≃L[ℝ] E n, ∀ x : V.1, ∀ j : Fin n, m ≤ j.val → A x j = 0 := by
  let L : E m →ₗ[ℝ] E n := {
    toFun := fun v => WithLp.toLp 2 (fun j : Fin n =>
      if h : j.val < m then v ⟨j.val,h⟩ else 0)
    map_add' := by
      intro x y
      ext j
      by_cases h : j.val < m <;> simp [h]
    map_smul' := by
      intro c v
      ext j
      by_cases h : j.val < m <;> simp [h] }
  have hi : Function.Injective L := by
    intro x y h
    ext j
    have hh := congrArg (fun w : E n => w (j.castLE hmn)) h
    simpa [L,j.isLt] using hh
  let T := LinearEquiv.ofInjective L hi
  let B : V.1 ≃ₗ[ℝ] E m := (ContinuousLinearEquiv.ofFinrankEq (by rw [V.property, finrank_euclideanSpace_fin]) : V.1 ≃L[ℝ] E m).toLinearEquiv
  obtain ⟨C,hc⟩ := Submodule.exists_linearEquiv_restrict_eq (B.trans T)
  refine ⟨C.toContinuousLinearEquiv, fun x j hj => ?_⟩
  change C x j = 0
  rw [← hc x]
  change L (B x) j = 0
  simp [L,not_lt.mpr hj]

theorem straighten_graph (hmn : m ≤ n) (V : Plane m n)
    (v : V.1 → ↥(V.1ᗮ)) (hv : ContDiff ℝ 1 v) :
    ∃ e : OpenPartialHomeomorph (E n) (E n),
      (ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target) ∧
      ∀ x : V.1, let y := (x : E n) + (v x : E n)
                 y ∈ e.source ∧ ∀ j : Fin n, m ≤ j.val → e y j = 0 := by
  obtain ⟨A,ha⟩ := straighten hmn V
  let P := V.1.orthogonalProjectionOnto
  let Q := (V.1ᗮ).subtypeL
  have hQ (z : ↥(V.1ᗮ)) : P (Q z) = 0 :=
    V.1.orthogonalProjectionOnto_apply_of_mem_orthogonal z.property
  let f := fun y => A (y - Q (v (P y)))
  let g := fun y => A.symm y + Q (v (P (A.symm y)))
  have hf : ContDiff ℝ 1 f :=
    A.contDiff.comp (contDiff_id.sub (Q.contDiff.comp (hv.comp P.contDiff)))
  have hg : ContDiff ℝ 1 g :=
    A.symm.contDiff.add (Q.contDiff.comp (hv.comp (P.contDiff.comp A.symm.contDiff)))
  let h : E n ≃ₜ E n :=
    { toFun := f
      invFun := g
      left_inv := by intro x; simp [f, g, hQ]
      right_inv := by intro x; simp [f, g, hQ]
      continuous_toFun := hf.continuous
      continuous_invFun := hg.continuous }
  refine ⟨h.toOpenPartialHomeomorph, ⟨hf.contDiffOn, hg.contDiffOn⟩, fun x =>
    ⟨mem_univ _, fun j hj => ?_⟩⟩
  have hP : P x = x := V.1.orthogonalProjectionOnto_mem_subspace_eq_self x
  change A ((x : E n) + Q (v x) - Q (v (P ((x : E n) + Q (v x))))) j = 0
  rw [map_add,hP,hQ,add_zero,add_sub_cancel_right]
  exact ha x j hj

end OMA

end

section
open MeasureTheory Set Filter OMA.S_mo_377580 Preiss
open scoped MeasureTheory NNReal ENNReal ContDiff
namespace OMA

theorem graph_charts {n m : ℕ} (hmn : m ≤ n) (ν : Measure (E n))
    (hac : ν ≪ μH[(m:ℝ)]) (S : Set (E n)) (hS : IsLipschitzGraph m S) :
    ∃ e : ℕ → OpenPartialHomeomorph (E n) (E n),
      (∀ i, ContDiffOn ℝ 1 (e i) (e i).source ∧ ContDiffOn ℝ 1 (e i).symm (e i).target) ∧
      ∀ᵐ y ∂ν, y ∈ S → ∃ i, y ∈ (e i).source ∧ ∀ j : Fin n, m ≤ j.val → (e i y) j = 0 := by
  obtain ⟨V,u,⟨K,hu⟩,rfl⟩ := hS
  obtain ⟨T,v,_,_,hnull,hv,h⟩ :=
    FunctionalInequalities.Analysis.exists_contDiff_pieces_vector hu
  choose e he he' using fun i => straighten_graph hmn V (v i) (hv i)
  let f : V.1 → E n := fun x => (x : E n) + (u x : E n)
  have hf : LipschitzWith (1+K) f := by
    have hi : LipschitzWith 1 (fun x : ↥(V.1ᗮ) => (x : E n)) := isometry_subtype_coe.lipschitz
    have hh : LipschitzWith 1 (fun x : V.1 => (x : E n)) := isometry_subtype_coe.lipschitz
    simpa only [one_mul] using! hh.add (hi.comp hu)
  have ht : μH[(m:ℝ)] (⋃ i, T i)ᶜ = 0 := by
    have ha := Measure.absolutelyContinuous_isAddHaarMeasure
      (μH[(Module.finrank ℝ V.1 : ℝ)] : Measure V.1) volume
    simpa only [V.property] using ha hnull
  have hz : ν (f '' (⋃ i, T i)ᶜ) = 0 := by
    apply hac
    exact le_antisymm ((hf.hausdorffMeasure_image_le (Nat.cast_nonneg m) _).trans
      (by rw [ht,mul_zero])) bot_le
  refine ⟨e,he,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with y hy
  rintro ⟨x,rfl⟩
  have hx : x ∈ ⋃ i, T i := by
    by_contra hnot
    exact hy ⟨x,hnot,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  refine ⟨i,?_⟩
  simpa only [(h i x hi).2.1] using he' i x

end OMA

end
open MeasureTheory Filter Metric Set OMA.S_mo_377580
open scoped Topology CompactlySupported ENNReal MeasureTheory
open Preiss
namespace OMA
theorem c1_cover {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (ν : Measure (E n)) [IsFiniteMeasure ν]
    (hd : ∀ᵐ y ∂ν, HasPositiveFiniteDensitiesAt m ν y)
    (hf : ∀ᵐ y ∂ν, ∀ τ, IsTangentMeasure ν τ y → IsFlat m τ) :
    ∃ e : ℕ → OpenPartialHomeomorph (E n) (E n),
      (∀ i, ContDiffOn ℝ 1 (e i) (e i).source ∧ ContDiffOn ℝ 1 (e i).symm (e i).target) ∧
      ∀ᵐ y ∂ν, ∃ i, y ∈ (e i).source ∧ ∀ j : Fin n, m ≤ j.val → (e i y) j = 0 := by
  by_cases hz : ν = 0
  · subst ν
    exact ⟨fun _ => OpenPartialHomeomorph.refl _,fun _ => ⟨contDiffOn_id,contDiffOn_id⟩,by simp⟩
  have g : ν ≪ μH[(m:ℝ)] ∧ ∃ T : Set {s : Set (E n) // IsLipschitzGraph m s}, T.Countable ∧
      ∀ᵐ y ∂ν, ∃ t : T, y ∈ t.val.val := by
    obtain ⟨ha,s,⟨u,⟨T,hT,hu⟩,hz⟩,hs⟩ :=
      isRectifiableMeasure_of_ae_density_bounds_and_flat_tangents hm hmn ν hd hf
    refine ⟨ha,T,hT,?_⟩
    have h₁ : ∀ᵐ y ∂ν, y ∈ s := hs
    filter_upwards [h₁,measure_eq_zero_iff_ae_notMem.mp (ha hz)] with y hy hy'
    have hyu : y ∈ u := by
      by_contra h
      exact hy' ⟨hy,h⟩
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp (hu hyu)
    exact ⟨⟨t,ht⟩,h⟩
  obtain ⟨hac,T,hT,hcov⟩ := g
  choose e he hc using fun t : T => OMA.graph_charts hmn ν hac t.val.val t.val.property
  haveI : Countable T := hT.to_subtype
  haveI : (ae ν).NeBot := ae_neBot.mpr hz
  obtain ⟨_,t,_⟩ := hcov.exists
  haveI : Nonempty T := ⟨t⟩
  obtain ⟨b,hb⟩ := exists_surjective_nat (T × ℕ)
  refine ⟨fun i => e (b i).1 (b i).2,fun _ => he _ _,?_⟩
  filter_upwards [hcov,ae_all_iff.mpr hc] with y hy hy'
  obtain ⟨u,hu⟩ := hy
  obtain ⟨i,hi⟩ := hy' u hu
  obtain ⟨k,hk⟩ := hb (u,i)
  exact ⟨k,by rw [hk]; exact hi⟩
end OMA

theorem OMA.solution : OMA.R_mo_377580_R1.H4 := by
  intro n m hm hmn
  exact @OMA.c1_cover n m hm hmn
