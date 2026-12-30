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
omit [TopologicalSpace X] [BorelSpace X] in
theorem measurableSet_caratheodory_toOuterMeasure {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet[μ.toOuterMeasure.caratheodory] s := by
  rw [OuterMeasure.isCaratheodory_iff_le]
  intro t
  simp only [Measure.toOuterMeasure_apply]
  exact (measure_inter_add_sdiff t hs).le
omit [TopologicalSpace X] [BorelSpace X] in
theorem measurableSpace_le_caratheodory :
    ‹MeasurableSpace X› ≤ (μ.toOuterMeasure).caratheodory := fun _ hs =>
  measurableSet_caratheodory_toOuterMeasure hs
theorem borel_le_caratheodory :
    borel X ≤ (μ.toOuterMeasure).caratheodory := by
  rw [← BorelSpace.measurable_eq (α := X)]
  exact measurableSpace_le_caratheodory
theorem exists_borel_superset_measure_eq (E : Set X) :
    ∃ F : Set X, MeasurableSet[borel X] F ∧ E ⊆ F ∧ μ F = μ E := by
  obtain ⟨F, hEF, hF, hmeas⟩ := exists_measurable_superset μ E
  refine ⟨F, ?_, hEF, hmeas⟩
  rwa [← BorelSpace.measurable_eq (α := X)]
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
private theorem boundedContinuitySets_imp_compactOpenBounds
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : ν.Regular)
    (h : Measure.WeaklyConvergesOnBoundedContinuitySets μ ν) :
    Measure.WeaklyConvergesByCompactOpenBounds μ ν := by
  let _ : ν.Regular := hν
  constructor
  · intro K hK
    rw [K.measure_eq_iInf_isOpen ν]
    simp only [le_iInf_iff]
    intro U hKU hU
    obtain ⟨B, hKB, hBU, hB_open, hB_bounded, hB_frontier⟩ :=
      exists_bounded_open_null_frontier_between ν hν hK hU hKU
    have htendsto := h B hB_bounded hB_open.measurableSet hB_frontier
    calc
      atTop.limsup (fun k ↦ μ k K) ≤ atTop.limsup (fun k ↦ μ k B) := by
        apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
        exact .of_forall fun k ↦ measure_mono hKB
      _ = ν B := htendsto.limsup_eq
      _ ≤ ν U := measure_mono hBU
  · intro U hU
    rw [hU.measure_eq_iSup_isCompact ν]
    simp only [iSup_le_iff]
    intro K hKU hK
    obtain ⟨B, hKB, hBU, hB_open, hB_bounded, hB_frontier⟩ :=
      exists_bounded_open_null_frontier_between ν hν hK hU hKU
    have htendsto := h B hB_bounded hB_open.measurableSet hB_frontier
    calc
      ν K ≤ ν B := measure_mono hKB
      _ = atTop.liminf (fun k ↦ μ k B) := htendsto.liminf_eq.symm
      _ ≤ atTop.liminf (fun k ↦ μ k U) := by
        apply liminf_le_liminf _ (by isBoundedDefault) (by isBoundedDefault)
        exact .of_forall fun k ↦ measure_mono hBU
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
theorem Measure.weaklyConvergesByCompactOpenBounds_iff_boundedContinuitySets
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : ν.Regular) :
    Measure.WeaklyConvergesByCompactOpenBounds μ ν ↔
      Measure.WeaklyConvergesOnBoundedContinuitySets μ ν :=
  ⟨compactOpenBounds_imp_boundedContinuitySets μ ν,
    boundedContinuitySets_imp_compactOpenBounds μ ν hν⟩
theorem Measure.weaklyConverges_iff_boundedContinuitySets
    {n : ℕ} (μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)))
    (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ k, (μ k).Regular) (hν : ν.Regular) :
    Measure.WeaklyConverges μ ν ↔
      Measure.WeaklyConvergesOnBoundedContinuitySets μ ν := by
  constructor
  · exact compactOpenBounds_imp_boundedContinuitySets μ ν ∘
      weaklyConverges_imp_compactOpenBounds μ ν hμ hν
  · exact compactOpenBounds_imp_weaklyConverges μ ν hμ hν ∘
      boundedContinuitySets_imp_compactOpenBounds μ ν hν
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
class HasDensity (μ : OuterMeasure X) (s : ℝ) (x : X) : Prop where
  exists_tendsto : ∃ y, Tendsto (dimensional_density_ratio μ s x) (𝓝[>] 0) (𝓝 y)
noncomputable def dimensional_density
    (μ : OuterMeasure X) (s : ℝ) (x : X) : ℝ≥0∞ :=
  sInf {y | Tendsto (dimensional_density_ratio μ s x) (𝓝[>] 0) (𝓝 y)}
lemma lower_le_upper_density (s : ℝ) (x : X) :
    dimensional_lower_density μ s x ≤ dimensional_upper_density μ s x :=
  Filter.liminf_le_limsup
    (⟨⊤, by simp⟩)
    (⟨0, Filter.eventually_map.2 <| Filter.eventually_of_mem self_mem_nhdsWithin
      fun _ _ => bot_le⟩)
lemma lower_density_nonneg (s : ℝ) (x : X) :
    0 ≤ dimensional_lower_density μ s x :=
  bot_le
lemma upper_density_nonneg (s : ℝ) (x : X) :
    0 ≤ dimensional_upper_density μ s x :=
  bot_le
lemma density_exists_of_lower_eq_upper (s : ℝ) (x : X)
    (h : dimensional_lower_density μ s x = dimensional_upper_density μ s x) :
    HasDensity μ s x :=
  ⟨_, tendsto_of_liminf_eq_limsup rfl h.symm⟩
lemma upper_density_ge_of_lower_density_ge (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : α ≤ dimensional_lower_density μ s x) :
    α ≤ dimensional_upper_density μ s x :=
  h.trans (lower_le_upper_density s x)
lemma lower_density_le_of_upper_density_le (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : dimensional_upper_density μ s x ≤ α) :
    dimensional_lower_density μ s x ≤ α :=
  (lower_le_upper_density s x).trans h
lemma eventually_gt_of_lower_density_gt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : α < dimensional_lower_density μ s x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), α < dimensional_density_ratio μ s x r :=
  Filter.eventually_lt_of_lt_liminf h
lemma eventually_lt_of_upper_density_lt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : dimensional_upper_density μ s x < α) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), dimensional_density_ratio μ s x r < α :=
  Filter.eventually_lt_of_limsup_lt h
lemma frequently_lt_of_lower_density_lt (s : ℝ) (x : X) (α : ℝ≥0∞)
    (h : dimensional_lower_density μ s x < α) :
    ∃ᶠ r in 𝓝[>] (0 : ℝ), dimensional_density_ratio μ s x r < α :=
  Filter.frequently_lt_of_liminf_lt ⟨⊤, fun _ _ => le_top⟩ h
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
lemma Measure.WeaklyConverges.smul_of_tendsto_one
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : Measure.WeaklyConverges μ ν) {e : ℕ → ℝ≥0∞}
    (he1 : Tendsto (fun i ↦ (e i).toReal) atTop (𝓝 1)) :
    Measure.WeaklyConverges (fun i ↦ e i • μ i) ν := by
  intro f
  have hint : ∀ i, ∫ x, f x ∂(e i • μ i) = (e i).toReal * ∫ x, f x ∂(μ i) := by
    intro i
    rw [integral_smul_measure, smul_eq_mul]
  simp only [hint]
  simpa using he1.mul (h f)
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
lemma exists_strictMono_strictAnti_subseq {r : ℕ → ℝ} (hpos : ∀ i, 0 < r i)
    (hr : Tendsto r atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun j ↦ r (φ j)) := by
  have hstep : ∀ m : ℕ, ∃ k, m < k ∧ r k < r m := by
    intro m
    have h1 : ∀ᶠ k in atTop, r k < r m := hr.eventually_lt_const (hpos m)
    have h2 : ∀ᶠ k in atTop, m < k := eventually_gt_atTop m
    exact (h2.and h1).exists
  choose next hnext1 hnext2 using hstep
  refine ⟨fun j ↦ Nat.rec 0 (fun _ m ↦ next m) j, strictMono_nat_of_lt_succ (fun j ↦ ?_),
    strictAnti_nat_of_succ_lt (fun j ↦ ?_)⟩
  · exact hnext1 _
  · exact hnext2 _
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

-- FormalizingGMT.TangentMeasures.Doubling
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
lemma limsup_normalizing_le {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ.Regular) (hν : ν.Regular) {a : EuclideanSpace ℝ (Fin n)} {r : ℕ → ℝ}
    {c : ℕ → ℝ≥0∞} (hr : ∀ i, 0 < r i) (hc : ∀ i, c i ≠ ∞)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ c i • μ.map (blowUpMap a (r i))) ν) :
    limsup (fun i ↦ c i * μ (closedBall a (r i))) atTop ≤ ν (closedBall 0 1) := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν
    (fun i ↦ regular_smul_map_blowUp hμ a (hr i).ne' (hc i)) hν).mp hconv
  have h1 := hb.1 (closedBall 0 1) (isCompact_closedBall _ _)
  have heq : ∀ i, (c i • μ.map (blowUpMap a (r i))) (closedBall 0 1)
      = c i * μ (closedBall a (r i)) := by
    intro i
    rw [Measure.smul_apply, smul_eq_mul, map_blowUp_apply_closedBall μ a (hr i), mul_one]
  simpa only [heq] using h1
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
theorem exists_normalized_blowUp_weaklyConverges_of_isTangentMeasure {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) (hμ : μ.Regular)
    (a : EuclideanSpace ℝ (Fin n)) (ha : a ∈ μ.support)
    (hdoub : limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞)
    (htan : IsTangentMeasure μ ν a) :
    ∃ (r : ℕ → ℝ) (c : ℝ≥0∞),
      (∀ i, 0 < r i) ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ 0 < c ∧ c ≠ ∞ ∧
        Measure.WeaklyConverges
          (fun i ↦ c • (μ (ball a (r i)))⁻¹ • μ.map (blowUpMap a (r i))) ν := by
  obtain ⟨hν, hν0, r, c, hr, hcpos, hcfin, hr0, hconv⟩ := htan
  set T : ℕ → ℝ≥0∞ := fun i ↦ c i * μ (ball a (r i))
  obtain ⟨δ, hδ, hδev⟩ := exists_le_normalizing hμ hν ha hdoub hr hcfin hr0 hν0 hconv
  have hMfin : ν (closedBall 0 1) ≠ ∞ := (regular_measure_closedBall_lt_top hν 0 1).ne
  have hlimsupT : limsup T atTop ≤ ν (closedBall 0 1) := by
    refine le_trans (limsup_le_limsup (.of_forall fun i ↦ ?_))
      (limsup_normalizing_le hμ hν hr hcfin hconv)
    change c i * μ (ball a (r i)) ≤ c i * μ (closedBall a (r i))
    gcongr
    exact ball_subset_closedBall
  have hMev : ∀ᶠ i in atTop, T i < ν (closedBall 0 1) + 1 :=
    eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hlimsupT (ENNReal.lt_add_right hMfin one_ne_zero))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hδev.and hMev)
  obtain ⟨t, -, φ, hφ, htend⟩ :=
    (isCompact_univ (X := ℝ≥0∞)).tendsto_subseq (x := fun j ↦ T (j + N)) (fun j ↦ mem_univ _)
  have hidx : Tendsto (fun j ↦ φ j + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, hanti⟩ :=
    exists_strictMono_strictAnti_subseq (r := fun j ↦ r (φ j + N)) (fun j ↦ hr _)
      (hr0.comp hidx)
  set χ : ℕ → ℕ := fun j ↦ φ (ψ j) + N
  have hχ : Tendsto χ atTop atTop := hidx.comp hψ.tendsto_atTop
  have hTχ : Tendsto (fun j ↦ T (χ j)) atTop (𝓝 t) := htend.comp hψ.tendsto_atTop
  have hNle : ∀ j, N ≤ χ j := fun j ↦ Nat.le_add_left N _
  have hδt : δ ≤ t := ge_of_tendsto' hTχ (fun j ↦ (hN _ (hNle j)).1)
  have ht0 : 0 < t := lt_of_lt_of_le hδ hδt
  have httop : t ≠ ∞ := by
    have hle : t ≤ ν (closedBall 0 1) + 1 := le_of_tendsto' hTχ (fun j ↦ (hN _ (hNle j)).2.le)
    exact ne_top_of_le_ne_top (by simp [ENNReal.add_eq_top, hMfin]) hle
  have hTpos : ∀ j, T (χ j) ≠ 0 := fun j ↦ (lt_of_lt_of_le hδ (hN _ (hNle j)).1).ne'
  have he_top : ∀ j, t / T (χ j) ≠ ∞ := fun j ↦ (ENNReal.div_lt_top httop (hTpos j)).ne
  have hsmul_eq : ∀ j,
      t • (μ (ball a (r (χ j))))⁻¹ • μ.map (blowUpMap a (r (χ j)))
        = (t / T (χ j)) • (c (χ j) • μ.map (blowUpMap a (r (χ j)))) := by
    intro j
    have hc0 : c (χ j) ≠ 0 := (hcpos _).ne'
    have hctop : c (χ j) ≠ ∞ := hcfin _
    have hscalar : t / T (χ j) * c (χ j) = t * (μ (ball a (r (χ j))))⁻¹ := by
      have hTval : T (χ j) = c (χ j) * μ (ball a (r (χ j))) := rfl
      rw [hTval]
      calc t / (c (χ j) * μ (ball a (r (χ j)))) * c (χ j)
          = t * ((c (χ j) * μ (ball a (r (χ j))))⁻¹ * c (χ j)) := by
            rw [div_eq_mul_inv, mul_assoc]
        _ = t * ((c (χ j))⁻¹ * (μ (ball a (r (χ j))))⁻¹ * c (χ j)) := by
            rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
        _ = t * ((μ (ball a (r (χ j))))⁻¹ * ((c (χ j))⁻¹ * c (χ j))) := by ring
        _ = t * (μ (ball a (r (χ j))))⁻¹ := by
            rw [ENNReal.inv_mul_cancel hc0 hctop, mul_one]
    rw [smul_smul, smul_smul, hscalar]
  refine ⟨fun j ↦ r (χ j), t, fun j ↦ hr _, hanti, hr0.comp hχ, ht0, httop, ?_⟩
  have hsub : Measure.WeaklyConverges
      (fun j ↦ c (χ j) • μ.map (blowUpMap a (r (χ j)))) ν := hconv.comp hχ
  have htoReal : Tendsto (fun j ↦ (T (χ j)).toReal) atTop (𝓝 t.toReal) :=
    (ENNReal.tendsto_toReal httop).comp hTχ
  have htr : t.toReal ≠ 0 := by
    simp [ENNReal.toReal_eq_zero_iff, ht0.ne', httop]
  have hetend : Tendsto (fun j ↦ (t / T (χ j)).toReal) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun j ↦ t.toReal / (T (χ j)).toReal) atTop (𝓝 (t.toReal / t.toReal)) :=
      tendsto_const_nhds.div htoReal htr
    rw [div_self htr] at hdiv
    simpa only [ENNReal.toReal_div] using hdiv
  exact Measure.WeaklyConverges.congr_seq hsmul_eq
    (hsub.smul_of_tendsto_one hetend)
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
def upperBallSDensity {n : ℕ} (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  limsup (fun δ : ℝ ↦ ⨆ (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (_ : 0 < ρ) (_ : 2 * ρ < δ)
      (_ : z ∈ closedBall y ρ), μ (closedBall y ρ) / ENNReal.ofReal ((2 * ρ) ^ s))
    (𝓝[>] (0 : ℝ))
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
theorem exists_hole_of_ball_bounds {s p q r₀ : ℝ} (hsn : s < n) (hp : 0 < p) (hq : 0 < q)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {F : Set (EuclideanSpace ℝ (Fin n))}
    (hupper : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ)) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ x ∈ F, ∀ δ : ℝ, 0 < δ → δ < r₀ / 2 →
      ∃ z, dist z x ≤ δ ∧ κ * δ < infDist z F := by
  have hexp : (0 : ℝ) < (n : ℝ) - s := by linarith
  set C : ℝ := (3 : ℝ) ^ (n : ℕ) * q * (2 : ℝ) ^ s with hC
  have hCpos : 0 < C := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (n : ℕ) := by positivity
    rw [hC]; positivity
  set κ₀ : ℝ := (p / (2 * C)) ^ (1 / ((n : ℝ) - s)) with hκ₀
  have hpC : 0 < p / (2 * C) := by positivity
  have hκ₀pos : 0 < κ₀ := Real.rpow_pos_of_pos hpC _
  set κ : ℝ := min (1 / 3) κ₀ with hκdef
  have hκpos : 0 < κ := lt_min (by norm_num) hκ₀pos
  have hκ3 : κ ≤ 1 / 3 := min_le_left _ _
  have hκ1 : κ < 1 := lt_of_le_of_lt hκ3 (by norm_num)
  have hkey : C * κ ^ ((n : ℝ) - s) < p := by
    have h0 : κ₀ ^ ((n : ℝ) - s) = p / (2 * C) := by
      rw [hκ₀, ← Real.rpow_mul hpC.le, one_div, inv_mul_cancel₀ hexp.ne', Real.rpow_one]
    have h1 : κ ^ ((n : ℝ) - s) ≤ κ₀ ^ ((n : ℝ) - s) :=
      Real.rpow_le_rpow hκpos.le (min_le_right _ _) hexp.le
    calc C * κ ^ ((n : ℝ) - s) ≤ C * (p / (2 * C)) := by rw [← h0]; gcongr
      _ = p / 2 := by field_simp
      _ < p := by linarith
  refine ⟨κ, hκpos, hκ1, ?_⟩
  intro x hxF δ hδ hδr
  by_contra hcon
  push Not at hcon
  let _ : μ.Regular := hμ
  have hr₀ : 0 < r₀ := by linarith
  have hκδ : 0 < κ * δ := by positivity
  have hκδr : κ * δ < r₀ := by nlinarith
  have hz : ∀ z ∈ closedBall x δ,
      ENNReal.ofReal (p * (κ * δ) ^ s) ≤ μ (closedBall z (3 * (κ * δ))) := by
    intro z hzmem
    have h1 : infDist z F ≤ κ * δ := hcon z (mem_closedBall.mp hzmem)
    have h2 : infDist z F < 2 * (κ * δ) := lt_of_le_of_lt h1 (by linarith)
    obtain ⟨y, hyF, hdy⟩ := (Metric.infDist_lt_iff ⟨x, hxF⟩).mp h2
    have hsub : closedBall y (κ * δ) ⊆ closedBall z (3 * (κ * δ)) := by
      intro w hw
      have h3 : dist w y ≤ κ * δ := mem_closedBall.mp hw
      have h4 : dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
      rw [mem_closedBall]
      rw [dist_comm y z] at h4
      linarith
    calc ENNReal.ofReal (p * (κ * δ) ^ s) ≤ μ (closedBall y (κ * δ)) :=
          hlower y hyF _ hκδ hκδr
      _ = μ (closedBall y (κ * δ)) := rfl
      _ ≤ μ (closedBall z (3 * (κ * δ))) := measure_mono hsub
  set V : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hVtop : V ≠ ∞ := measure_ball_lt_top.ne
  have hvol : volume (closedBall x δ) = ENNReal.ofReal (δ ^ (n : ℕ)) * V := by
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    have h := Measure.addHaar_closedBall
      (volume : Measure (EuclideanSpace ℝ (Fin n))) x hδ.le
    rw [hfr] at h
    simpa [hV] using h
  have hint1 : ENNReal.ofReal (p * (κ * δ) ^ s) * volume (closedBall x δ)
      ≤ ∫⁻ z in closedBall x δ, μ (closedBall z (3 * (κ * δ))) ∂volume := by
    calc ENNReal.ofReal (p * (κ * δ) ^ s) * volume (closedBall x δ)
        = ∫⁻ _ in closedBall x δ, ENNReal.ofReal (p * (κ * δ) ^ s) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' measurableSet_closedBall hz
  have hint2 := MattilaSupportGrowth.lintegral_measure_closedBall_le μ x δ
    (show (0 : ℝ) < 3 * (κ * δ) by positivity)
  have hball2 : μ (closedBall x (δ + 3 * (κ * δ))) ≤ ENNReal.ofReal (q * (2 * δ) ^ s) := by
    calc μ (closedBall x (δ + 3 * (κ * δ))) ≤ μ (closedBall x (2 * δ)) := by
          refine measure_mono (closedBall_subset_closedBall ?_)
          nlinarith
      _ = μ (closedBall x (2 * δ)) := rfl
      _ ≤ ENNReal.ofReal (q * (2 * δ) ^ s) := hupper x hxF _ (by linarith) (by linarith)
  have hchain : ENNReal.ofReal (p * (κ * δ) ^ s) * (ENNReal.ofReal (δ ^ (n : ℕ)) * V)
      ≤ ENNReal.ofReal ((3 * (κ * δ)) ^ (n : ℕ)) * V * ENNReal.ofReal (q * (2 * δ) ^ s) := by
    rw [← hvol]
    exact hint1.trans (hint2.trans (by gcongr))
  have hreal : p * (κ * δ) ^ s * δ ^ (n : ℕ)
      ≤ (3 * (κ * δ)) ^ (n : ℕ) * (q * (2 * δ) ^ s) := by
    have hA : (0 : ℝ) ≤ p * (κ * δ) ^ s * δ ^ (n : ℕ) := by positivity
    have hB : (0 : ℝ) ≤ (3 * (κ * δ)) ^ (n : ℕ) * (q * (2 * δ) ^ s) := by positivity
    have h1 : ENNReal.ofReal (p * (κ * δ) ^ s * δ ^ (n : ℕ)) * V
        ≤ ENNReal.ofReal ((3 * (κ * δ)) ^ (n : ℕ) * (q * (2 * δ) ^ s)) * V := by
      calc ENNReal.ofReal (p * (κ * δ) ^ s * δ ^ (n : ℕ)) * V
          = ENNReal.ofReal (p * (κ * δ) ^ s) * (ENNReal.ofReal (δ ^ (n : ℕ)) * V) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ p * (κ * δ) ^ s)]; ring
        _ ≤ ENNReal.ofReal ((3 * (κ * δ)) ^ (n : ℕ)) * V * ENNReal.ofReal (q * (2 * δ) ^ s) :=
            hchain
        _ = ENNReal.ofReal ((3 * (κ * δ)) ^ (n : ℕ) * (q * (2 * δ) ^ s)) * V := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (3 * (κ * δ)) ^ (n : ℕ))]; ring
    have h2 := (ENNReal.mul_le_mul_iff_left hV0 hVtop).mp h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h2
  have hpow : (κ * δ) ^ s = κ ^ s * δ ^ s := Real.mul_rpow hκpos.le hδ.le
  have hpow2 : (2 * δ) ^ s = (2 : ℝ) ^ s * δ ^ s :=
    Real.mul_rpow (by norm_num) hδ.le
  have hpow3 : (3 * (κ * δ)) ^ (n : ℕ) = (3 : ℝ) ^ (n : ℕ) * κ ^ (n : ℕ) * δ ^ (n : ℕ) := by
    ring
  rw [hpow, hpow2, hpow3] at hreal
  have hδs : (0 : ℝ) < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hδn : (0 : ℝ) < δ ^ (n : ℕ) := by positivity
  have hcancel : p * κ ^ s ≤ C * κ ^ (n : ℕ) := by
    have hpos : (0 : ℝ) < δ ^ s * δ ^ (n : ℕ) := by positivity
    rw [hC]
    refine le_of_mul_le_mul_right ?_ hpos
    calc (p * κ ^ s) * (δ ^ s * δ ^ (n : ℕ)) = p * (κ ^ s * δ ^ s) * δ ^ (n : ℕ) := by ring
      _ ≤ (3 : ℝ) ^ (n : ℕ) * κ ^ (n : ℕ) * δ ^ (n : ℕ) * (q * ((2 : ℝ) ^ s * δ ^ s)) := hreal
      _ = ((3 : ℝ) ^ (n : ℕ) * q * (2 : ℝ) ^ s * κ ^ (n : ℕ)) * (δ ^ s * δ ^ (n : ℕ)) := by ring
  have hsplit : κ ^ (n : ℕ) = κ ^ ((n : ℝ) - s) * κ ^ s := by
    rw [← Real.rpow_natCast κ n, ← Real.rpow_add hκpos]
    ring_nf
  have hκs : (0 : ℝ) < κ ^ s := Real.rpow_pos_of_pos hκpos s
  rw [hsplit, ← mul_assoc] at hcancel
  have hlt : C * κ ^ ((n : ℝ) - s) * κ ^ s < p * κ ^ s := mul_lt_mul_of_pos_right hkey hκs
  linarith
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
lemma tangent_exists_nearby_point_of_density
    (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r₀) (haB : a ∈ B)
    (hupper : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ))
    (hdens : ∀ γ : ℝ≥0∞, 0 < γ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ B) ≤ γ * μ (closedBall a ρ))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Measure.support ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ y ∈ B, dist y (a + rs i • x) < rs i * ε := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  set R : ℝ := ‖x‖ + ε with hR
  have hRpos : 0 < R := by positivity
  have hνpos : 0 < ν (ball x ε) := measure_ball_pos_of_mem_support hx hε
  have hmin_pos : 0 < min (ν (ball x ε)) 1 := lt_min hνpos one_pos
  have hmin_ne_top : min (ν (ball x ε)) 1 ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set β : ℝ≥0∞ := min (ν (ball x ε)) 1 / 2 with hβ
  have hβpos : 0 < β := ENNReal.half_pos hmin_pos.ne'
  have hβlt : β < ν (ball x ε) :=
    lt_of_lt_of_le (ENNReal.half_lt_self hmin_pos.ne' hmin_ne_top) (min_le_left _ _)
  have hev1 : ∀ᶠ i in atTop,
      β < (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x ε) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hβlt (hb.2 (ball x ε) isOpen_ball))
  set M : ℝ≥0∞ := ν (closedBall 0 1) + 1 with hM
  have hνcb : ν (closedBall 0 1) ≠ ∞ := (regular_measure_closedBall_lt_top hν 0 1).ne
  have hMtop : M ≠ ∞ := by simp [hM, ENNReal.add_eq_top, hνcb]
  have hev2 : ∀ᶠ i in atTop, cs i * μ (closedBall a (rs i)) < M := by
    have hlimsup := hb.1 (closedBall 0 1) (isCompact_closedBall _ _)
    have h := eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hlimsup (ENNReal.lt_add_right hνcb one_ne_zero))
    filter_upwards [h] with i hi
    rwa [blowUp_smul_apply_closedBall μ a 0 (hrpos i) (cs i) 1, smul_zero, add_zero,
      mul_one] at hi
  set K : ℝ≥0∞ := ENNReal.ofReal (q * R ^ s) / ENNReal.ofReal p with hK
  have hpne : ENNReal.ofReal p ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hKtop : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hpne
  have hKMtop : K * M ≠ ∞ := ENNReal.mul_ne_top hKtop hMtop
  set γ : ℝ≥0∞ := β / (K * M) with hγ
  have hγpos : 0 < γ := ENNReal.div_pos_iff.2 ⟨hβpos.ne', hKMtop⟩
  have htendR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using hr0.mul_const R
    · exact Eventually.of_forall fun i ↦ mul_pos (hrpos i) hRpos
  have hev3 : ∀ᶠ i in atTop,
      μ (closedBall a (rs i * R) \ B) ≤ γ * μ (closedBall a (rs i * R)) :=
    htendR.eventually (hdens γ hγpos)
  have hev4 : ∀ᶠ i in atTop, rs i * R < r₀ := by
    have h0 : Tendsto (fun i ↦ rs i * R) atTop (𝓝 0) := by simpa using hr0.mul_const R
    exact h0.eventually_lt_const hr₀
  have hev5 : ∀ᶠ i in atTop, rs i < r₀ := hr0.eventually_lt_const hr₀
  filter_upwards [hev1, hev2, hev3, hev4, hev5] with i h1 h2 h3 h4 h5
  by_contra hcon
  push Not at hcon
  have hsub : ball (a + rs i • x) (rs i * ε) ⊆ closedBall a (rs i * R) \ B := by
    intro z hz
    rw [mem_ball] at hz
    have hdist : dist (a + rs i • x) a = rs i * ‖x‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hrpos i)]
    constructor
    · rw [mem_closedBall]
      calc dist z a ≤ dist z (a + rs i • x) + dist (a + rs i • x) a := dist_triangle _ _ _
        _ ≤ rs i * ε + rs i * ‖x‖ := by rw [hdist]; gcongr
        _ = rs i * R := by rw [hR]; ring
    · intro hzB
      exact absurd hz (not_lt.2 (hcon z hzB))
  have hKineq : μ (closedBall a (rs i * R)) ≤ K * μ (closedBall a (rs i)) := by
    have hup : μ (closedBall a (rs i * R))
        ≤ ENNReal.ofReal (q * R ^ s) * ENNReal.ofReal (rs i ^ s) := by
      rw [← ofReal_mul_rpow_mul hq.le hRpos.le (hrpos i).le]
      exact hupper a haB _ (mul_pos (hrpos i) hRpos) h4
    have hlo : ENNReal.ofReal p * ENNReal.ofReal (rs i ^ s) ≤ μ (closedBall a (rs i)) := by
      rw [← ENNReal.ofReal_mul hp.le]
      exact hlower a haB _ (hrpos i) h5
    calc μ (closedBall a (rs i * R))
        ≤ ENNReal.ofReal (q * R ^ s) * ENNReal.ofReal (rs i ^ s) := hup
      _ = K * (ENNReal.ofReal p * ENNReal.ofReal (rs i ^ s)) := by
          rw [hK, ← mul_assoc, ENNReal.div_mul_cancel hpne ENNReal.ofReal_ne_top]
      _ ≤ K * μ (closedBall a (rs i)) := by gcongr
  have hchain : β < β := by
    calc β < (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x ε) := h1
      _ = cs i * μ (ball (a + rs i • x) (rs i * ε)) :=
          blowUp_smul_apply_ball μ a x (hrpos i) (cs i) ε
      _ ≤ cs i * (γ * (K * μ (closedBall a (rs i)))) := by
          gcongr
          calc μ (ball (a + rs i • x) (rs i * ε))
              ≤ μ (closedBall a (rs i * R) \ B) := measure_mono hsub
            _ ≤ γ * μ (closedBall a (rs i * R)) := h3
            _ ≤ γ * (K * μ (closedBall a (rs i))) := by gcongr
      _ = γ * K * (cs i * μ (closedBall a (rs i))) := by ring
      _ ≤ γ * K * M := by gcongr
      _ = γ * (K * M) := by ring
      _ ≤ β := ENNReal.mul_le_of_le_div le_rfl
  exact absurd hchain (lt_irrefl _)
lemma tangent_smul_measure_le_of_disjoint
    (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r₀) (haB : a ∈ B)
    (hupper : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ))
    (hdens : ∀ γ : ℝ≥0∞, 0 < γ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ B) ≤ γ * μ (closedBall a ρ))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    {R : ℝ} (hR : 0 < R) {β : ℝ≥0∞} (hβ : 0 < β) :
    ∀ᶠ i in atTop, ∀ S : Set (EuclideanSpace ℝ (Fin n)),
      S ⊆ closedBall a (rs i * R) → Disjoint S B → cs i * μ S ≤ β := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  set M : ℝ≥0∞ := ν (closedBall 0 1) + 1 with hM
  have hνcb : ν (closedBall 0 1) ≠ ∞ := (regular_measure_closedBall_lt_top hν 0 1).ne
  have hMtop : M ≠ ∞ := by simp [hM, ENNReal.add_eq_top, hνcb]
  have hev2 : ∀ᶠ i in atTop, cs i * μ (closedBall a (rs i)) < M := by
    have hlimsup := hb.1 (closedBall 0 1) (isCompact_closedBall _ _)
    have h := eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hlimsup (ENNReal.lt_add_right hνcb one_ne_zero))
    filter_upwards [h] with i hi
    rwa [blowUp_smul_apply_closedBall μ a 0 (hrpos i) (cs i) 1, smul_zero, add_zero,
      mul_one] at hi
  set K : ℝ≥0∞ := ENNReal.ofReal (q * R ^ s) / ENNReal.ofReal p with hK
  have hpne : ENNReal.ofReal p ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hKtop : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top hpne
  have hKMtop : K * M ≠ ∞ := ENNReal.mul_ne_top hKtop hMtop
  set γ : ℝ≥0∞ := β / (K * M) with hγ
  have hγpos : 0 < γ := ENNReal.div_pos_iff.2 ⟨hβ.ne', hKMtop⟩
  have htendR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using hr0.mul_const R,
      Eventually.of_forall fun i ↦ mul_pos (hrpos i) hR⟩
  have hev3 : ∀ᶠ i in atTop,
      μ (closedBall a (rs i * R) \ B) ≤ γ * μ (closedBall a (rs i * R)) :=
    htendR.eventually (hdens γ hγpos)
  have hev4 : ∀ᶠ i in atTop, rs i * R < r₀ := by
    have h0 : Tendsto (fun i ↦ rs i * R) atTop (𝓝 0) := by simpa using hr0.mul_const R
    exact h0.eventually_lt_const hr₀
  have hev5 : ∀ᶠ i in atTop, rs i < r₀ := hr0.eventually_lt_const hr₀
  filter_upwards [hev2, hev3, hev4, hev5] with i h2 h3 h4 h5 S hSsub hSdisj
  have hKineq : μ (closedBall a (rs i * R)) ≤ K * μ (closedBall a (rs i)) := by
    have hup : μ (closedBall a (rs i * R))
        ≤ ENNReal.ofReal (q * R ^ s) * ENNReal.ofReal (rs i ^ s) := by
      rw [← ofReal_mul_rpow_mul hq.le hR.le (hrpos i).le]
      exact hupper a haB _ (mul_pos (hrpos i) hR) h4
    have hlo : ENNReal.ofReal p * ENNReal.ofReal (rs i ^ s) ≤ μ (closedBall a (rs i)) := by
      rw [← ENNReal.ofReal_mul hp.le]
      exact hlower a haB _ (hrpos i) h5
    calc μ (closedBall a (rs i * R))
        ≤ ENNReal.ofReal (q * R ^ s) * ENNReal.ofReal (rs i ^ s) := hup
      _ = K * (ENNReal.ofReal p * ENNReal.ofReal (rs i ^ s)) := by
          rw [hK, ← mul_assoc, ENNReal.div_mul_cancel hpne ENNReal.ofReal_ne_top]
      _ ≤ K * μ (closedBall a (rs i)) := by gcongr
  calc cs i * μ S ≤ cs i * (γ * (K * μ (closedBall a (rs i)))) := by
        gcongr
        calc μ S ≤ μ (closedBall a (rs i * R) \ B) :=
              measure_mono (subset_sdiff.2 ⟨hSsub, hSdisj⟩)
          _ ≤ γ * μ (closedBall a (rs i * R)) := h3
          _ ≤ γ * (K * μ (closedBall a (rs i))) := by gcongr
    _ = γ * K * (cs i * μ (closedBall a (rs i))) := by ring
    _ ≤ γ * K * M := by gcongr
    _ = γ * (K * M) := by ring
    _ ≤ β := ENNReal.mul_le_of_le_div le_rfl
lemma tangent_closedBall_le_of_ball_bounds {d : ℝ} {lam : ℝ≥0∞}
    (hd : 0 ≤ d) (hr₀ : 0 < r₀) {P : Set (EuclideanSpace ℝ (Fin n))}
    (hballbd : ∀ z ∈ P, ∀ (y : EuclideanSpace ℝ (Fin n)) (w : ℝ), 0 < w → w < r₀ →
      z ∈ closedBall y w → μ (closedBall y w) ≤ ENNReal.ofReal (d * w ^ s))
    (hrpos : ∀ i, 0 < rs i) (hr0 : Tendsto rs atTop (𝓝 0))
    (hlam : Tendsto (fun i ↦ cs i * ENNReal.ofReal (rs i ^ s)) atTop (𝓝 lam))
    (hlamfin : lam ≠ ∞)
    (hseq : ∀ i, Measure.Regular (cs i • Measure.map (blowUpMap a (rs i)) μ))
    (hν : Measure.Regular ν)
    (hconv : Measure.WeaklyConverges
      (fun i ↦ cs i • Measure.map (blowUpMap a (rs i)) μ) ν)
    (hsmall : ∀ β : ℝ≥0∞, 0 < β → ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ closedBall a (rs i * R) → Disjoint S P →
        cs i * μ S ≤ β)
    (x : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ν (closedBall x ρ) ≤ ENNReal.ofReal (d * ρ ^ s) * lam := by
  have hb := (Measure.weaklyConverges_iff_compactOpenBounds _ ν hseq hν).mp hconv
  have key : ∀ u : ℝ, ρ < u → ν (closedBall x ρ) ≤ ENNReal.ofReal (d * u ^ s) * lam := by
    intro u hu
    have hupos : 0 < u := hρ.trans hu
    have hRpos : 0 < ‖x‖ + u := by positivity
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hβ : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
    have hsm : ∀ᶠ i in atTop, rs i * u < r₀ := by
      have h0 : Tendsto (fun i ↦ rs i * u) atTop (𝓝 0) := by simpa using hr0.mul_const u
      exact h0.eventually_lt_const hr₀
    have h3 : ∀ᶠ i in atTop,
        (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x u)
          ≤ ENNReal.ofReal (d * u ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))
            + (ε : ℝ≥0∞) := by
      filter_upwards [hsmall (ε : ℝ≥0∞) hβ (‖x‖ + u) hRpos, hsm] with i hi hsmi
      rw [blowUp_smul_apply_ball μ a x (hrpos i) (cs i) u]
      by_cases hmeet : ∃ z ∈ P, z ∈ closedBall (a + rs i • x) (rs i * u)
      · obtain ⟨z, hzP, hz⟩ := hmeet
        have hball : μ (ball (a + rs i • x) (rs i * u))
            ≤ ENNReal.ofReal (d * (rs i * u) ^ s) :=
          le_trans (measure_mono ball_subset_closedBall)
            (hballbd z hzP _ _ (mul_pos (hrpos i) hupos) hsmi hz)
        calc cs i * μ (ball (a + rs i • x) (rs i * u))
            ≤ cs i * ENNReal.ofReal (d * (rs i * u) ^ s) := by gcongr
          _ = ENNReal.ofReal (d * u ^ s) * (cs i * ENNReal.ofReal (rs i ^ s)) := by
              rw [ofReal_mul_rpow_mul hd hupos.le (hrpos i).le]
              ring
          _ ≤ _ := le_self_add
      · push Not at hmeet
        have hdisj : Disjoint (closedBall (a + rs i • x) (rs i * u)) P := by
          rw [Set.disjoint_right]
          intro z hzP hz
          exact hmeet z hzP hz
        have hsub : closedBall (a + rs i • x) (rs i * u)
            ⊆ closedBall a (rs i * (‖x‖ + u)) := by
          intro z hz
          rw [mem_closedBall] at hz ⊢
          have hdist : dist (a + rs i • x) a = rs i * ‖x‖ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              abs_of_pos (hrpos i)]
          calc dist z a ≤ dist z (a + rs i • x) + dist (a + rs i • x) a := dist_triangle _ _ _
            _ ≤ rs i * u + rs i * ‖x‖ := by rw [hdist]; gcongr
            _ = rs i * (‖x‖ + u) := by ring
        calc cs i * μ (ball (a + rs i • x) (rs i * u))
            ≤ cs i * μ (closedBall (a + rs i • x) (rs i * u)) := by
              gcongr
              exact ball_subset_closedBall
          _ ≤ (ε : ℝ≥0∞) := hi _ hsub hdisj
          _ ≤ _ := le_add_self
    have hlim : Tendsto
        (fun i ↦ ENNReal.ofReal (d * u ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))
          + (ε : ℝ≥0∞)) atTop
        (𝓝 (ENNReal.ofReal (d * u ^ s) * lam + (ε : ℝ≥0∞))) :=
      (ENNReal.Tendsto.const_mul hlam (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds
    calc ν (closedBall x ρ) ≤ ν (ball x u) := measure_mono (closedBall_subset_ball hu)
      _ ≤ liminf (fun i ↦ (cs i • Measure.map (blowUpMap a (rs i)) μ) (ball x u))
            atTop := hb.2 (ball x u) isOpen_ball
      _ ≤ liminf (fun i ↦ ENNReal.ofReal (d * u ^ s) * (cs i * ENNReal.ofReal (rs i ^ s))
            + (ε : ℝ≥0∞)) atTop := liminf_le_liminf h3
      _ = ENNReal.ofReal (d * u ^ s) * lam + (ε : ℝ≥0∞) := hlim.liminf_eq
  have hcont : Tendsto (fun u : ℝ ↦ ENNReal.ofReal (d * u ^ s) * lam) (𝓝[>] ρ)
      (𝓝 (ENNReal.ofReal (d * ρ ^ s) * lam)) := by
    have h1 : ContinuousAt (fun u : ℝ ↦ d * u ^ s) ρ :=
      continuousAt_const.mul (Real.continuousAt_rpow_const ρ s (Or.inl hρ.ne'))
    have h2 : ContinuousAt (fun u : ℝ ↦ ENNReal.ofReal (d * u ^ s)) ρ :=
      ENNReal.continuous_ofReal.continuousAt.comp h1
    exact ENNReal.Tendsto.mul_const (h2.tendsto.mono_left nhdsWithin_le_nhds) (Or.inr hlamfin)
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall key)
end DensityPoint
theorem tangent_ball_bounds_of_density_point {s d t r₀ : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hr₀ : 0 < r₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hbounds : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) ∧
        μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    {a : EuclideanSpace ℝ (Fin n)} (haB : a ∈ B)
    (hdens : ∀ γ : ℝ≥0∞, 0 < γ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ B) ≤ γ * μ (closedBall a ρ))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (htan : IsTangentMeasure μ ν a) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal t * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ) ∧
          ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
  have hupper : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).2
  have hlower : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).1
  obtain ⟨hν, hν0, rs, cs, hrpos, hcpos, hcfin, hr0, hconv⟩ := htan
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
    tangent_scaling_lt_top hd ht hr₀ haB hlower hrpos' hr0' hlam hseq' hν hconv'
  have hlampos : 0 < lam :=
    tangent_scaling_pos hd hr₀ haB hupper hrpos' hr0' hlam hν0 hseq' hν hconv'
  refine ⟨ENNReal.ofReal d * lam, ENNReal.mul_pos (ENNReal.ofReal_pos.2 hd).ne' hlampos.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlamfin, ?_⟩
  intro x hx ρ hρ
  have hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ y ∈ B, dist y (a + rs (φ j) • x) < rs (φ j) * ε :=
    fun ε hε ↦ tangent_exists_nearby_point_of_density (mul_pos ht hd) hd hr₀ haB hupper
      hlower hdens hrpos' hr0' hseq' hν hconv' hx hε
  have hup := tangent_closedBall_le hd.le hr₀ hupper hrpos' hr0' hlam hlamfin hseq' hν hconv' hnear hρ
  have hlo := le_tangent_closedBall hd.le ht.le hr₀ hlower hrpos' hr0' hlam hlamfin hseq' hν hconv'
    hnear hρ
  constructor
  · refine le_trans (le_of_eq ?_) hlo
    rw [ENNReal.ofReal_mul (mul_nonneg ht.le hd.le), ENNReal.ofReal_mul ht.le]
    ring
  · refine le_trans hup (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hd.le]
    ring
theorem tangent_ball_bounds_of_density_point_of_ball_bounds {s d t r₀ : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hr₀ : 0 < r₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hbounds : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) ∧
        μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s))
    (hballbd : ∀ z ∈ B, ∀ (y : EuclideanSpace ℝ (Fin n)) (w : ℝ), 0 < w → w < r₀ →
      z ∈ closedBall y w → μ (closedBall y w) ≤ ENNReal.ofReal (d * w ^ s))
    {a : EuclideanSpace ℝ (Fin n)} (haB : a ∈ B)
    (hdens : ∀ γ : ℝ≥0∞, 0 < γ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ B) ≤ γ * μ (closedBall a ρ))
    (ν : Measure (EuclideanSpace ℝ (Fin n))) (htan : IsTangentMeasure μ ν a) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal t * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
        ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
  have hupper : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ s) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).2
  have hlower : ∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (t * d * ρ ^ s) ≤ μ (closedBall y ρ) :=
    fun y hy ρ h1 h2 ↦ (hbounds y hy ρ h1 h2).1
  obtain ⟨hν, hν0, rs, cs, hrpos, hcpos, hcfin, hr0, hconv⟩ := htan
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
    tangent_scaling_lt_top hd ht hr₀ haB hlower hrpos' hr0' hlam hseq' hν hconv'
  have hlampos : 0 < lam :=
    tangent_scaling_pos hd hr₀ haB hupper hrpos' hr0' hlam hν0 hseq' hν hconv'
  have hsmall : ∀ β : ℝ≥0∞, 0 < β → ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop,
      ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ closedBall a (rs (φ j) * R) →
        Disjoint S B → cs (φ j) * μ S ≤ β :=
    fun β hβ R hR ↦ tangent_smul_measure_le_of_disjoint (mul_pos ht hd) hd hr₀ haB hupper
      hlower hdens hrpos' hr0' hseq' hν hconv' hR hβ
  refine ⟨ENNReal.ofReal d * lam, ENNReal.mul_pos (ENNReal.ofReal_pos.2 hd).ne' hlampos.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlamfin, ?_, ?_⟩
  · intro x hx ρ hρ
    have hnear : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ y ∈ B, dist y (a + rs (φ j) • x) < rs (φ j) * ε :=
      fun ε hε ↦ tangent_exists_nearby_point_of_density (mul_pos ht hd) hd hr₀ haB hupper
        hlower hdens hrpos' hr0' hseq' hν hconv' hx hε
    have hlo := le_tangent_closedBall hd.le ht.le hr₀ hlower hrpos' hr0' hlam hlamfin hseq' hν hconv'
      hnear hρ
    refine le_trans (le_of_eq ?_) hlo
    rw [ENNReal.ofReal_mul (mul_nonneg ht.le hd.le), ENNReal.ofReal_mul ht.le]
    ring
  · intro x ρ hρ
    have hup := tangent_closedBall_le_of_ball_bounds hd.le hr₀ hballbd hrpos' hr0' hlam
      hlamfin hseq' hν hconv' hsmall x hρ
    refine le_trans hup (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hd.le]
    ring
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
lemma goodSet_mono_nat {s p q : ℝ} {m m' : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hm : m ≤ m') :
    goodSet s p q m μ ⊆ goodSet s p q m' μ := by
  intro z hz ρ hρ hρm
  refine hz ρ hρ (lt_of_lt_of_le hρm ?_)
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hm 1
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
lemma goodBallSet_subset {s q q' : ℝ} {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hq : q ≤ q') :
    goodBallSet s q m μ ⊆ goodBallSet s q' m μ := by
  intro z hz y w hw hwm hmem
  refine le_trans (hz y w hw hwm hmem) (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hw.le s)
lemma goodBallSet_mono_nat {s q : ℝ} {m m' : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hm : m ≤ m') :
    goodBallSet s q m μ ⊆ goodBallSet s q m' μ := by
  intro z hz y w hw hwm hmem
  refine hz y w hw (lt_of_lt_of_le hwm ?_) hmem
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hm 1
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
lemma exists_goodBallSet_mem {s q : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (hq : 0 < q)
    (hball : upperBallSDensity s μ a ≤ dimensional_upper_density μ.toOuterMeasure s a)
    (hqsup : dimensional_upper_density μ.toOuterMeasure s a * ENNReal.ofReal ((2 : ℝ) ^ s) <
      ENNReal.ofReal q) :
    ∃ m : ℕ, a ∈ goodBallSet s q m μ := by
  set c2 : ℝ := (2 : ℝ) ^ s with hc2
  have hc2pos : 0 < c2 := Real.rpow_pos_of_pos (by norm_num) s
  have hc2ne : ENNReal.ofReal c2 ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hc2pos
  set Q : ℝ≥0∞ := ENNReal.ofReal q / ENNReal.ofReal c2 with hQ
  have hlt : dimensional_upper_density μ.toOuterMeasure s a < Q := by
    rw [hQ, ENNReal.lt_div_iff_mul_lt (Or.inl hc2ne) (Or.inl ENNReal.ofReal_ne_top)]
    exact hqsup
  have hlimsup : upperBallSDensity s μ a < Q := lt_of_le_of_lt hball hlt
  rw [upperBallSDensity] at hlimsup
  have hev := eventually_lt_of_limsup_lt hlimsup
  obtain ⟨δ, hδQ, hδpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := Set.mem_Ioi.mp hδpos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
  refine ⟨m, fun y w hw hwm hmem ↦ ?_⟩
  have h2w : 2 * w < δ := by
    have : w < δ / 2 := lt_trans hwm hm
    linarith
  have hratio : μ (closedBall y w) / ENNReal.ofReal ((2 * w) ^ s) < Q := by
    refine lt_of_le_of_lt ?_ hδQ
    exact le_iSup_of_le y (le_iSup_of_le w (le_iSup_of_le hw
      (le_iSup_of_le h2w (le_iSup_of_le hmem le_rfl))))
  have hden_ne : ENNReal.ofReal ((2 * w) ^ s) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (by linarith) s
  have hmul := (ENNReal.div_lt_iff (Or.inl hden_ne) (Or.inl ENNReal.ofReal_ne_top)).mp hratio
  refine le_of_lt (lt_of_lt_of_le hmul (le_of_eq ?_))
  have hsplit : ENNReal.ofReal ((2 * w) ^ s)
      = ENNReal.ofReal c2 * ENNReal.ofReal (w ^ s) := by
    rw [← ENNReal.ofReal_mul hc2pos.le, Real.mul_rpow (by norm_num) hw.le]
  rw [hsplit, hQ, ← mul_assoc, ENNReal.div_mul_cancel hc2ne ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hq.le]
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
lemma exists_uniform_constant_of_tendsto {s θ₀ : ℝ} {t : ℝ≥0∞} {θ : ℕ → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : Measure.Regular ν) (hν0 : ν ≠ 0)
    (hθ₀ : 0 < θ₀) (hθlb : ∀ k, θ₀ ≤ θ k)
    (hθ : Tendsto (fun k ↦ ENNReal.ofReal (θ k)) atTop (𝓝 t))
    (h : ∀ k, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal (θ k) * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ) ∧
          ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        t * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ) ∧
          ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
  choose c hcpos hctop hc using h
  obtain ⟨R, -, hRpos⟩ := exists_ball_pos_of_ne_zero hν0
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_support_of_measure_pos hRpos
  set V := ν (closedBall x₀ 1) with hV
  have hVpos : 0 < V :=
    lt_of_lt_of_le (measure_ball_pos_of_mem_support hx₀ one_pos) (measure_mono ball_subset_closedBall)
  have hVtop : V ≠ ∞ := (regular_measure_closedBall_lt_top hν x₀ 1).ne
  have hθ₀ne : ENNReal.ofReal θ₀ ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hθ₀
  have hVle : ∀ k, V ≤ c k := by
    intro k
    simpa using (hc k x₀ hx₀ 1 one_pos).2
  have hcub : ∀ k, ENNReal.ofReal θ₀ * c k ≤ V := by
    intro k
    have hk := (hc k x₀ hx₀ 1 one_pos).1
    simp only [Real.one_rpow, ENNReal.ofReal_one, mul_one] at hk
    exact le_trans (by gcongr; exact hθlb k) hk
  obtain ⟨cl, -, φ, hφ, hcl⟩ :=
    (isCompact_univ (X := ℝ≥0∞)).tendsto_subseq (x := c) (fun k ↦ mem_univ _)
  have hclpos : 0 < cl := lt_of_lt_of_le hVpos (ge_of_tendsto' hcl fun j ↦ hVle (φ j))
  have hcltop : cl ≠ ∞ := by
    have hlim : ENNReal.ofReal θ₀ * cl ≤ V :=
      le_of_tendsto' (ENNReal.Tendsto.const_mul hcl (Or.inr ENNReal.ofReal_ne_top)) fun j ↦ hcub (φ j)
    intro htop
    rw [htop, ENNReal.mul_top hθ₀ne] at hlim
    exact hVtop (top_le_iff.mp hlim)
  refine ⟨cl, hclpos, hcltop, fun x hx ρ hρ ↦ ⟨?_, ?_⟩⟩
  · have hmul : Tendsto (fun j ↦ ENNReal.ofReal (θ (φ j)) * c (φ j) * ENNReal.ofReal (ρ ^ s))
        atTop (𝓝 (t * cl * ENNReal.ofReal (ρ ^ s))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
      exact ENNReal.Tendsto.mul (hθ.comp hφ.tendsto_atTop) (Or.inr hcltop) hcl
        (Or.inl hclpos.ne')
    exact le_of_tendsto' hmul fun j ↦ (hc (φ j) x hx ρ hρ).1
  · have hmul : Tendsto (fun j ↦ c (φ j) * ENNReal.ofReal (ρ ^ s)) atTop
        (𝓝 (cl * ENNReal.ofReal (ρ ^ s))) :=
      ENNReal.Tendsto.mul_const hcl (Or.inr ENNReal.ofReal_ne_top)
    exact ge_of_tendsto' hmul fun j ↦ (hc (φ j) x hx ρ hρ).2
lemma exists_uniform_constant_of_tendsto_ball {s θ₀ : ℝ} {t : ℝ≥0∞} {θ : ℕ → ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : Measure.Regular ν) (hν0 : ν ≠ 0)
    (hθ₀ : 0 < θ₀) (hθlb : ∀ k, θ₀ ≤ θ k)
    (hθ : Tendsto (fun k ↦ ENNReal.ofReal (θ k)) atTop (𝓝 t))
    (h : ∀ k, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal (θ k) * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
        ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      (∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        t * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ)) ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ →
        ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
  choose c hcpos hctop hclo hcup using h
  obtain ⟨R, -, hRpos⟩ := exists_ball_pos_of_ne_zero hν0
  obtain ⟨x₀, -, hx₀⟩ := exists_mem_support_of_measure_pos hRpos
  set V := ν (closedBall x₀ 1) with hV
  have hVpos : 0 < V :=
    lt_of_lt_of_le (measure_ball_pos_of_mem_support hx₀ one_pos) (measure_mono ball_subset_closedBall)
  have hVtop : V ≠ ∞ := (regular_measure_closedBall_lt_top hν x₀ 1).ne
  have hθ₀ne : ENNReal.ofReal θ₀ ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hθ₀
  have hVle : ∀ k, V ≤ c k := by
    intro k
    simpa using hcup k x₀ 1 one_pos
  have hcub : ∀ k, ENNReal.ofReal θ₀ * c k ≤ V := by
    intro k
    have hk := hclo k x₀ hx₀ 1 one_pos
    simp only [Real.one_rpow, ENNReal.ofReal_one, mul_one] at hk
    exact le_trans (by gcongr; exact hθlb k) hk
  obtain ⟨cl, -, φ, hφ, hcl⟩ :=
    (isCompact_univ (X := ℝ≥0∞)).tendsto_subseq (x := c) (fun k ↦ mem_univ _)
  have hclpos : 0 < cl := lt_of_lt_of_le hVpos (ge_of_tendsto' hcl fun j ↦ hVle (φ j))
  have hcltop : cl ≠ ∞ := by
    have hlim : ENNReal.ofReal θ₀ * cl ≤ V :=
      le_of_tendsto' (ENNReal.Tendsto.const_mul hcl (Or.inr ENNReal.ofReal_ne_top))
        fun j ↦ hcub (φ j)
    intro htop
    rw [htop, ENNReal.mul_top hθ₀ne] at hlim
    exact hVtop (top_le_iff.mp hlim)
  refine ⟨cl, hclpos, hcltop, fun x hx ρ hρ ↦ ?_, fun x ρ hρ ↦ ?_⟩
  · have hmul : Tendsto (fun j ↦ ENNReal.ofReal (θ (φ j)) * c (φ j) * ENNReal.ofReal (ρ ^ s))
        atTop (𝓝 (t * cl * ENNReal.ofReal (ρ ^ s))) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.ofReal_ne_top)
      exact ENNReal.Tendsto.mul (hθ.comp hφ.tendsto_atTop) (Or.inr hcltop) hcl
        (Or.inl hclpos.ne')
    exact le_of_tendsto' hmul fun j ↦ hclo (φ j) x hx ρ hρ
  · have hmul : Tendsto (fun j ↦ c (φ j) * ENNReal.ofReal (ρ ^ s)) atTop
        (𝓝 (cl * ENNReal.ofReal (ρ ^ s))) :=
      ENNReal.Tendsto.mul_const hcl (Or.inr ENNReal.ofReal_ne_top)
    exact ge_of_tendsto' hmul fun j ↦ hcup (φ j) x ρ hρ
def farFromTouching (F : Set (EuclideanSpace ℝ (Fin n))) (ε d₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {a | a ∈ F ∧ ∀ y ∈ F, ∀ z : EuclideanSpace ℝ (Fin n), dist z y = infDist z F →
    0 < infDist z F → infDist z F ≤ d₀ → ε * infDist z F ≤ dist y a}
lemma isClosed_farFromTouching {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F)
    (ε d₀ : ℝ) : IsClosed (farFromTouching F ε d₀) := by
  have hrw : farFromTouching F ε d₀ = F ∩ ⋂ (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ F)
      (z : EuclideanSpace ℝ (Fin n)) (_ : dist z y = infDist z F) (_ : 0 < infDist z F)
      (_ : infDist z F ≤ d₀), {a | ε * infDist z F ≤ dist y a} := by
    ext a
    simp only [farFromTouching, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hrw]
  refine hF.inter (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun z ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le continuous_const (continuous_const.dist continuous_id)
theorem measure_farFromTouching_eq_zero {s p q r₀ ε d₀ : ℝ} (hsn : s < n)
    (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r₀) (hε : 0 < ε) (hε1 : ε ≤ 1) (hd₀ : 0 < d₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hFclosed : IsClosed F)
    (hupper : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ)) :
    μ (farFromTouching F ε d₀) = 0 := by
  obtain ⟨κ, hκ0, hκ1, hhole⟩ := exists_hole_of_ball_bounds hsn hp hq μ hμ hupper hlower
  set B := farFromTouching F ε d₀ with hBdef
  obtain ⟨N, hN0, hN⟩ :=
    exists_null_of_not_density_point μ hμ (isClosed_farFromTouching hFclosed ε d₀).measurableSet
  have hsub : B ⊆ N := by
    intro a haB
    by_contra haN
    obtain ⟨haF, haprop⟩ := haB
    set γ : ℝ≥0∞ := ENNReal.ofReal (p * (ε * κ / 2) ^ s / (q * 3 ^ s)) with hγdef
    have hγpos : 0 < γ := by
      rw [hγdef, ENNReal.ofReal_pos]
      have h1 : (0 : ℝ) < (ε * κ / 2) ^ s := Real.rpow_pos_of_pos (by positivity) s
      have h2 : (0 : ℝ) < (3 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
      positivity
    have hγtop : γ ≠ ∞ := ENNReal.ofReal_ne_top
    have hev := hN a ⟨⟨haF, haprop⟩, haN⟩ (γ / 2) (ENNReal.half_pos hγpos.ne')
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη, hh⟩ := hev
    set δ : ℝ := min (η / 4) (min (r₀ / 4) d₀) with hδdef
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) hd₀)
    have hδη : 3 * δ < η := by
      have : δ ≤ η / 4 := min_le_left _ _
      linarith
    have hδr₀ : 3 * δ < r₀ := by
      have : δ ≤ r₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hδd₀ : δ ≤ d₀ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδhalf : δ < r₀ / 2 := by linarith
    obtain ⟨z, hzdist, hzfar⟩ := hhole a haF δ hδ hδhalf
    set d : ℝ := infDist z F with hddef
    have hdpos : 0 < d := lt_trans (by positivity) hzfar
    have hdle : d ≤ δ := le_trans (infDist_le_dist_of_mem haF) hzdist
    obtain ⟨y, hyF, hyd⟩ := hFclosed.exists_infDist_eq_dist ⟨a, haF⟩ z
    have hya : dist y a ≤ 2 * δ := by
      have h1 : dist y z = d := by rw [dist_comm, ← hyd]
      have h2 : dist y a ≤ dist y z + dist z a := dist_triangle _ _ _
      rw [h1] at h2
      linarith
    set w : ℝ := ε * κ * δ / 2 with hwdef
    have hwpos : 0 < w := by positivity
    have hwδ : w ≤ δ := by
      have h1 : ε * κ ≤ 1 := by nlinarith
      rw [hwdef]
      nlinarith
    have hwd : w < ε * d := by
      have h1 : ε * (κ * δ) < ε * d := by
        exact mul_lt_mul_of_pos_left hzfar hε
      rw [hwdef]
      nlinarith
    have hball : closedBall y w ⊆ closedBall a (3 * δ) \ B := by
      intro b hb
      have hby : dist b y ≤ w := mem_closedBall.mp hb
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall]
        have : dist b a ≤ dist b y + dist y a := dist_triangle _ _ _
        linarith
      · intro hbB
        have := hbB.2 y hyF z hyd.symm hdpos (le_trans hdle hδd₀)
        rw [dist_comm y b] at this
        linarith
    have hlow2 : ENNReal.ofReal (p * w ^ s) ≤ μ (closedBall y w) :=
      hlower y hyF w hwpos (by linarith)
    have hMup : μ (closedBall a (3 * δ)) ≤ ENNReal.ofReal (q * (3 * δ) ^ s) :=
      hupper a haF _ (by linarith) hδr₀
    have hMlow : ENNReal.ofReal (p * (3 * δ) ^ s) ≤ μ (closedBall a (3 * δ)) :=
      hlower a haF _ (by linarith) hδr₀
    have hdiff : ENNReal.ofReal (p * w ^ s) ≤ μ (closedBall a (3 * δ) \ B) :=
      le_trans hlow2 (measure_mono hball)
    have hdens : μ (closedBall a (3 * δ) \ B) ≤ γ / 2 * μ (closedBall a (3 * δ)) := by
      have hd1 : dist (3 * δ) (0 : ℝ) < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 3 * δ)]
        exact hδη
      have hd2 : (0 : ℝ) < 3 * δ := by positivity
      exact hh hd1 hd2
    have hident : γ * ENNReal.ofReal (q * (3 * δ) ^ s) = ENNReal.ofReal (p * w ^ s) := by
      rw [hγdef, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h3 : (3 * δ) ^ s = (3 : ℝ) ^ s * δ ^ s := Real.mul_rpow (by norm_num) hδ.le
      have hw : w ^ s = (ε * κ / 2) ^ s * δ ^ s := by
        rw [hwdef, show ε * κ * δ / 2 = (ε * κ / 2) * δ by ring]
        exact Real.mul_rpow (by positivity) hδ.le
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
      rw [h3, hw]
      field_simp
    set M : ℝ≥0∞ := μ (closedBall a (3 * δ)) with hM
    have hM0 : M ≠ 0 := by
      have : (0 : ℝ≥0∞) < ENNReal.ofReal (p * (3 * δ) ^ s) := by
        rw [ENNReal.ofReal_pos]
        have : (0 : ℝ) < (3 * δ) ^ s := Real.rpow_pos_of_pos (by linarith) s
        positivity
      exact (lt_of_lt_of_le this hMlow).ne'
    have hMtop : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMup
    have hchain : γ * M ≤ γ / 2 * M := by
      calc γ * M ≤ γ * ENNReal.ofReal (q * (3 * δ) ^ s) := by gcongr
        _ = ENNReal.ofReal (p * w ^ s) := hident
        _ ≤ μ (closedBall a (3 * δ) \ B) := hdiff
        _ ≤ γ / 2 * M := hdens
    have hle : γ ≤ γ / 2 := (ENNReal.mul_le_mul_iff_left hM0 hMtop).mp hchain
    exact absurd hle (not_le.2 (ENNReal.half_lt_self hγpos.ne' hγtop))
  exact le_antisymm (le_trans (measure_mono hsub) hN0.le) (zero_le)
theorem exists_touching_points_ae {s p q r₀ : ℝ} (hsn : s < n)
    (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hFclosed : IsClosed F)
    (hupper : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ)) :
    ∃ N : Set (EuclideanSpace ℝ (Fin n)), μ N = 0 ∧
      ∀ a ∈ F \ N, ∀ ε d₀ : ℝ, 0 < ε → 0 < d₀ →
        ∃ y z : EuclideanSpace ℝ (Fin n), y ∈ F ∧ dist z y = infDist z F ∧
          0 < infDist z F ∧ infDist z F ≤ d₀ ∧ dist y a < ε * infDist z F := by
  classical
  refine ⟨⋃ ij : ℕ × ℕ, farFromTouching F (1 / (ij.1 + 1)) (1 / (ij.2 + 1)), ?_, ?_⟩
  · refine measure_iUnion_null fun ij ↦ ?_
    refine measure_farFromTouching_eq_zero hsn hp hq hr₀ (by positivity) ?_ (by positivity)
      μ hμ hFclosed hupper hlower
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (ij.1 : ℝ) := Nat.cast_nonneg _
    linarith
  · rintro a ⟨haF, haN⟩ ε d₀ hε hd₀
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd₀
    have hnot : a ∉ farFromTouching F (1 / (i + 1)) (1 / (j + 1)) := fun h ↦
      haN (mem_iUnion.2 ⟨(i, j), h⟩)
    rw [farFromTouching, mem_ofPred_eq, not_and_or] at hnot
    have hfail : ¬ ∀ y ∈ F, ∀ z : EuclideanSpace ℝ (Fin n), dist z y = infDist z F →
        0 < infDist z F → infDist z F ≤ 1 / (j + 1) →
        1 / ((i : ℝ) + 1) * infDist z F ≤ dist y a := by
      rcases hnot with h | h
      · exact absurd haF h
      · exact h
    push Not at hfail
    obtain ⟨y, hyF, z, hz1, hz2, hz3, hz4⟩ := hfail
    refine ⟨y, z, hyF, hz1, hz2, le_trans hz3 hj.le, lt_of_lt_of_le hz4 ?_⟩
    exact mul_le_mul_of_nonneg_right hi.le hz2.le
lemma mem_support_of_ball_lower_bound {s p r₀ : ℝ} (hp : 0 < p) (hr₀ : 0 < r₀)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)}
    (hlower : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall a ρ)) :
    a ∈ Measure.support μ := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  set ρ' : ℝ := min (ρ / 2) (r₀ / 2) with hρ'def
  have hρ'pos : 0 < ρ' := lt_min (by positivity) (by positivity)
  have h1 : ρ' < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h2 : closedBall a ρ' ⊆ U :=
    subset_trans (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hball
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (p * ρ' ^ s) := by
    rw [ENNReal.ofReal_pos]
    have : (0 : ℝ) < ρ' ^ s := Real.rpow_pos_of_pos hρ'pos s
    positivity
  exact lt_of_lt_of_le hpos (le_trans (hlower ρ' hρ'pos h1) (measure_mono h2))
lemma limsup_ball_ratio_lt_top_of_ball_bounds_at {s p q r₀ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr₀ : 0 < r₀) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)}
    (hupper : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → μ (closedBall a ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall a ρ)) :
    limsup (fun ρ : ℝ ↦ μ (ball a (2 * ρ)) / μ (ball a ρ)) (𝓝[>] (0 : ℝ)) < ∞ := by
  set K : ℝ := q * (4 : ℝ) ^ s / p with hK
  have h4 : (0 : ℝ) < (4 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hKpos : 0 < K := by rw [hK]; positivity
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      μ (ball a (2 * ρ)) / μ (ball a ρ) ≤ ENNReal.ofReal K := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ρ := self_mem_nhdsWithin
    have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < r₀ / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by positivity))
    filter_upwards [h1, h2] with ρ hρ hρ'
    have hρ2 : (0 : ℝ) < 2 * ρ := by linarith
    have hρhalf : (0 : ℝ) < ρ / 2 := by linarith
    have hkey : μ (ball a (2 * ρ)) ≤ ENNReal.ofReal K * μ (ball a ρ) := by
      have hup : μ (ball a (2 * ρ)) ≤ ENNReal.ofReal (q * (2 * ρ) ^ s) :=
        le_trans (measure_mono ball_subset_closedBall) (hupper _ hρ2 (by linarith))
      have hlo : ENNReal.ofReal (p * (ρ / 2) ^ s) ≤ μ (ball a ρ) :=
        le_trans (hlower _ hρhalf (by linarith))
          (measure_mono (closedBall_subset_ball (by linarith)))
      have hid : q * (2 * ρ) ^ s = K * (p * (ρ / 2) ^ s) := by
        have h2ρ : (2 : ℝ) * ρ = 4 * (ρ / 2) := by ring
        rw [h2ρ, Real.mul_rpow (by norm_num) hρhalf.le, hK]
        field_simp
      calc μ (ball a (2 * ρ)) ≤ ENNReal.ofReal (q * (2 * ρ) ^ s) := hup
        _ = ENNReal.ofReal K * ENNReal.ofReal (p * (ρ / 2) ^ s) := by
            rw [hid, ENNReal.ofReal_mul hKpos.le]
        _ ≤ ENNReal.ofReal K * μ (ball a ρ) := by gcongr
    exact ENNReal.div_le_of_le_mul hkey
  exact lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault) hev) ENNReal.ofReal_lt_top
theorem exists_halfSpace_tangentMeasure_of_touching {s p q r₀ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr₀ : 0 < r₀)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ)
    {F : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)} (haF : a ∈ F)
    (hupper : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      μ (closedBall y ρ) ≤ ENNReal.ofReal (q * ρ ^ s))
    (hlower : ∀ y ∈ F, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
      ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall y ρ))
    (hdens : ∀ γ : ℝ≥0∞, 0 < γ →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ (closedBall a ρ \ F) ≤ γ * μ (closedBall a ρ))
    (htouch : ∀ ε d₀ : ℝ, 0 < ε → 0 < d₀ →
      ∃ y z : EuclideanSpace ℝ (Fin n), y ∈ F ∧ dist z y = infDist z F ∧
        0 < infDist z F ∧ infDist z F ≤ d₀ ∧ dist y a < ε * infDist z F) :
    ∃ (e : EuclideanSpace ℝ (Fin n)) (ν : Measure (EuclideanSpace ℝ (Fin n))),
      ‖e‖ = 1 ∧ IsTangentMeasure μ ν a ∧
        Measure.support ν ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ inner ℝ x e} := by
  classical
  have hchoice : ∀ k : ℕ, ∃ yz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      yz.1 ∈ F ∧ dist yz.2 yz.1 = infDist yz.2 F ∧ 0 < infDist yz.2 F ∧
        infDist yz.2 F ≤ 1 / ((k : ℝ) + 1) ∧
        dist yz.1 a < 1 / ((k : ℝ) + 1) * infDist yz.2 F := by
    intro k
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := htouch (1 / ((k : ℝ) + 1)) (1 / ((k : ℝ) + 1))
      (by positivity) (by positivity)
    exact ⟨(y, z), h1, h2, h3, h4, h5⟩
  choose YZ hYF hYZdist hDpos hDle hYa using hchoice
  set D : ℕ → ℝ := fun k ↦ infDist (YZ k).2 F with hDdef
  set ee : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ (D k)⁻¹ • ((YZ k).1 - (YZ k).2) with heedef
  have hDpos' : ∀ k, 0 < D k := hDpos
  have hDle' : ∀ k, D k ≤ 1 / ((k : ℝ) + 1) := hDle
  have hYa' : ∀ k, dist (YZ k).1 a < 1 / ((k : ℝ) + 1) * D k := hYa
  have hnormYZ : ∀ k, ‖(YZ k).1 - (YZ k).2‖ = D k := by
    intro k
    rw [← dist_eq_norm, dist_comm]
    exact hYZdist k
  have heeval : ∀ k, ee k = (D k)⁻¹ • ((YZ k).1 - (YZ k).2) := fun _ ↦ rfl
  have hee : ∀ k, ‖ee k‖ = 1 := by
    intro k
    rw [heeval k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hDpos' k)), hnormYZ k,
      inv_mul_cancel₀ (hDpos' k).ne']
  obtain ⟨e, hesphere, ψ, hψ, hetend⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq
      (x := ee) (fun k ↦ by simpa [mem_sphere_zero_iff_norm] using hee k)
  have henorm : ‖e‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hesphere
  set S : ℕ → ℝ := fun j ↦ Real.sqrt ((j : ℝ) + 1) with hSdef
  have hS1 : ∀ j, (1 : ℝ) ≤ S j := by
    intro j
    have h : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) j
      linarith
    change (1 : ℝ) ≤ Real.sqrt ((j : ℝ) + 1)
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((j : ℝ) + 1) := Real.sqrt_le_sqrt h
  have hSpos : ∀ j, 0 < S j := fun j ↦ lt_of_lt_of_le one_pos (hS1 j)
  have hSsq : ∀ j, S j ^ 2 = (j : ℝ) + 1 := fun j ↦ Real.sq_sqrt (by positivity)
  have hStend : Tendsto S atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set rr : ℕ → ℝ := fun j ↦ D (ψ j) / S j with hrrdef
  have hrrpos : ∀ j, 0 < rr j := fun j ↦ div_pos (hDpos' _) (hSpos j)
  have hrrval : ∀ j, rr j = D (ψ j) / S j := fun _ ↦ rfl
  have hrrS : ∀ j, D (ψ j) = rr j * S j := by
    intro j
    rw [hrrval j, div_mul_cancel₀ _ (hSpos j).ne']
  have hψle : ∀ j : ℕ, (j : ℝ) ≤ (ψ j : ℝ) := by
    intro j
    exact_mod_cast hψ.le_apply
  have hrr0 : Tendsto rr atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ (hrrpos j).le) (fun j ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : D (ψ j) ≤ 1 / ((ψ j : ℝ) + 1) := hDle' _
    have h3 : 1 / ((ψ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith [hψle j]
    calc rr j ≤ D (ψ j) := by
          rw [hrrval j, div_le_iff₀ (hSpos j)]
          nlinarith [hDpos' (ψ j), hS1 j]
      _ ≤ 1 / ((j : ℝ) + 1) := le_trans h1 h3
  have hlowa : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall a ρ) :=
    fun ρ h1 h2 ↦ hlower a haF ρ h1 h2
  have huppa : ∀ ρ : ℝ, 0 < ρ → ρ < r₀ → μ (closedBall a ρ) ≤ ENNReal.ofReal (q * ρ ^ s) :=
    fun ρ h1 h2 ↦ hupper a haF ρ h1 h2
  have ha : a ∈ Measure.support μ := mem_support_of_ball_lower_bound hp hr₀ hlowa
  have hdoub := limsup_ball_ratio_lt_top_of_ball_bounds_at hp hq hr₀ huppa hlowa
  obtain ⟨φ, ν, hφ, htan, hconv⟩ :=
    exists_subseq_blowUp_weaklyConverges_tangentMeasure μ hμ a ha hdoub rr hrrpos hrr0
  have hseq : ∀ j, Measure.Regular
      ((μ (ball a (rr (φ j))))⁻¹ • Measure.map (blowUpMap a (rr (φ j))) μ) := fun j ↦
    regular_smul_map_blowUp hμ a (hrrpos _).ne'
      (ENNReal.inv_ne_top.2 (measure_ball_pos_of_mem_support ha (hrrpos _)).ne')
  refine ⟨e, ν, henorm, htan, ?_⟩
  intro x hx
  by_contra hcon
  simp only [mem_ofPred_eq, not_le] at hcon
  set β : ℝ := -inner ℝ x e with hβdef
  have hxe : inner ℝ x e = -β := by rw [hβdef]; ring
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hineq1 : ∀ᶠ j in atTop, inner ℝ x (ee (ψ j)) ≤ -(β / 2) := by
    have hcont : Tendsto (fun j ↦ (inner ℝ x (ee (ψ j)) : ℝ)) atTop (𝓝 (inner ℝ x e)) := by
      have hc : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (inner ℝ x y : ℝ) := by fun_prop
      exact (hc.tendsto e).comp hetend
    have hlt : (inner ℝ x e : ℝ) < -(β / 2) := by rw [hxe]; linarith
    exact ((tendsto_order.1 hcont).2 _ hlt).mono fun j hj ↦ hj.le
  have hineq2 : ∀ᶠ j in atTop, rr j * ‖x‖ ^ 2 ≤ D (ψ j) * (β / 2) := by
    filter_upwards [hStend.eventually_ge_atTop (2 * ‖x‖ ^ 2 / β)] with j hj
    rw [div_le_iff₀ hβ] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (hrrpos j).le
    rw [hrrS j]
    nlinarith [hrrpos j, hSpos j]
  have hineq3 : ∀ᶠ j in atTop, dist (YZ (ψ j)).1 a ≤ rr j * (β / 8) := by
    filter_upwards [hStend.eventually_ge_atTop (8 / β)] with j hj
    have hSβ : 8 ≤ S j * β := by
      rw [div_le_iff₀ hβ] at hj
      linarith
    have hA : dist (YZ (ψ j)).1 a < 1 / ((ψ j : ℝ) + 1) * D (ψ j) := hYa' _
    have h3 : 1 / ((ψ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith [hψle j]
    have hB : 1 / ((ψ j : ℝ) + 1) * D (ψ j) ≤ 1 / ((j : ℝ) + 1) * D (ψ j) :=
      mul_le_mul_of_nonneg_right h3 (hDpos' _).le
    have hC : 1 / ((j : ℝ) + 1) * D (ψ j) ≤ rr j * (β / 8) := by
      rw [← hSsq j, hrrS j, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity : (0 : ℝ) < S j ^ 2)]
      nlinarith [hrrpos j, hSpos j, mul_pos (hrrpos j) (hSpos j)]
    linarith
  have hineq4 : ∀ᶠ j in atTop, rr j * (β / 4) ≤ D (ψ j) := by
    filter_upwards [hStend.eventually_ge_atTop (β / 4)] with j hj
    rw [hrrS j]
    nlinarith [hrrpos j]
  have hfar : ∀ᶠ i in atTop, ∀ y' ∈ F, rr i * (β / 8) ≤ dist y' (a + rr i • x) := by
    filter_upwards [hineq1, hineq2, hineq3, hineq4] with i h1 h2 h3 h4 y' hy'
    have hdpos : 0 < D (ψ i) := hDpos' _
    have hejn : ‖ee (ψ i)‖ = 1 := hee _
    have hZ : (YZ (ψ i)).1 - (YZ (ψ i)).2 = D (ψ i) • ee (ψ i) := by
      rw [heeval (ψ i), smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    set v : EuclideanSpace ℝ (Fin n) := rr i • x + D (ψ i) • ee (ψ i) with hvdef
    have hexp : ‖v‖ ^ 2 = rr i ^ 2 * ‖x‖ ^ 2
        + 2 * (rr i * D (ψ i)) * inner ℝ x (ee (ψ i)) + D (ψ i) ^ 2 := by
      rw [hvdef, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, hejn]
      simp only [Real.norm_eq_abs, abs_of_pos (hrrpos i), abs_of_pos hdpos, mul_one]
      ring
    have hT : 0 ≤ D (ψ i) - rr i * (β / 4) := by linarith
    have hvle : ‖v‖ ≤ D (ψ i) - rr i * (β / 4) := by
      have hsq : ‖v‖ ^ 2 ≤ (D (ψ i) - rr i * (β / 4)) ^ 2 := by
        rw [hexp]
        have hA := mul_le_mul_of_nonneg_left h1 (mul_pos (hrrpos i) hdpos).le
        have hB := mul_le_mul_of_nonneg_left h2 (hrrpos i).le
        nlinarith [hA, hB, sq_nonneg (rr i * β), hrrpos i, hdpos]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq hT] at hs
    have hudiff : (a + rr i • x) - (YZ (ψ i)).2 = (a - (YZ (ψ i)).1) + v := by
      rw [hvdef, ← hZ]; abel
    have hnormu : ‖(a + rr i • x) - (YZ (ψ i)).2‖ ≤ dist (YZ (ψ i)).1 a + ‖v‖ := by
      rw [hudiff]
      refine le_trans (norm_add_le _ _) ?_
      have hrw : ‖a - (YZ (ψ i)).1‖ = dist (YZ (ψ i)).1 a := by
        rw [dist_eq_norm, norm_sub_rev]
      rw [hrw]
    have hfarZ : D (ψ i) ≤ dist (YZ (ψ i)).2 y' := infDist_le_dist_of_mem hy'
    have htri : dist (YZ (ψ i)).2 y'
        ≤ dist (YZ (ψ i)).2 (a + rr i • x) + dist (a + rr i • x) y' := dist_triangle _ _ _
    have hZu : dist (YZ (ψ i)).2 (a + rr i • x) = ‖(a + rr i • x) - (YZ (ψ i)).2‖ := by
      rw [dist_comm, dist_eq_norm]
    rw [dist_comm y' (a + rr i • x)]
    linarith
  have hnear := tangent_exists_nearby_point_of_density hp hq hr₀ haF hupper hlower hdens
    (fun j ↦ hrrpos (φ j)) (hrr0.comp hφ.tendsto_atTop) hseq htan.1 hconv hx
    (show (0 : ℝ) < β / 8 by positivity)
  obtain ⟨j, hj1, hj2⟩ := (hnear.and (hφ.tendsto_atTop.eventually hfar)).exists
  obtain ⟨y', hy'F, hy'lt⟩ := hj1
  exact absurd hy'lt (not_lt.2 (hj2 y' hy'F))
end
end

-- FormalizingGMT.TangentMeasures.DensityIneqToTangents
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
theorem mattila_14_7_1 {s : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : Measure.Regular μ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), μ E = 0 ∧
      ∀ a ∈ positiveFiniteDensitySet s μ \ E, ∀ ν, IsTangentMeasure μ ν a →
        ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
          ∀ x ∈ Measure.support ν, ∀ r : ℝ, 0 < r →
            RatioOfDensities s μ a * c * ENNReal.ofReal (r ^ s) ≤
              ν (closedBall x r) ∧
              ν (closedBall x r) ≤ c * ENNReal.ofReal (r ^ s) := by
  have hex : ∀ i : ℚ × ℚ × ℕ, ∃ N : Set (EuclideanSpace ℝ (Fin n)), μ N = 0 ∧
      ∀ a ∈ goodSet s (i.1 : ℝ) (i.2.1 : ℝ) i.2.2 μ \ N, ∀ γ : ℝ≥0∞, 0 < γ →
        ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          μ (closedBall a ρ \ goodSet s (i.1 : ℝ) (i.2.1 : ℝ) i.2.2 μ)
            ≤ γ * μ (closedBall a ρ) :=
    fun i ↦ exists_null_of_not_density_point μ hμ (isClosed_goodSet _ _ _ _ μ).measurableSet
  choose N hN0 hN using hex
  refine ⟨⋃ i, N i, measure_iUnion_null hN0, ?_⟩
  rintro a ⟨ha, haE⟩ ν htan
  obtain ⟨hνr, hν0, -⟩ := id htan
  obtain ⟨hl, hlu, hu⟩ := ha
  set t := RatioOfDensities s μ a with ht
  have htpos : 0 < t := ENNReal.div_pos hl.ne' hu.ne
  have htle : t ≤ 1 := by
    rw [ht]
    exact ENNReal.div_le_of_le_mul (by simpa using hlu)
  have httop : t ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top htle
  set T := t.toReal with hT
  have hTpos : 0 < T := ENNReal.toReal_pos htpos.ne' httop
  have hTt : ENNReal.ofReal T = t := ENNReal.ofReal_toReal httop
  set θ : ℕ → ℝ := fun k ↦ T - T / (k + 2) with hθdef
  have hθpos : ∀ k, 0 < θ k := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : T / ((k : ℝ) + 2) < T := by
      rw [div_lt_iff₀ hk]
      nlinarith
    simpa [hθdef] using this
  have hθlb : ∀ k, T / 2 ≤ θ k := by
    intro k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have : T / ((k : ℝ) + 2) ≤ T / 2 :=
      div_le_div_of_nonneg_left hTpos.le (by norm_num) hk
    simp only [hθdef]
    linarith
  have hθlt : ∀ k, ENNReal.ofReal (θ k) < t := by
    intro k
    rw [← hTt]
    refine (ENNReal.ofReal_lt_ofReal_iff hTpos).mpr ?_
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have : 0 < T / ((k : ℝ) + 2) := by positivity
    simp only [hθdef]
    linarith
  have hθtend : Tendsto (fun k ↦ ENNReal.ofReal (θ k)) atTop (𝓝 t) := by
    have h2 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun k : ℕ ↦ T / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds h2
    have h3 : Tendsto θ atTop (𝓝 T) := by
      simpa [hθdef] using tendsto_const_nhds.sub h1
    rw [← hTt]
    exact (ENNReal.continuous_ofReal.tendsto T).comp h3
  have hmain : ∀ k : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ∀ x ∈ Measure.support ν, ∀ ρ : ℝ, 0 < ρ →
        ENNReal.ofReal (θ k) * c * ENNReal.ofReal (ρ ^ s) ≤ ν (closedBall x ρ) ∧
          ν (closedBall x ρ) ≤ c * ENNReal.ofReal (ρ ^ s) := by
    intro k
    obtain ⟨p, q, m, hp, hq, hθq, -, hmem⟩ :=
      exists_goodSet_mem ⟨hl, hlu, hu⟩ (hθpos k) (hθlt k)
    have haN : a ∉ N (p, q, m) := fun h ↦ haE (mem_iUnion.2 ⟨(p, q, m), h⟩)
    have hdens := hN (p, q, m) a ⟨hmem, haN⟩
    have hbounds : ∀ y ∈ goodSet s (p : ℝ) (q : ℝ) m μ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / (m + 1) →
        ENNReal.ofReal (θ k * (q : ℝ) * ρ ^ s) ≤ μ (closedBall y ρ) ∧
          μ (closedBall y ρ) ≤ ENNReal.ofReal ((q : ℝ) * ρ ^ s) := by
      intro y hy ρ hρ hρm
      obtain ⟨h1, h2⟩ := hy ρ hρ hρm
      refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h1, h2⟩
      have hpow : (0 : ℝ) ≤ ρ ^ s := Real.rpow_nonneg hρ.le s
      nlinarith
    have hr₀ : (0 : ℝ) < 1 / (m + 1) := by positivity
    exact tangent_ball_bounds_of_density_point hq (hθpos k) hr₀ μ hμ hbounds hmem hdens ν htan
  exact exists_uniform_constant_of_tendsto hνr hν0 (by positivity) hθlb hθtend hmain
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

-- FormalizingGMT.MarstrandTheorem
section
open MeasureTheory Metric Set Filter
open Topology
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ}
def IsSUniform (s : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < s ∧ ν.Regular ∧ ν ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → ν (closedBall x r) = ENNReal.ofReal (c * r ^ s)
def positiveFiniteDensityExistsSet (s : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {a | HasDensity μ.toOuterMeasure s a ∧ 0 < dimensional_density μ.toOuterMeasure s a ∧
    dimensional_density μ.toOuterMeasure s a < ∞}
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
lemma nat_of_isSUniform : ∀ {n : ℕ} {s : ℝ} {ν : Measure (EuclideanSpace ℝ (Fin n))},
    IsSUniform s ν → ∃ k : ℕ, k ≤ n ∧ s = k := by
  intro n
  induction n with
  | zero =>
    intro s ν hν
    exact absurd hν (not_isSUniform_of_lt (by simpa using hν.1) ν)
  | succ m ih =>
    intro s ν hν
    rcases lt_trichotomy s ((m + 1 : ℕ) : ℝ) with hlt | heq | hgt
    · have hspt : ν.support ≠ univ := by
        obtain ⟨-, hreg, -, c, hc, hball⟩ := hν
        refine support_ne_univ_of_lower_growth hlt ν hreg (ENNReal.ofReal_pos.2 hc) ?_
        intro x hx ρ hρ
        rw [hball x hx ρ hρ, ENNReal.ofReal_mul hc.le]
      obtain ⟨ν', hν'⟩ := exists_lower_dim hν hspt
      obtain ⟨k, hk, rfl⟩ := ih hν'
      exact ⟨k, by omega, rfl⟩
    · exact ⟨m + 1, le_rfl, heq⟩
    · exact absurd hν (not_isSUniform_of_lt hgt ν)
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
lemma mem_positiveFiniteDensitySet {s : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ positiveFiniteDensityExistsSet s μ) :
    a ∈ positiveFiniteDensitySet s μ ∧ RatioOfDensities s μ a = 1 := by
  obtain ⟨hHD, hpos, hfin⟩ := ha
  obtain ⟨y, hy⟩ := hHD.exists_tendsto
  have hl : dimensional_lower_density μ.toOuterMeasure s a = y := hy.liminf_eq
  have hu : dimensional_upper_density μ.toOuterMeasure s a = y := hy.limsup_eq
  have hd : dimensional_density μ.toOuterMeasure s a = y :=
    le_antisymm (sInf_le hy) (le_sInf fun y' hy' ↦ (tendsto_nhds_unique hy hy').le)
  rw [hd] at hpos hfin
  refine ⟨⟨by rw [hl]; exact hpos, by rw [hl, hu], by rw [hu]; exact hfin⟩, ?_⟩
  rw [RatioOfDensities, hl, hu]
  exact ENNReal.div_self hpos.ne' hfin.ne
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
theorem mattila_14_9 {s : ℝ} (hs : 0 < s) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : μ.Regular) :
    ∃ E : Set (EuclideanSpace ℝ (Fin n)), μ E = 0 ∧
      ∀ a ∈ positiveFiniteDensityExistsSet s μ \ E, ∀ ν, IsTangentMeasure μ ν a →
        IsSUniform s ν ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ ν.support := by
  obtain ⟨E, hE0, hE⟩ := mattila_14_7_1 (s := s) μ hμ
  refine ⟨E, hE0, ?_⟩
  rintro a ⟨ha, haE⟩ ν htan
  obtain ⟨ha', hratio⟩ := mem_positiveFiniteDensitySet ha
  obtain ⟨c, hc0, hctop, hc⟩ := hE a ⟨ha', haE⟩ ν htan
  refine ⟨⟨hs, htan.1, htan.2.1, c.toReal, ENNReal.toReal_pos hc0.ne' hctop, ?_⟩, ?_⟩
  · intro x hx r hr
    obtain ⟨h1, h2⟩ := hc x hx r hr
    rw [hratio, one_mul] at h1
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hctop]
    exact le_antisymm h2 h1
  · obtain ⟨p, q, r₀, hp, hq, hr₀, hup, hlo⟩ := ball_bounds_of_mem ha'
    exact zero_mem_support_of_isTangentMeasure μ ν hμ a (mem_support_of_ball_lower_bound hp hr₀ hlo)
      (limsup_ball_ratio_lt_top_of_ball_bounds_at hp hq hr₀ hup hlo) htan
theorem mattila_14_10 {s : ℝ} (hs : 0 < s) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : μ.Regular) (hA : 0 < μ (positiveFiniteDensityExistsSet s μ)) :
    ∃ k : ℕ, s = k := by
  obtain ⟨E, hE0, hE⟩ := mattila_14_9 hs μ hμ
  have hne : (positiveFiniteDensityExistsSet s μ \ E).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have := measure_sdiff_null (s := positiveFiniteDensityExistsSet s μ) hE0
    rw [h, measure_empty] at this
    exact hA.ne this
  obtain ⟨a, ha⟩ := hne
  obtain ⟨ha', -⟩ := mem_positiveFiniteDensitySet ha.1
  obtain ⟨p, q, r₀, hp, hq, hr₀, hup, hlo⟩ := ball_bounds_of_mem ha'
  obtain ⟨-, ν, -, htan, -⟩ := exists_subseq_blowUp_weaklyConverges_tangentMeasure μ hμ a
    (mem_support_of_ball_lower_bound hp hr₀ hlo)
    (limsup_ball_ratio_lt_top_of_ball_bounds_at hp hq hr₀ hup hlo)
    (fun i ↦ 1 / ((i : ℝ) + 1)) (fun i ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨hν, -⟩ := hE a ha ν htan
  obtain ⟨k, -, hk⟩ := nat_of_isSUniform hν
  exact ⟨k, hk⟩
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
theorem open_approx_of_isBorelRegular
    (μ : Measure X) (E : Set X) (hE : μ.toOuterMeasure.IsCaratheodory E)
    (_hEfin : μ E < ∞)
    (V : ℕ → Set X) (hV_open : ∀ i, IsOpen (V i))
    (hEV : E ⊆ ⋃ i, V i) (hVfin : ∀ i, μ (V i) < ∞)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ F : Set X, IsOpen F ∧ E ⊆ F ∧ μ (F \ E) < ε := by
  obtain ⟨δ, hδpos, hδsum⟩ : ∃ δ : ℕ → ℝ≥0∞, (∀ i, 0 < δ i) ∧ (∑' i, δ i < ε) :=
    ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have key : ∀ i, ∃ U : Set X, IsOpen U ∧ E ∩ V i ⊆ U ∧ μ ((U ∩ V i) \ E) < δ i := by
    intro i
    let _ : (μ.restrict (V i)).Regular :=
      BorelRegularOuterMeasure.restrict_isRadon (V i) (hVfin i)
    have hfin : (μ.restrict (V i)) (E ∩ V i) ≠ ⊤ := by
      rw [Measure.restrict_apply' (hV_open i).measurableSet]
      exact ne_top_of_le_ne_top (hVfin i).ne (measure_mono Set.inter_subset_right)
    obtain ⟨U, hEU, hU_open, hU_lt⟩ :=
      Set.exists_isOpen_lt_add (μ := μ.restrict (V i)) (E ∩ V i) hfin (hδpos i).ne'
    refine ⟨U, hU_open, hEU, ?_⟩
    have hEVU : (μ.restrict (V i)) (E ∩ V i) = μ ((U ∩ V i) ∩ E) := by
      rw [Measure.restrict_apply' (hV_open i).measurableSet]
      congr 1
      ext x
      simp only [mem_inter_iff]
      aesop
    have hUV : (μ.restrict (V i)) U = μ (U ∩ V i) := by
      rw [Measure.restrict_apply' (hV_open i).measurableSet]
    have hcar := hE (U ∩ V i)
    simp only [Measure.toOuterMeasure_apply] at hcar
    rw [hEVU, hUV, hcar] at hU_lt
    have hfin' : μ ((U ∩ V i) ∩ E) ≠ ⊤ :=
      ne_top_of_le_ne_top (hVfin i).ne
        (measure_mono (fun _ hx => hx.1.2))
    exact (ENNReal.add_lt_add_iff_left hfin').1 hU_lt
  choose U hU_open hEU hU_lt using key
  refine ⟨⋃ i, U i ∩ V i, isOpen_iUnion fun i => (hU_open i).inter (hV_open i), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hEV hx)
    exact mem_iUnion.2 ⟨i, hEU i ⟨hx, hi⟩, hi⟩
  · have hsub : (⋃ i, U i ∩ V i) \ E ⊆ ⋃ i, (U i ∩ V i) \ E := by simp [iUnion_sdiff]
    calc μ ((⋃ i, U i ∩ V i) \ E) ≤ μ (⋃ i, (U i ∩ V i) \ E) := measure_mono hsub
      _ ≤ ∑' i, μ ((U i ∩ V i) \ E) := measure_iUnion_le _
      _ ≤ ∑' i, δ i := ENNReal.tsum_le_tsum fun i => (hU_lt i).le
      _ < ε := hδsum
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
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology
open OMA.S_mo_377580

namespace OMA.Transfer
section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
-- 将 FormalizingGMT 的闭集估计推广到任意度量空间。
def radialSet (s p q : ℝ) (m : ℕ) (μ : Measure X) :
    Set X :=
  {z | ∀ ρ : ℝ, 0 < ρ → ρ < 1 / (m + 1) →
    ENNReal.ofReal (p * ρ ^ s) ≤ μ (closedBall z ρ) ∧
      μ (closedBall z ρ) ≤ ENNReal.ofReal (q * ρ ^ s)}
lemma isClosed_radialSet (s p q : ℝ) (m : ℕ)
    (μ : Measure X) : IsClosed (radialSet s p q m μ) := by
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

theorem find_radial {μ : Measure X} [IsFiniteMeasure μ] {x : X} {k L : ℝ}
    (h : Tendsto (fun r : ℝ => (μ (ball x r)).toReal / r ^ k) (𝓝[>] 0) (𝓝 L))
    {p q : ℝ} (hp : p < L) (hq : L < q) :
    ∃ m : ℕ, x ∈ radialSet k p q m μ := by
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (Ioo_mem_nhds hp hq))
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  have hh (r : ℝ) (hr : 0 < r) (hr' : r < δ) :
      ENNReal.ofReal (p * r ^ k) ≤ μ (ball x r) ∧ μ (ball x r) ≤ ENNReal.ofReal (q * r ^ k) := by
    have H : (μ (ball x r)).toReal / r ^ k ∈ Ioo p q := hb ⟨hr,hr'⟩
    have hpow := Real.rpow_pos_of_pos hr k
    exact ⟨(ENNReal.ofReal_le_ofReal ((lt_div_iff₀ hpow).mp H.1).le).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top _ _)),
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.le.trans
        (ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hpow).mp H.2).le)⟩
  refine ⟨m, fun r hr hr' => ⟨(hh r hr (hr'.trans hm)).1.trans
    (measure_mono ball_subset_closedBall), ?_⟩⟩
  have ht : ContinuousAt (fun t : ℝ => ENNReal.ofReal (q * t ^ k)) r :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const r k (Or.inl hr.ne')))
  apply ge_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi r)))
  filter_upwards [Ioo_mem_nhdsGT (hr'.trans hm)] with t ht
  exact (measure_mono (closedBall_subset_ball ht.1)).trans (hh t (hr.trans ht.1) ht.2).2

theorem exceptional [LocallyCompactSpace X] [SecondCountableTopology X]
    {S : Set X} (hS : MeasurableSet S) {k : ℝ} (hk : 0 < k) (hfin : μH[k] S < ∞) :
    ∀ᵐ x ∂μH[k].restrict S, ∀ p q : ℚ, ∀ m : ℕ,
      x ∈ radialSet k p q m (μH[k].restrict S) →
      dimensional_upper_density
        (Hs_restrict k (S \ radialSet k p q m (μH[k].restrict S))) k x = 0 := by
  refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr fun m => ?_
  let B := radialSet k p q m (μH[k].restrict S)
  have hB : MeasurableSet B := (isClosed_radialSet _ _ _ _ _).measurableSet
  have hm : MeasurableSet[(Hs_outer (X := X) k).caratheodory] (S \ B) := by
    have he : (μH[k] : Measure X).toOuterMeasure = Hs_outer k := by
      rw [Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure]
    rw [← he]
    exact measurableSet_caratheodory_toOuterMeasure (hS.diff hB)
  have hf : (Hs_outer k) (S \ B) < ∞ := by
    rw [← hausdorff_measure_eq_outer]
    exact (measure_mono sdiff_subset).trans_lt hfin
  have h0 := hausdorffMeasure_upperDensity_eq_zero_ae_notMem hk.le hm hf
  apply ae_restrict_of_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx hxB
  exact by_contradiction fun hn => hx ⟨fun h => h.2 hxB, hn⟩

end

section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {x : X} {f : X → E n} {Ω : Set X}

theorem choice_constants {t L : ℝ} (ht : 0 < t) (ht' : t < 1) (hL : 0 < L) (k : ℝ) :
    ∃ p q : ℚ, ∃ C : ℝ, (p : ℝ) < L ∧ L < (q : ℝ) ∧ 1 < C ∧
      t * (q * C ^ k) * C ^ k ≤ (p : ℝ) := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show L < L / t by
    rw [lt_div_iff₀ ht]; nlinarith)
  have htq : t * q < L := by rw [mul_comm]; exact (lt_div_iff₀ ht).mp hq'
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn htq
  have hc : ContinuousAt (fun C : ℝ => t * ((q : ℝ) * C ^ k) * C ^ k) 1 := by
    have hpow := Real.continuousAt_rpow_const (1:ℝ) k (Or.inl one_ne_zero)
    exact (continuousAt_const.mul (continuousAt_const.mul hpow)).mul hpow
  have hlt : ∀ᶠ C in 𝓝[>] (1:ℝ), t * ((q : ℝ) * C ^ k) * C ^ k < p :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show t * ((q : ℝ) * (1:ℝ) ^ k) * (1:ℝ) ^ k < p by simpa using hp))
  have hgt : ∀ᶠ C in 𝓝[>] (1:ℝ), 1 < C := self_mem_nhdsWithin
  obtain ⟨C, hC, hC'⟩ := (hgt.and hlt).exists
  exact ⟨p,q,C,hp',hq,hC,hC'.le⟩

theorem compare_balls (hΩ : Ω ∈ 𝓝 x)
    (hback : ∀ y ∈ Ω, dist y x ≤ 2 * dist (f y) (f x))
    {C : ℝ} (hC : 1 < C)
    (hf : ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z)) :
    ∃ d > 0, ∀ y ∈ ball x d, ∀ r : ℝ, 0 < r → r < d →
      closedBall y (r/C) ⊆ f ⁻¹' closedBall (f y) r ∩ Ω ∧
      f ⁻¹' closedBall (f y) r ∩ Ω ⊆ closedBall y (C*r) := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hΩ)
  have h0 : 0 < C := by linarith
  let d := a / (4 * (C + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : 4 * (C+1) * d = a := by unfold d; field_simp
  have hsx := (hsub (mem_ball_self ha)).1
  refine ⟨d, hd, fun y hy r hr hr' => ?_⟩
  rw [mem_ball] at hy
  have hsy := (hsub (mem_ball.mpr (show dist y x < a by nlinarith))).1
  constructor
  · intro z hz
    rw [mem_closedBall] at hz
    have hz' : dist z y * C ≤ r := (le_div_iff₀ h0).mp hz
    have hz'' : dist z y ≤ r := by nlinarith [dist_nonneg (x := z) (y := y)]
    have hzΩ := hsub (mem_ball.mpr (show dist z x < a by
      nlinarith [dist_triangle z y x]))
    exact ⟨mem_closedBall.mpr ((h z hzΩ.1 y hsy).1.trans (by rwa [mul_comm])), hzΩ.2⟩
  · rintro z ⟨hz,hzΩ⟩
    have hzy : dist (f z) (f y) ≤ r := mem_closedBall.mp hz
    have hzx : dist z x < a := by
      nlinarith [hback z hzΩ, dist_triangle (f z) (f y) (f x), (h y hsy x hsx).1]
    exact mem_closedBall.mpr ((h z (hsub (mem_ball.mpr hzx)).1 y hsy).2.trans
      (mul_le_mul_of_nonneg_left hzy h0.le))

theorem outside_small {k : ℝ} {D : Set X}
    (h : dimensional_upper_density (Hs_restrict k D) k x = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      μH[k] (closedBall x (a*r) ∩ D) ≤ ENNReal.ofReal (b*r^k) := by
  have hτ : 0 < b / (2*a)^k := by positivity
  have ht := eventually_lt_of_upper_density_lt k x _
    (h.trans_lt (ENNReal.ofReal_pos.mpr hτ))
  have hmul : Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using! ((continuousAt_const (y := a)).mul (continuousAt_id (x := (0:ℝ)))
      ).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ha hr
  filter_upwards [hmul.eventually ht, self_mem_nhdsWithin] with r hr hr0
  have hr' : 0 < r := hr0
  rw [dimensional_density_ratio_closedBall _ _ _ (mul_pos ha hr').le] at hr
  have hp : 0 < ENNReal.ofReal ((2*(a*r))^k) := by positivity
  rw [ENNReal.div_lt_iff (Or.inl hp.ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hτ.le, ← mul_assoc 2, Real.mul_rpow (by positivity : 0 ≤ 2*a) hr'.le,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2*a)^k ≠ 0)] at hr
  rw [hausdorff_measure_eq_outer]
  simpa only [Hs_restrict, OuterMeasure.restrict_apply] using hr.le

set_option maxHeartbeats 900000 in
theorem transfer_set {S : Set X} {k L : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hmΩ : MeasurableSet Ω) (hfm : ContinuousOn f Ω)
    (hback : ∀ y ∈ Ω, dist y x ≤ 2 * dist (f y) (f x))
    (hf : ∀ C : ℝ, 1 < C → ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z))
    (hfin : μH[k] S < ∞) (hL : 0 < L)
    (hlim : Tendsto (fun r : ℝ => ((μH[k].restrict S) (ball x r)).toReal / r ^ k)
        (𝓝[>] 0) (𝓝 L))
    (hex : ∀ p q : ℚ, ∀ m : ℕ, x ∈ radialSet k p q m (μH[k].restrict S) →
       dimensional_upper_density
        (Hs_restrict k (S \ radialSet k p q m (μH[k].restrict S))) k x = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let ν := ((μH[k].restrict S).restrict Ω).map f
    ∃ d r₀ : ℝ, 0 < d ∧ 0 < r₀ ∧ ∃ B : Set (E n), f x ∈ B ∧
      (∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
        ENNReal.ofReal (t * d * ρ ^ k) ≤ ν (closedBall y ρ) ∧
        ν (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ k)) ∧
      ∀ γ : ℝ≥0∞, 0 < γ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ν (closedBall (f x) ρ \ B) ≤ γ * ν (closedBall (f x) ρ) := by
  let μ := μH[k].restrict S
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  let ν := (μ.restrict Ω).map f
  have hm : AEMeasurable f (μ.restrict Ω) := hfm.aemeasurable hmΩ
  obtain ⟨p,q,C,hp,hq,hC,htC⟩ := choice_constants ht ht' hL k
  have hC0 := zero_lt_one.trans hC
  have hq0 := hL.trans hq
  obtain ⟨m,hxm⟩ := find_radial hlim hp hq
  let A := radialSet k p q m μ
  have hbad := hex p q m hxm
  obtain ⟨a,ha,hb⟩ := compare_balls hΩ hback hC (hf C hC)
  let d := (q : ℝ) * C^k
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt
    (show (0:ℝ) < min a ((1 / ((m:ℝ)+1)) / C) by positivity)
  let r₀ := 1/((j:ℝ)+1)
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  let B := goodSet k (t*d) d j ν
  have hB : MeasurableSet B := (isClosed_goodSet _ _ _ _ _).measurableSet
  have hi : ∀ y ∈ A, y ∈ ball x a → f y ∈ B := by
    intro y hy hy' r hr hr'
    have hr1 : r < a := hr'.trans (lt_min_iff.mp hj).1
    have hr2 : C*r < 1 / ((m:ℝ)+1) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC0).mp (hr'.trans (lt_min_iff.mp hj).2)
    have hr3 : r/C < 1 / ((m:ℝ)+1) :=
      (div_le_self hr.le hC.le).trans_lt ((lt_mul_of_one_lt_left hr hC).trans hr2)
    obtain ⟨h1,h2⟩ := hb y hy' r hr hr1
    change ENNReal.ofReal (t * d * r^k) ≤ (μ.restrict Ω).map f (closedBall (f y) r) ∧
      (μ.restrict Ω).map f (closedBall (f y) r) ≤ ENNReal.ofReal (d * r^k)
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_closedBall, Measure.restrict_apply' hmΩ]
    constructor
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (((hy (r/C) (by positivity) hr3).1).trans
        (measure_mono h1))
      rw [Real.div_rpow hr.le hC0.le, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < C^k)]
      calc
        _ = (t * d * C^k) * r^k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htC (by positivity)
    · refine (measure_mono h2).trans ((hy (C*r) (by positivity) hr2).2.trans_eq ?_)
      rw [Real.mul_rpow hC0.le hr.le, ← mul_assoc]
  have hxB := hi x hxm (mem_ball_self ha)
  refine ⟨d,r₀,hd,hr₀,B,hxB,fun y hy => hy,fun γ hγ => ?_⟩
  obtain ⟨b,_,hb0,hbγ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hγ
  have hb' := ENNReal.ofReal_pos.mp hb0
  have hsmall := outside_small hbad hC0 (show 0 < b * (t*d) by positivity)
  filter_upwards [hsmall, Ioo_mem_nhdsGT (lt_min hr₀ (show 0 < a / C by positivity))]
    with r hsmall' hr
  have hr1 : r < r₀ := (lt_min_iff.mp hr.2).1
  have hr2 : r < a := hr1.trans (lt_min_iff.mp hj).1
  have hsub : f ⁻¹' (closedBall (f x) r \ B) ∩ Ω ⊆ closedBall x (C*r) \ A := by
    rintro z ⟨⟨hz,hn⟩,hzΩ⟩
    have hx := (hb x (mem_ball_self ha) r hr.1 hr2).2 ⟨hz,hzΩ⟩
    refine ⟨hx, fun hzA => hn (hi z hzA (closedBall_subset_ball ?_ hx))⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hC0).mp (lt_min_iff.mp hr.2).2
  calc
    ν (closedBall (f x) r \ B) = μ (f ⁻¹' (closedBall (f x) r \ B) ∩ Ω) := by
      rw [show ν = (μ.restrict Ω).map f from rfl,
        Measure.map_apply_of_aemeasurable hm (measurableSet_closedBall.diff hB),
        Measure.restrict_apply' hmΩ]
    _ ≤ μ (closedBall x (C*r) \ A) := measure_mono hsub
    _ = μH[k] (closedBall x (C*r) ∩ (S \ A)) := by
      have hA : MeasurableSet A := (isClosed_radialSet _ _ _ _ _).measurableSet
      unfold μ
      rw [Measure.restrict_apply (measurableSet_closedBall.diff hA)]
      congr 1
      exact Set.ext fun _ => by simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    _ ≤ ENNReal.ofReal (b * (t*d) * r^k) := hsmall'
    _ = ENNReal.ofReal b * ENNReal.ofReal (t*d*r^k) := by rw [mul_assoc b, ENNReal.ofReal_mul hb'.le]
    _ ≤ γ * ν (closedBall (f x) r) := mul_le_mul' hbγ.le (hxB r hr.1 hr1).1

end
end OMA.Transfer

namespace OMA.Transfer

-- 对每个 t < 1 构造上下密度比至少为 t 的稠密点集，取 t 趋于 1。
theorem all_uniform {n : ℕ} {a : E n} {ν : Measure (E n)} [IsFiniteMeasure ν]
    {k : ℝ} (hk : 0 < k)
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      ∃ d r₀ : ℝ, 0 < d ∧ 0 < r₀ ∧ ∃ B : Set (E n), a ∈ B ∧
      (∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
        ENNReal.ofReal (t * d * ρ ^ k) ≤ ν (closedBall y ρ) ∧
        ν (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ k)) ∧
      ∀ γ : ℝ≥0∞, 0 < γ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ν (closedBall a ρ \ B) ≤ γ * ν (closedBall a ρ)) :
    (∃ τ, IsTangentMeasure ν τ a) ∧
    ∀ τ, IsTangentMeasure ν τ a → IsSUniform k τ := by
  have hr : ν.Regular := inferInstance
  constructor
  · obtain ⟨d,r,hd,hr',B,ha,hb,_⟩ := h (1/2) (by norm_num) (by norm_num)
    have hm := mem_support_of_ball_lower_bound (by positivity : 0 < 1/2*d) hr'
      (fun ρ hρ hρ' => (hb a ha ρ hρ hρ').1)
    have hdbl := limsup_ball_ratio_lt_top_of_ball_bounds_at (by positivity : 0 < 1/2*d) hd hr'
      (fun ρ hρ hρ' => (hb a ha ρ hρ hρ').2)
      (fun ρ hρ hρ' => (hb a ha ρ hρ hρ').1)
    obtain ⟨_,τ,_,hτ,_⟩ := exists_subseq_blowUp_weaklyConverges_tangentMeasure ν hr a hm hdbl
      (fun i => 1 / ((i:ℝ)+1)) (fun i => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨τ,hτ⟩
  intro τ hτ
  let θ := fun i : ℕ => 1 - (1/2) / ((i:ℝ)+1)
  have hθ (i : ℕ) : 1/2 ≤ θ i := by
    unfold θ
    linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1/2) (show (1:ℝ) ≤ i+1 by simp)]
  have ht : Tendsto (fun i => ENNReal.ofReal (θ i)) atTop (𝓝 1) := by
    have ht0 := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := (1/2:ℝ)) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa [θ, Function.comp_def, div_eq_mul_inv] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht0
  obtain ⟨c,hc,hc',hcB⟩ := exists_uniform_constant_of_tendsto (s := k) hτ.1 hτ.2.1
    (by norm_num : (0:ℝ) < 1/2) hθ ht (fun i => by
      have hp : 0 < θ i := lt_of_lt_of_le (by norm_num) (hθ i)
      have he : θ i < 1 := sub_lt_self _ (by positivity)
      obtain ⟨d,r,hd,hr',B,ha,hb,hden⟩ := h (θ i) hp he
      exact tangent_ball_bounds_of_density_point hd hp hr' ν hr hb ha hden τ hτ)
  refine ⟨hk,hτ.1,hτ.2.1,c.toReal,ENNReal.toReal_pos hc.ne' hc',fun y hy r hr => ?_⟩
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc']
  obtain ⟨hl,hu⟩ := hcB y hy r hr
  rw [one_mul] at hl
  exact le_antisymm hu hl

end OMA.Transfer

end
-- Preiss.Density.Defs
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
end Preiss
end

section
open MeasureTheory Metric Filter Set Topology OMA.S_mo_377580
open scoped ENNReal NNReal MeasureTheory

namespace OMA.Transfer
section
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {x : X} {f : X → E n} {Ω : Set X}
theorem compare_patch (hΩ : Ω ∈ 𝓝 x)
    (hback : ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 (f x), ∀ y ∈ Ω, f y ∈ W → y ∈ U)
    {C : ℝ} (hC : 1 < C)
    (hf : ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z)) :
    ∃ d > 0, ∀ y ∈ ball x d, ∀ r : ℝ, 0 < r → r < d →
      closedBall y (r/C) ⊆ f ⁻¹' closedBall (f y) r ∩ Ω ∧
      f ⁻¹' closedBall (f y) r ∩ Ω ⊆ closedBall y (C*r) := by
  obtain ⟨s,hs,h⟩ := hf
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs hΩ)
  have h0 : 0 < C := by linarith
  obtain ⟨W,hW,hw⟩ := hback s hs
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hW
  let d := min a b / (4 * (C + 1))
  have hd : 0 < d := by unfold d; positivity
  have hd' : 4 * (C+1) * d ≤ a := by unfold d; rw [mul_div_cancel₀ _ (by positivity : 4 * (C + 1) ≠ 0)]; exact min_le_left _ _
  have hd2 : 4 * (C+1) * d ≤ b := by unfold d; rw [mul_div_cancel₀ _ (by positivity : 4 * (C + 1) ≠ 0)]; exact min_le_right _ _
  have hsx := (hsub (mem_ball_self ha)).1
  refine ⟨d, hd, fun y hy r hr hr' => ?_⟩
  rw [mem_ball] at hy
  have hsy := (hsub (mem_ball.mpr (show dist y x < a by nlinarith))).1
  constructor
  · intro z hz
    rw [mem_closedBall] at hz
    have hz' : dist z y * C ≤ r := (le_div_iff₀ h0).mp hz
    have hz'' : dist z y ≤ r := by nlinarith [dist_nonneg (x := z) (y := y)]
    have hzΩ := hsub (mem_ball.mpr (show dist z x < a by
      nlinarith [dist_triangle z y x]))
    exact ⟨mem_closedBall.mpr ((h z hzΩ.1 y hsy).1.trans (by rwa [mul_comm])), hzΩ.2⟩
  · rintro z ⟨hz,hzΩ⟩
    have hzy : dist (f z) (f y) ≤ r := mem_closedBall.mp hz
    have hzx : z ∈ s := by
      apply hw z hzΩ
      apply hb'
      rw [mem_ball]
      nlinarith [dist_triangle (f z) (f y) (f x), (h y hsy x hsx).1]
    exact mem_closedBall.mpr ((h z hzx y hsy).2.trans
      (mul_le_mul_of_nonneg_left hzy h0.le))

set_option maxHeartbeats 900000 in
theorem transfer_patch {S : Set X} {k L : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (hmΩ : MeasurableSet Ω) (hfm : ContinuousOn f Ω)
    (hback : ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 (f x), ∀ y ∈ Ω, f y ∈ W → y ∈ U)
    (hf : ∀ C : ℝ, 1 < C → ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z))
    (hfin : μH[k] S < ∞) (hL : 0 < L)
    (hlim : Tendsto (fun r : ℝ => ((μH[k].restrict S) (ball x r)).toReal / r ^ k)
        (𝓝[>] 0) (𝓝 L))
    (hex : ∀ p q : ℚ, ∀ m : ℕ, x ∈ radialSet k p q m (μH[k].restrict S) →
       dimensional_upper_density
        (Hs_restrict k (S \ radialSet k p q m (μH[k].restrict S))) k x = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    let ν := ((μH[k].restrict S).restrict Ω).map f
    ∃ d r₀ : ℝ, 0 < d ∧ 0 < r₀ ∧ ∃ B : Set (E n), f x ∈ B ∧
      (∀ y ∈ B, ∀ ρ : ℝ, 0 < ρ → ρ < r₀ →
        ENNReal.ofReal (t * d * ρ ^ k) ≤ ν (closedBall y ρ) ∧
        ν (closedBall y ρ) ≤ ENNReal.ofReal (d * ρ ^ k)) ∧
      ∀ γ : ℝ≥0∞, 0 < γ → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ν (closedBall (f x) ρ \ B) ≤ γ * ν (closedBall (f x) ρ) := by
  let μ := μH[k].restrict S
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  let ν := (μ.restrict Ω).map f
  have hm : AEMeasurable f (μ.restrict Ω) := hfm.aemeasurable hmΩ
  obtain ⟨p,q,C,hp,hq,hC,htC⟩ := choice_constants ht ht' hL k
  have hC0 := zero_lt_one.trans hC
  have hq0 := hL.trans hq
  obtain ⟨m,hxm⟩ := find_radial hlim hp hq
  let A := radialSet k p q m μ
  have hbad := hex p q m hxm
  obtain ⟨a,ha,hb⟩ := compare_patch hΩ hback hC (hf C hC)
  let d := (q : ℝ) * C^k
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt
    (show (0:ℝ) < min a ((1 / ((m:ℝ)+1)) / C) by positivity)
  let r₀ := 1/((j:ℝ)+1)
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  let B := goodSet k (t*d) d j ν
  have hB : MeasurableSet B := (isClosed_goodSet _ _ _ _ _).measurableSet
  have hi : ∀ y ∈ A, y ∈ ball x a → f y ∈ B := by
    intro y hy hy' r hr hr'
    have hr1 : r < a := hr'.trans (lt_min_iff.mp hj).1
    have hr2 : C*r < 1 / ((m:ℝ)+1) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC0).mp (hr'.trans (lt_min_iff.mp hj).2)
    have hr3 : r/C < 1 / ((m:ℝ)+1) :=
      (div_le_self hr.le hC.le).trans_lt ((lt_mul_of_one_lt_left hr hC).trans hr2)
    obtain ⟨h1,h2⟩ := hb y hy' r hr hr1
    change ENNReal.ofReal (t * d * r^k) ≤ (μ.restrict Ω).map f (closedBall (f y) r) ∧
      (μ.restrict Ω).map f (closedBall (f y) r) ≤ ENNReal.ofReal (d * r^k)
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_closedBall, Measure.restrict_apply' hmΩ]
    constructor
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (((hy (r/C) (by positivity) hr3).1).trans
        (measure_mono h1))
      rw [Real.div_rpow hr.le hC0.le, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < C^k)]
      calc
        _ = (t * d * C^k) * r^k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htC (by positivity)
    · refine (measure_mono h2).trans ((hy (C*r) (by positivity) hr2).2.trans_eq ?_)
      rw [Real.mul_rpow hC0.le hr.le, ← mul_assoc]
  have hxB := hi x hxm (mem_ball_self ha)
  refine ⟨d,r₀,hd,hr₀,B,hxB,fun y hy => hy,fun γ hγ => ?_⟩
  obtain ⟨b,_,hb0,hbγ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hγ
  have hb' := ENNReal.ofReal_pos.mp hb0
  have hsmall := outside_small hbad hC0 (show 0 < b * (t*d) by positivity)
  filter_upwards [hsmall, Ioo_mem_nhdsGT (lt_min hr₀ (show 0 < a / C by positivity))]
    with r hsmall' hr
  have hr1 : r < r₀ := (lt_min_iff.mp hr.2).1
  have hr2 : r < a := hr1.trans (lt_min_iff.mp hj).1
  have hsub : f ⁻¹' (closedBall (f x) r \ B) ∩ Ω ⊆ closedBall x (C*r) \ A := by
    rintro z ⟨⟨hz,hn⟩,hzΩ⟩
    have hx := (hb x (mem_ball_self ha) r hr.1 hr2).2 ⟨hz,hzΩ⟩
    refine ⟨hx, fun hzA => hn (hi z hzA (closedBall_subset_ball ?_ hx))⟩
    rw [mul_comm]
    exact (lt_div_iff₀ hC0).mp (lt_min_iff.mp hr.2).2
  calc
    ν (closedBall (f x) r \ B) = μ (f ⁻¹' (closedBall (f x) r \ B) ∩ Ω) := by
      rw [show ν = (μ.restrict Ω).map f from rfl,
        Measure.map_apply_of_aemeasurable hm (measurableSet_closedBall.diff hB),
        Measure.restrict_apply' hmΩ]
    _ ≤ μ (closedBall x (C*r) \ A) := measure_mono hsub
    _ = μH[k] (closedBall x (C*r) ∩ (S \ A)) := by
      have hA : MeasurableSet A := (isClosed_radialSet _ _ _ _ _).measurableSet
      unfold μ
      rw [Measure.restrict_apply (measurableSet_closedBall.diff hA)]
      congr 1
      exact Set.ext fun _ => by simp only [mem_inter_iff, Set.mem_sdiff]; tauto
    _ ≤ ENNReal.ofReal (b * (t*d) * r^k) := hsmall'
    _ = ENNReal.ofReal b * ENNReal.ofReal (t*d*r^k) := by rw [mul_assoc b, ENNReal.ofReal_mul hb'.le]
    _ ≤ γ * ν (closedBall (f x) r) := mul_le_mul' hbγ.le (hxB r hr.1 hr1).1

end
end OMA.Transfer

namespace OMA.Transfer
variable {n m : ℕ} {ν : Measure (E n)} {y : E n}

theorem density_bounds {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (d * r^m) ≤ ν (closedBall y r) ∧
      ν (closedBall y r) ≤ ENNReal.ofReal (e * r^m)) :
    ENNReal.ofReal (d / 2^m) ≤ dimensional_lower_density ν.toOuterMeasure m y ∧
    dimensional_upper_density ν.toOuterMeasure m y ≤ ENNReal.ofReal (e / 2^m) := by
  have hh : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (d / 2 ^ m) ≤ dimensional_density_ratio ν.toOuterMeasure m y r ∧
      dimensional_density_ratio ν.toOuterMeasure m y r ≤ ENNReal.ofReal (e / 2 ^ m) := by
    filter_upwards [h,self_mem_nhdsWithin] with r h₁ hr
    change 0 < r at hr
    rw [dimensional_density_ratio_closedBall _ _ _ hr.le, Real.rpow_natCast]
    have hp : ENNReal.ofReal ((2*r)^m) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp) (Or.inl ENNReal.ofReal_ne_top),
        ENNReal.div_le_iff_le_mul (Or.inl hp) (Or.inl ENNReal.ofReal_ne_top)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_pow, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0),
      div_mul_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)]
    exact h₁
  exact ⟨le_liminf_of_le (h := hh.mono fun _ h => h.1),
    limsup_le_of_le (h := hh.mono fun _ h => h.2)⟩

theorem squeeze_density
    (h : ∀ t : ℝ, 0 < t → t < 1 → ∃ d : ℝ, 0 < d ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (t * d * r^m) ≤ ν (closedBall y r) ∧
        ν (closedBall y r) ≤ ENNReal.ofReal (d * r^m)) :
    Preiss.HasPositiveFiniteDensityAt m ν y := by
  obtain ⟨d,hd,hb⟩ := h (1/2) (by norm_num) (by norm_num)
  obtain ⟨hl,hu⟩ := density_bounds (by positivity : 0 < 1/2*d) hd hb
  refine ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le hl,
    le_antisymm (lower_le_upper_density _ _) ?_, hu.trans_lt ENNReal.ofReal_lt_top⟩
  let b := dimensional_upper_density ν.toOuterMeasure m y
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal t * b) (𝓝[<] 1) (𝓝 b) := by
    have hn : b ≠ ⊤ := (hu.trans_lt ENNReal.ofReal_lt_top).ne
    have ht : Continuous (fun t : ℝ => ENNReal.ofReal t * b) :=
      (ENNReal.continuous_mul_const hn).comp ENNReal.continuous_ofReal
    simpa using (ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  obtain ⟨a,ha,hb'⟩ := h t ht.1 ht.2
  obtain ⟨h₁,h₂⟩ := density_bounds (mul_pos ht.1 ha) ha hb'
  refine (mul_le_mul' le_rfl h₂).trans ?_
  rw [← ENNReal.ofReal_mul ht.1.le, ← mul_div_assoc]
  exact h₁
end OMA.Transfer

end

section

/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license.
改写 Mathlib.Topology.VectorBundle.Riemannian 的两个局部范数引理，允许坐标中心和考察点不同。
-/
namespace OMA.Moving
section
open Bundle ContinuousLinearMap Filter
open scoped Topology
variable
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

variable [h : IsContinuousRiemannianBundle F E]

private theorem norm_estimate {B Y : Type*} [TopologicalSpace B] [NormedAddCommGroup Y]
    {x : B} {g : B → Y} (h : ContinuousAt g x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y in 𝓝 x, ‖g y - g x‖ ≤ δ ∧ ‖g x - g y‖ ≤ δ := by
  have ht : Tendsto (fun y => ‖g y - g x‖) (𝓝 x) (𝓝 ‖g x - g x‖) :=
    (h.tendsto.sub tendsto_const_nhds).norm
  filter_upwards [ht.eventually_lt_const (by simpa using hd)] with y hy
  exact ⟨hy.le, by rw [norm_sub_rev]; exact hy.le⟩

variable (F E)
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma eventually_norm_symmL_trivializationAt_self_comp_lt (a x : B) (h'x : x ∈ (trivializationAt F E a).baseSet) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ‖((trivializationAt F E a).symmL ℝ x)
      ∘L ((trivializationAt F E a).continuousLinearMapAt ℝ y)‖ < r := by
  obtain ⟨r', hr', r'r⟩ : ∃ r', 1 < r' ∧ r' < r := exists_between hr
  let G := (trivializationAt F E a).continuousLinearEquivAt ℝ x h'x
  let C := (‖(G : E x →L[ℝ] F)‖) ^ 2
  
  
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ, 0 < δ ∧ (r' ^ 2)⁻¹ < 1 - δ * C := by
    have A : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have B : Tendsto (fun δ ↦ 1 - δ * C) (𝓝[>] 0) (𝓝 (1 - 0 * C)) := by
      apply tendsto_inf_left
      exact tendsto_const_nhds.sub (tendsto_id.mul tendsto_const_nhds)
    have B' : ∀ᶠ δ in 𝓝[>] 0, (r' ^ 2)⁻¹ < 1 - δ * C := by
      apply (tendsto_order.1 B).1
      simpa using inv_lt_one_of_one_lt₀ (by nlinarith)
    exact (A.and B').exists
  rcases h.exists_continuous with ⟨g, g_cont, hg⟩
  let g' : B → F →L[ℝ] F →L[ℝ] ℝ := fun y ↦
    inCoordinates F E (F →L[ℝ] ℝ) (fun x ↦ E x →L[ℝ] ℝ) a y a y (g y)
  have hg' : ContinuousAt g' x := by
    have W := g_cont.continuousAt (x := x)
    let T := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) a
    have hx : TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x) ∈ T.source :=
      ⟨h'x, h'x, Set.mem_univ _⟩
    exact ((T.tendsto_nhds_iff hx).mp W).2
  have hg₀ := norm_estimate (Y := F →L[ℝ] F →L[ℝ] ℝ) (g := g') hg' δpos
  filter_upwards [hg₀, (trivializationAt F E a).open_baseSet.mem_nhds h'x] with y hy h'y
  have := hy.2
  apply (opNorm_le_bound _ (by linarith) (fun v ↦ ?_)).trans_lt r'r
  let w := (trivializationAt F E a).continuousLinearMapAt ℝ y v
  suffices ‖((trivializationAt F E a).symmL ℝ x) w‖ ^ 2 ≤ r' ^ 2 * ‖v‖ ^ 2 from
    le_of_sq_le_sq (by simpa [mul_pow]) (by positivity)
  simp only [Trivialization.symmL_apply, h'x,
    ← real_inner_self_eq_norm_sq, hg]
  have hgy : g y v v = g' y w w := by
    rw [inCoordinates_apply_eq₂ h'y h'y (Set.mem_univ _)]
    have A : ((trivializationAt F E a).symm y)
       ((trivializationAt F E a).linearMapAt ℝ y v) = v := by
      convert! ((trivializationAt F E a).continuousLinearEquivAt ℝ _ h'y).symm_apply_apply v
      simp [Trivialization.coe_continuousLinearEquivAt_eq _ h'y]
    simp [A, w]
  have hgx : g x ((trivializationAt F E a).symm x w) ((trivializationAt F E a).symm x w) =
      g' x w w := by
    rw [inCoordinates_apply_eq₂ h'x h'x (Set.mem_univ _)]
    simp
  rw [hgx, hgy]
  have : g' x w w ≤ δ * C * g' x w w + g' y w w := calc
        g' x w w
    _ = (g' x - g' y) w w + g' y w w := by simp
    _ ≤ ‖g' x - g' y‖ * ‖w‖ * ‖w‖ + g' y w w := by
      grw [← le_opNorm₂, ← Real.le_norm_self]
    _ ≤ δ * ‖w‖ ^ 2 + g' y w w := by
      rw [pow_two, mul_assoc]; gcongr
    _ ≤ δ * (‖(G : E x →L[ℝ] F)‖ * ‖G.symm w‖) ^ 2 + g' y w w := by
      grw [← le_opNorm]
      simp
    _ = δ * C * ‖G.symm w‖ ^ 2 + g' y w w := by ring
    _ = δ * C * g x (G.symm w) (G.symm w) + g' y w w := by simp [← hg]
    _ = δ * C * g' x w w + g' y w w := by
      rw [← hgx]; rfl
  have : (1 - δ * C) * g' x w w ≤ g' y w w := by linarith
  rw [← (le_div_iff₀' (lt_of_le_of_lt (by positivity) hδ)), div_eq_inv_mul] at this
  grw [this]
  gcongr
  · rw [← hgy, ← hg, real_inner_self_eq_norm_sq]
    positivity
  · exact inv_le_of_inv_le₀ (by positivity) hδ.le
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
lemma eventually_norm_symmL_trivializationAt_comp_self_lt (a x : B) (h'x : x ∈ (trivializationAt F E a).baseSet) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ‖((trivializationAt F E a).symmL ℝ y)
      ∘L ((trivializationAt F E a).continuousLinearMapAt ℝ x)‖ < r := by
  obtain ⟨r', hr', r'r⟩ : ∃ r', 1 < r' ∧ r' < r := exists_between hr
  let G := (trivializationAt F E a).continuousLinearEquivAt ℝ x h'x
  let C := (‖(G : E x →L[ℝ] F)‖) ^ 2
  
  
  obtain ⟨δ, δpos, h'δ⟩ : ∃ δ, 0 < δ ∧ (1 + δ * C) < r' ^ 2 := by
    have A : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have B : Tendsto (fun δ ↦ 1 + δ * C) (𝓝[>] 0) (𝓝 (1 + 0 * C)) := by
      apply tendsto_inf_left
      exact tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    have B' : ∀ᶠ δ in 𝓝[>] 0, 1 + δ * C < r' ^ 2 := by
      apply (tendsto_order.1 B).2
      simpa using hr'.trans_le (le_abs_self _)
    exact (A.and B').exists
  rcases h.exists_continuous with ⟨g, g_cont, hg⟩
  let g' : B → F →L[ℝ] F →L[ℝ] ℝ := fun y ↦
    inCoordinates F E (F →L[ℝ] ℝ) (fun x ↦ E x →L[ℝ] ℝ) a y a y (g y)
  have hg' : ContinuousAt g' x := by
    have W := g_cont.continuousAt (x := x)
    let T := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) a
    have hx : TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x) ∈ T.source :=
      ⟨h'x, h'x, Set.mem_univ _⟩
    exact ((T.tendsto_nhds_iff hx).mp W).2
  have hg₀ := norm_estimate (Y := F →L[ℝ] F →L[ℝ] ℝ) (g := g') hg' δpos
  filter_upwards [hg₀, (trivializationAt F E a).open_baseSet.mem_nhds h'x] with y hy h'y
  have := hy.1
  apply (opNorm_le_bound _ (by linarith) (fun v ↦ ?_)).trans_lt r'r
  let w := (trivializationAt F E a).continuousLinearMapAt ℝ x v
  suffices ‖((trivializationAt F E a).symmL ℝ y) w‖ ^ 2 ≤ r' ^ 2 * ‖v‖ ^ 2 from
    le_of_sq_le_sq (by simpa [mul_pow]) (by positivity)
  simp only [Trivialization.symmL_apply, h'y, ← real_inner_self_eq_norm_sq, hg]
  have hgx : g x v v = g' x w w := by
    rw [inCoordinates_apply_eq₂ h'x h'x (Set.mem_univ _)]
    have A : ((trivializationAt F E a).symm x)
       ((trivializationAt F E a).linearMapAt ℝ x v) = v := by
      convert! ((trivializationAt F E a).continuousLinearEquivAt ℝ _ h'x).symm_apply_apply v
      simp [Trivialization.coe_continuousLinearEquivAt_eq _ h'x]
    simp [A, w]
  have hgy : g y ((trivializationAt F E a).symm y w) ((trivializationAt F E a).symm y w)
      = g' y w w := by
    rw [inCoordinates_apply_eq₂ h'y h'y (Set.mem_univ _)]
    simp
  rw [hgx, hgy]
  calc g' y w w
    _ = (g' y - g' x) w w + g' x w w := by simp
    _ ≤ ‖g' y - g' x‖ * ‖w‖ * ‖w‖ + g' x w w := by
      grw [← le_opNorm₂, ← Real.le_norm_self]
    _ ≤ δ * ‖w‖ ^ 2 + g' x w w := by
      rw [pow_two, mul_assoc]; gcongr
    _ ≤ δ * (‖(G : E x →L[ℝ] F)‖ * ‖G.symm w‖) ^ 2 + g' x w w := by
      grw [← le_opNorm]
      simp
    _ = δ * C * ‖G.symm w‖ ^ 2 + g' x w w := by ring
    _ = δ * C * g x (G.symm w) (G.symm w) + g' x w w := by simp [← hg]
    _ = δ * C * g' x w w + g' x w w := by
      congr
      rw [inCoordinates_apply_eq₂ h'x h'x (Set.mem_univ _)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_coe, id_eq, w]
      rfl
    _ = (1 + δ * C) * g' x w w := by ring
    _ ≤ r' ^ 2 * g' x w w := by
      gcongr
      rw [← hgx, ← hg, real_inner_self_eq_norm_sq]
      positivity

end
end OMA.Moving


open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal NNReal Manifold MeasureTheory Topology
open OMA.S_mo_377580

namespace OMA.Fixed
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type} [MetricSpace M] [ChartedSpace F M]

-- 在切空间中将坐标中心的内积固定。对正向和反向的平凡化同时估计。
set_option maxHeartbeats 1800000 in
theorem distortion (I : ModelWithCorners ℝ F F) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle F (fun x : M => TangentSpace I x)]
    (a x : M) (hxa : x ∈ (chartAt F a).source) (L : TangentSpace I x ≃ₗᵢ[ℝ] F) :
    ∃ U : F ≃L[ℝ] F, ∀ C : ℝ≥0, 1 < C →
      ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
        ‖U (mfderiv% (extChartAt I a) y v)‖ₑ ≤ C * ‖v‖ₑ ∧
        ‖v‖ₑ ≤ C * ‖U (mfderiv% (extChartAt I a) y v)‖ₑ := by
  let T := trivializationAt F (TangentSpace I) a
  have hx : x ∈ T.baseSet := hxa
  let G := T.continuousLinearEquivAt ℝ x hx
  refine ⟨G.symm.trans L.toContinuousLinearEquiv, ?_⟩
  intro C hC
  have hC' : 1 < (C : ℝ) := by exact_mod_cast hC
  filter_upwards [@Moving.eventually_norm_symmL_trivializationAt_self_comp_lt
      M _ F _ _ (TangentSpace I (M := M)) _ (fun b => inferInstanceAs (NormedAddCommGroup (TangentSpace I b)))
      (fun b => inferInstanceAs (InnerProductSpace ℝ (TangentSpace I b))) _ _ _ a x hxa _ hC',
    @Moving.eventually_norm_symmL_trivializationAt_comp_self_lt
      M _ F _ _ (TangentSpace I (M := M)) _ (fun b => inferInstanceAs (NormedAddCommGroup (TangentSpace I b)))
      (fun b => inferInstanceAs (InnerProductSpace ℝ (TangentSpace I b))) _ _ _ a x hxa _ hC',
    (chartAt F a).open_source.mem_nhds hxa, T.open_baseSet.mem_nhds hx] with y h1 h2 hy hy'
  intro v
  have he : (T.continuousLinearEquivAt ℝ y hy') v = (mfderiv% (extChartAt I a) y) v := by
    rw [Trivialization.coe_continuousLinearEquivAt_eq]
    exact congrArg (fun f : TangentSpace I y →L[ℝ] F => f v)
      (TangentBundle.continuousLinearMapAt_trivializationAt hy)
  change ‖L (G.symm _)‖ₑ ≤ _ ∧ _ ≤ _ * ‖L (G.symm _)‖ₑ
  rw [L.enorm_map, ← he]
  let H := T.continuousLinearEquivAt ℝ y hy'
  have bd {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
      [NormedSpace ℝ X] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (h : ‖A‖ < C) (u : X) :
      ‖A u‖ₑ ≤ C * ‖u‖ₑ := by
    apply (A.le_opENorm u).trans
    gcongr
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp h.le)
  constructor
  · have b : ‖(G.symm : F →L[ℝ] TangentSpace I x) ∘L (H : TangentSpace I y →L[ℝ] F)‖ < C := by
      unfold G H
      rw [Trivialization.symm_continuousLinearEquivAt_eq', Trivialization.coe_continuousLinearEquivAt_eq']
      exact h1
    exact bd _ b v
  · have b : ‖(H.symm : F →L[ℝ] TangentSpace I y) ∘L (G : TangentSpace I x →L[ℝ] F)‖ < C := by
      unfold H G
      rw [Trivialization.symm_continuousLinearEquivAt_eq', Trivialization.coe_continuousLinearEquivAt_eq']
      exact h2
    have h := bd _ b (G.symm (H v))
    change ‖H.symm (G (G.symm (H v)))‖ₑ ≤ _ at h
    rw [G.apply_symm_apply, H.symm_apply_apply] at h
    exact h
end
end OMA.Fixed

namespace OMA.Fixed
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type} [MetricSpace M] [ChartedSpace F M]
  {I : ModelWithCorners ℝ F F} [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

-- 通过两条路径的速度逐点比较长度。路径积分的写法参考 Mathlib
-- Geometry.Manifold.Riemannian.Basic (Sébastien Gouëzel, 2025, Apache 2.0)。
set_option maxHeartbeats 1800000 in
theorem compareLength (x : M) (U : F ≃L[ℝ] F) (C : ℝ≥0)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hs : MapsTo γ (Icc 0 1) (chartAt F x).source)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      ‖U (mfderiv% (extChartAt I x) (γ t) v)‖ₑ ≤ C * ‖v‖ₑ ∧
      ‖v‖ₑ ≤ C * ‖U (mfderiv% (extChartAt I x) (γ t) v)‖ₑ) :
    let δ := U ∘ extChartAt I x ∘ γ
    edist (δ 0) (δ 1) ≤ C * pathELength I γ 0 1 ∧
    pathELength I γ 0 1 ≤ C * ∫⁻ t in Icc (0 : ℝ) 1, ‖fderivWithin ℝ δ (Icc 0 1) t 1‖ₑ := by
  let η := extChartAt I x ∘ γ
  let δ := U ∘ η
  have hη : ContDiffOn ℝ 1 η (Icc 0 1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp hγ hs
  have hδ : ContDiffOn ℝ 1 δ (Icc 0 1) := U.contDiff.comp_contDiffOn hη
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      fderivWithin ℝ δ (Icc 0 1) t 1 =
      U (mfderiv% (extChartAt I x) (γ t) (mfderiv[Icc 0 1] γ t 1)) := by
    have hu := uniqueDiffOn_Icc zero_lt_one t ht
    have he : mfderiv[Icc 0 1] η t =
        (mfderiv% (extChartAt I x) (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
      apply mfderiv_comp_mfderivWithin
      · exact mdifferentiableAt_extChartAt (hs ht)
      · exact hγ.mdifferentiableOn one_ne_zero t ht
      · rwa [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    rw [mfderivWithin_eq_fderivWithin] at he
    unfold δ
    rw [fderiv_comp_fderivWithin _ U.differentiable.differentiableAt
      (hη.differentiableOn one_ne_zero t ht) hu, U.fderiv]
    exact congrArg U (congr($he 1))
  change edist (δ 0) (δ 1) ≤ _ ∧ _ ≤ _ * ∫⁻ t in Icc (0 : ℝ) 1, ‖fderivWithin ℝ δ (Icc 0 1) t 1‖ₑ
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  constructor
  · rw [edist_comm, edist_eq_enorm_sub]
    apply (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hδ zero_le_one).trans
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [← fderivWithin_derivWithin, hv t ht]
    exact (h t ht _).1
  · apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    rw [hv t ht]
    exact (h t ht _).2

end
end OMA.Fixed

namespace OMA.Fixed
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type} [MetricSpace M] [ChartedSpace F M]
  {I : ModelWithCorners ℝ F F} [I.Boundaryless] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 1200000 in
theorem chartEst (a x : M) (hxa : x ∈ (chartAt F a).source) (L : TangentSpace I x ≃ₗᵢ[ℝ] F) :
    ∃ U : F ≃L[ℝ] F, ∀ C : ℝ≥0, 1 < C →
      ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        let f := U ∘ extChartAt I a
        edist (f y) (f z) ≤ C * edist y z ∧ edist y z ≤ C * edist (f y) (f z) := by
  obtain ⟨U, hU⟩ := distortion I a x hxa L
  refine ⟨U, fun C hC => ?_⟩
  obtain ⟨d, hd, hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ((chartAt F a).open_source.mem_nhds hxa) (hU C hC))
  let e := extChartAt I a
  let f := U ∘ e
  have hex : x ∈ e.source := by simpa only [e,extChartAt_source] using hxa
  have het := e.map_source hex
  have hg : e.target ∩ e.symm ⁻¹' ball x d ∈ 𝓝 (e x) :=
    inter_mem ((isOpen_extChartAt_target a).mem_nhds het)
      ((continuousAt_extChartAt_symm'' het).preimage_mem_nhds (by rw [e.left_inv hex]; exact ball_mem_nhds x hd))
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp hg
  have hsmall : e ⁻¹' ball (e x) r ∈ 𝓝 x :=
    (continuousAt_extChartAt' hex).preimage_mem_nhds (ball_mem_nhds _ hr)
  refine ⟨_, inter_mem (ball_mem_nhds x (show 0 < d/4 by positivity)) hsmall, ?_⟩
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩
  rw [mem_ball] at hy hz
  constructor
  · by_contra! h
    have hp : 0 < (C : ℝ≥0∞) := ENNReal.coe_pos.mpr (zero_lt_one.trans hC)
    have hlt : riemannianEDist I y z <
        min (ENNReal.ofReal (d/2)) (edist (f y) (f z) / C) := by
      rw [← IsRiemannianManifold.out (I := I)]
      apply lt_min
      · rw [edist_lt_ofReal]
        linarith [dist_triangle_right y z x]
      · rw [ENNReal.lt_div_iff_mul_lt (Or.inl hp.ne') (Or.inl ENNReal.coe_ne_top), mul_comm]
        exact h
    obtain ⟨γ, h0, h1, hs, hlen, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hstay (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ ball x d := by
      have ht' : edist y (γ t) < ENNReal.ofReal (d/2) := by
        rw [IsRiemannianManifold.out (I := I)]
        exact (riemannianEDist_le_pathELength hs.contMDiffOn h0 rfl ht.1).trans_lt
          ((pathELength_mono le_rfl ht.2).trans_lt (lt_min_iff.mp hlen).1)
      rw [edist_lt_ofReal] at ht'
      rw [mem_ball]
      linarith [dist_triangle_left (γ t) x y]
    have hest := (compareLength a U C hs.contMDiffOn (I := I)
      (fun t ht => (hb (hstay t ht)).1) (fun t ht => (hb (hstay t ht)).2)).1
    change edist (f (γ 0)) (f (γ 1)) ≤ _ at hest
    rw [h0,h1] at hest
    have hn := (lt_min_iff.mp hlen).2
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hp.ne') (Or.inl ENNReal.coe_ne_top), mul_comm] at hn
    exact hn.not_ge hest
  · let η := ContinuousAffineMap.lineMap (R := ℝ) (e y) (e z)
    let γ := e.symm ∘ η
    have seg : MapsTo η (Icc 0 1) (e.target ∩ e.symm ⁻¹' ball x d) := by
      rw [mapsTo_iff_image_subset, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
      exact ((convex_ball _ _).segment_subset hy' hz').trans he
    have hη : CMDiff[Icc 0 1] 1 η := by
      rw [contMDiffOn_iff_contDiffOn]
      exact η.contDiff.contDiffOn
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
      (contMDiffOn_extChartAt_symm a).comp hη (fun t ht => (seg ht).1)
    have hest := (compareLength a U C hγ
      (fun t ht => (hb (seg ht).2).1) (fun t ht => (hb (seg ht).2).2)).2
    have ey : y ∈ e.source := by
      unfold e
      rw [extChartAt_source]
      exact (hb (mem_ball.mpr (by linarith : dist y x < d))).1
    have ez : z ∈ e.source := by
      unfold e
      rw [extChartAt_source]
      exact (hb (mem_ball.mpr (by linarith : dist z x < d))).1
    have h0 : γ 0 = y := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, e.left_inv ey]
    have h1 : γ 1 = z := by simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, e.left_inv ez]
    rw [IsRiemannianManifold.out (I := I)]
    refine (riemannianEDist_le_pathELength hγ h0 h1 zero_le_one).trans (hest.trans_eq ?_)
    rw [← lintegral_fderiv_lineMap_eq_edist]
    congr 1
    let δ := ContinuousAffineMap.lineMap (R := ℝ) (f y) (f z)
    have eq : EqOn (U ∘ e ∘ γ) δ (Icc 0 1) := by
      intro t ht
      change U (e (e.symm (η t))) = δ t
      rw [e.right_inv (seg ht).1]
      simp [δ, f, η, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖fderivWithin ℝ (U ∘ e ∘ γ) (Icc 0 1) t 1‖ₑ = ‖fderivWithin ℝ δ (Icc 0 1) t 1‖ₑ
    rw [fderivWithin_congr' eq ht]

end
end OMA.Fixed

namespace OMA.Fixed

set_option maxHeartbeats 1000000 in
theorem nearChart {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M] (a x : M) (hxa : x ∈ (chartAt (E n) a).source) :
    ∃ U : E n ≃L[ℝ] E n, ∀ C : ℝ, 1 < C →
      ∃ s ∈ 𝓝 x, ∀ y ∈ s, ∀ z ∈ s,
        let f := U ∘ extChartAt (𝓡 n) a
        dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z) := by
  let T := trivializationAt (E n) (TangentSpace (𝓡 n) (M := M)) x
  have hx : x ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let G := T.continuousLinearEquivAt ℝ x hx
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    FiniteDimensional.of_injective G.toLinearEquiv.toLinearMap G.injective
  have he : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n :=
    G.toLinearEquiv.finrank_eq.trans (by simp [E])
  let L : TangentSpace (𝓡 n) x ≃ₗᵢ[ℝ] E n :=
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).reindex (finCongr he)).repr
  obtain ⟨U,hU⟩ := chartEst (I := 𝓡 n) a x hxa L
  refine ⟨U, fun C hC => ?_⟩
  lift C to ℝ≥0 using (zero_lt_one.trans hC).le
  obtain ⟨s,hs,h⟩ := hU C (by exact_mod_cast hC)
  refine ⟨s, hs, fun y hy z hz => ?_⟩
  obtain ⟨h1,h2⟩ := h y hy z hz
  constructor
  · simpa [ENNReal.toReal_mul, ← dist_edist] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h1
  · simpa [ENNReal.toReal_mul, ← dist_edist] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h2

end OMA.Fixed

end

section

open Bundle Filter Manifold MeasureTheory Metric Set Preiss
open scoped Bundle ContDiff ENNReal NNReal Manifold MeasureTheory Topology
open OMA.S_mo_377580

namespace OMA

theorem ae_push {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {g : Y → X} {Ω : Set X} {μ : Measure X}
    (hΩ : MeasurableSet Ω) (hf : AEMeasurable f (μ.restrict Ω))
    (hIm : MeasurableSet (f '' Ω)) (hg : AEMeasurable g (((μ.restrict Ω).map f).restrict (f '' Ω)))
    (hgf : ∀ x ∈ Ω, g (f x) = x)
    {p : Y → Prop} (h : ∀ᵐ x ∂(μ.restrict Ω), p (f x)) : ∀ᵐ y ∂(μ.restrict Ω).map f, p y := by
  have hm : ∀ᵐ y ∂(μ.restrict Ω).map f, y ∈ f '' Ω := by
    apply (ae_map_iff (p := fun y => y ∈ f '' Ω) hf hIm).mpr
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact mem_image_of_mem f hx
  rw [Measure.restrict_eq_self_of_ae_mem hm] at hg
  have he : ((μ.restrict Ω).map f).map g = μ.restrict Ω := by
    rw [AEMeasurable.map_map_of_aemeasurable hg hf]
    have ht : g ∘ f =ᵐ[μ.restrict Ω] id := by
      filter_upwards [ae_restrict_mem hΩ] with x hx
      exact hgf x hx
    rw [Measure.map_congr ht,Measure.map_id]
  have hh : ∀ᵐ x ∂((μ.restrict Ω).map f).map g, p (f x) := he.symm ▸ h
  filter_upwards [hm,ae_of_ae_map hg hh] with y hy hgy
  obtain ⟨x,hx,rfl⟩ := hy
  rwa [hgf x hx] at hgy

set_option maxHeartbeats 1600000 in
theorem adapted_chart {n m : ℕ} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {S : Set M} (hS : MeasurableSet S) (hm : 0 < (m : ℝ)) (hf : μH[(m:ℝ)] S < (∞ : ℝ≥0∞))
    (hd : ∀ᵐ x ∂μH[(m:ℝ)].restrict S, ∃ L : ℝ, 0 < L ∧
          Tendsto (fun r : ℝ => ((μH[(m:ℝ)].restrict S) (ball x r)).toReal / r ^ m)
            (𝓝[>] 0) (𝓝 L))
    (a : M) (U : E n ≃L[ℝ] E n) {Ω : Set M}
    (hΩ : IsOpen Ω) (hs : Ω ⊆ (extChartAt (𝓡 n) a).source) :
    let ν := ((μH[(m:ℝ)].restrict S).restrict Ω).map (U ∘ extChartAt (𝓡 n) a)
    ∀ᵐ y ∂ν, ∃ A : E n ≃L[ℝ] E n, HasPositiveFiniteDensityAt m (ν.map A) (A y) ∧
      ∀ τ, IsTangentMeasure (ν.map A) τ (A y) → IsSUniform (m : ℝ) τ := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  let μ := μH[(m:ℝ)].restrict S
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  let e := chartAt (E n) a
  let f := U ∘ e
  let g := e.symm ∘ U.symm
  have hs' : Ω ⊆ e.source := by simpa only [extChartAt_source] using hs
  have hf' : ContinuousOn f Ω := U.continuous.comp_continuousOn (e.continuousOn.mono hs')
  have hI : IsOpen (f '' Ω) := by
    unfold f
    rw [image_comp]
    exact U.isOpenMap _ (e.isOpen_image_of_subset_source hΩ hs')
  have hgf : ∀ x ∈ Ω, g (f x) = x := by
    intro x hx
    simp [g,f,e.left_inv (hs' hx)]
  have hg : ContinuousOn g (f '' Ω) := by
    refine e.continuousOn_symm.comp U.symm.continuous.continuousOn ?_
    rintro _ ⟨x,hx,rfl⟩
    simpa only [f,Function.comp_apply,U.symm_apply_apply] using e.map_source (hs' hx)
  let ν := (μ.restrict Ω).map f
  have hfμ := hf'.aemeasurable (μ := μ) hΩ.measurableSet
  apply ae_push hΩ.measurableSet hfμ hI.measurableSet (hg.aemeasurable hI.measurableSet) hgf
  filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hd,
    ae_restrict_of_ae (Transfer.exceptional hS hm hf)] with x hx hdx hex
  obtain ⟨L,hL,hlim⟩ := hdx
  obtain ⟨V,hV⟩ := Fixed.nearChart (n := n) a x (hs' hx)
  let A := U.symm.trans V
  let F := V ∘ e
  have hback : ∀ s ∈ 𝓝 x, ∃ W ∈ 𝓝 (F x), ∀ z ∈ Ω, F z ∈ W → z ∈ s := by
    intro s hsx
    let G := e.symm ∘ V.symm
    have hG : ContinuousAt G (F x) := by
      apply ContinuousAt.comp _ V.symm.continuous.continuousAt
      apply e.continuousAt_symm
      simpa [F] using e.map_source (hs' hx)
    have hGF (z : M) (hz : z ∈ Ω) : G (F z) = z := by simp [G,F,e.left_inv (hs' hz)]
    refine ⟨G ⁻¹' s, hG.preimage_mem_nhds (by rw [hGF _ hx]; exact hsx), ?_⟩
    intro z hz h
    exact hGF z hz ▸ (show G (F z) ∈ s from h)
  have hFm : ContinuousOn F Ω := V.continuous.comp_continuousOn (e.continuousOn.mono hs')
  have hlim' : Tendsto (fun r : ℝ => (μ (ball x r)).toReal / r ^ (m:ℝ))
        (𝓝[>] 0) (𝓝 L) := by simpa only [μ,Real.rpow_natCast] using hlim
  have hh := fun (t : ℝ) (ht : 0 < t) (ht' : t < 1) =>
    Transfer.transfer_patch (hΩ.mem_nhds hx) hΩ.measurableSet hFm hback hV hf hL hlim' hex ht ht'
  have ha : (ν.map A) = (μ.restrict Ω).map F := by
    unfold ν
    rw [AEMeasurable.map_map_of_aemeasurable A.continuous.measurable.aemeasurable hfμ]
    congr 1
    ext y
    simp [A,f,F]
  have hay : A (f x) = F x := by simp [A,f,F]
  refine ⟨A,?_⟩
  change HasPositiveFiniteDensityAt m (ν.map A) (A (f x)) ∧
    ∀ τ, IsTangentMeasure (ν.map A) τ (A (f x)) → IsSUniform (m : ℝ) τ
  rw [ha,hay]
  refine ⟨Transfer.squeeze_density ?_,(Transfer.all_uniform hm hh).2⟩
  intro t ht ht'
  obtain ⟨d,r,hd,hr,B,hxB,hb,_⟩ := hh t ht ht'
  refine ⟨d,hd,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  simpa only [Real.rpow_natCast] using hb _ hxB ρ hρ.1 hρ.2

end OMA

end

section
open MeasureTheory Filter Metric Set OMA.S_mo_377580
open scoped Topology CompactlySupported ENNReal MeasureTheory
namespace OMA
section
variable {n m : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 650000 in
theorem push_bounds (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E n} {Ω : Set X} (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω)
    {D : ℝ} (hD : 1 < D)
    (hbi : ∀ y ∈ Ω, ∀ z ∈ Ω,
      dist (f y) (f z) ≤ D * dist y z ∧ dist y z ≤ D * dist (f y) (f z))
    (hd : ∀ᵐ x ∂μ, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun r : ℝ => (μ (ball x r)).toReal / r ^ m) (𝓝[>] 0) (𝓝 L)) :
    let ν := (μ.restrict Ω).map f
    ∀ᵐ x ∂ν, ∃ d : ℝ, 0 < d ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (d * r ^ m) ≤ ν (closedBall x r) ∧
      ν (closedBall x r) ≤ ENNReal.ofReal (d * D ^ (2*m+1) * r ^ m) := by
  let ν := (μ.restrict Ω).map f
  have hD0 := zero_lt_one.trans hD
  let d (i : ℚ) := (i : ℝ) / D^m
  let B (i : ℚ) (j : ℕ) := Transfer.radialSet (m:ℝ) (d i) (d i * D^(2*m+1)) j ν
  let G := ⋃ (i : ℚ) (_ : 0 < i) (j : ℕ), B i j
  have hG : MeasurableSet G := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun j => (Transfer.isClosed_radialSet _ _ _ _ _).measurableSet
  have hm : AEMeasurable f (μ.restrict Ω) := hf.aemeasurable hΩ.measurableSet
  have hall : ∀ᵐ y ∂ν, y ∈ G := by
    apply (ae_map_iff (p := fun y => y ∈ G) hm hG).mpr
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    obtain ⟨L,hL,hlim⟩ := hx
    obtain ⟨i,hi,hi'⟩ := exists_rat_btwn (show L/D < L by
      rw [div_lt_iff₀ hD0]; nlinarith)
    have hi0 : 0 < (i:ℝ) := (by positivity : 0 < L/D).trans hi
    have hlim' : Tendsto (fun r : ℝ => (μ (ball x r)).toReal / r ^ (m:ℝ)) (𝓝[>] 0) (𝓝 L) :=
      by simpa only [Real.rpow_natCast] using hlim
    obtain ⟨l,hl⟩ := Transfer.find_radial hlim' hi' ((div_lt_iff₀ hD0).mp hi)
    obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hxΩ)
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt
      (show (0:ℝ) < min a ((1 / ((l:ℝ)+1)) / D) by positivity)
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨by exact_mod_cast hi0,mem_iUnion.mpr ⟨j,?_⟩⟩⟩
    intro r hr hr'
    have hr1 : r < a := hr'.trans (lt_min_iff.mp hj).1
    have hr2 : D*r < 1 / ((l:ℝ)+1) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hD0).mp (hr'.trans (lt_min_iff.mp hj).2)
    have hr3 := (div_le_self hr.le hD.le).trans_lt ((lt_mul_of_one_lt_left hr hD).trans hr2)
    have hb1 : closedBall x (r/D) ⊆ f ⁻¹' closedBall (f x) r ∩ Ω := by
      intro z hz
      have hzΩ := hsub (closedBall_subset_ball ((div_le_self hr.le hD.le).trans_lt hr1) hz)
      refine ⟨mem_closedBall.mpr ((hbi z hzΩ x hxΩ).1.trans ?_), hzΩ⟩
      rw [mul_comm]
      exact (le_div_iff₀ hD0).mp (mem_closedBall.mp hz)
    have hb2 : f ⁻¹' closedBall (f x) r ∩ Ω ⊆ closedBall x (D*r) := by
      rintro z ⟨hz,hzΩ⟩
      exact mem_closedBall.mpr ((hbi z hzΩ x hxΩ).2.trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hD0.le))
    have h1 := (hl (r/D) (by positivity) hr3).1
    have h2 := (hl (D*r) (by positivity) hr2).2
    unfold ν
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_closedBall,
      Measure.restrict_apply' hΩ.measurableSet, Real.rpow_natCast]
    constructor
    · refine le_trans (le_of_eq ?_) (h1.trans (measure_mono hb1))
      rw [Real.rpow_natCast,div_pow]
      unfold d
      congr 1
      ring
    · refine (measure_mono hb2).trans (h2.trans_eq ?_)
      rw [Real.rpow_natCast,mul_pow,pow_add,pow_mul,pow_one]
      unfold d
      congr 1
      field_simp
      <;> ring
  filter_upwards [hall] with x hx
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  refine ⟨d i, by unfold d; positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ) < 1 / ((j:ℝ)+1))] with r hr
  simpa only [Real.rpow_natCast] using hj r hr.1 hr.2

end

end OMA

end
open Manifold Bundle OMA OMA.S_mo_377580 Filter MeasureTheory Set Metric Preiss
open scoped Topology NNReal ENNReal MeasureTheory Manifold Bundle ContDiff
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_mo_377580_R1.H2 := by
  refine fun n m M _ _ _ _ _ _ _ _ _ S hS hp hf hd a => ?_
  let μ := μH[(m:ℝ)].restrict S
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  obtain ⟨A,hA⟩ := Fixed.nearChart (n := n) a a (mem_chart_source _ _)
  let f := A ∘ extChartAt (𝓡 n) a
  obtain ⟨s,hs,h⟩ := hA 2 one_lt_two
  obtain ⟨Ω,hΩ,hopen,ha⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hs (extChartAt_source_mem_nhds (I := 𝓡 n) a))
  have hsub : Ω ⊆ (extChartAt (𝓡 n) a).source := fun _ hy => (hΩ hy).2
  have hfm : ContinuousOn f Ω :=
    A.continuous.comp_continuousOn ((continuousOn_extChartAt a).mono hsub)
  let ν := (μ.restrict Ω).map f
  have hb := push_bounds μ hopen hfm one_lt_two (fun y hy z hz => h y (hΩ hy).1 z (hΩ hz).1) hd
  have hdens : ∀ᵐ y ∂ν, HasPositiveFiniteDensitiesAt m ν y := by
    filter_upwards [hb] with y hy
    obtain ⟨d,hd,hb'⟩ := hy
    obtain ⟨hl,hu⟩ := Transfer.density_bounds hd
      (by positivity : 0 < d * (2:ℝ)^(2*m+1)) hb'
    exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).trans_le hl, hu.trans_lt ENNReal.ofReal_lt_top⟩
  have hu := adapted_chart hS (by exact_mod_cast hp : 0 < (m:ℝ)) hf hd a A hopen hsub
  exact ⟨A,Ω,hopen,ha,hsub,hdens,hu⟩
