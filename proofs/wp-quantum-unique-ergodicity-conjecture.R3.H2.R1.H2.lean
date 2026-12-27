import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1

namespace OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1_H2

open scoped BigOperators ContDiff Manifold Topology Matrix FourierTransform
open Filter Manifold MeasureTheory
open OMA.S_wp_quantum_unique_ergodicity_conjecture
  (Coordinates Ambient coordinateVector metricMatrix volumeDensity laplaceBeltrami
    IsInducedVolume IsLaplaceEigenfunction)

noncomputable section

-- ============================================================================
-- PART 1: Linear Algebra of Metric Matrix, Tangential Projection, Immersion
-- ============================================================================

private lemma coord_eq_sum_single {d : ℕ} (u : Coordinates d) :
    u = ∑ i : Fin d, u i • coordinateVector i := by
  ext j
  simp [coordinateVector, Finset.sum_apply, Pi.single_apply]

private lemma linearMap_apply_eq_sum {d e : ℕ} (L : Coordinates d →L[ℝ] Ambient e)
    (u : Coordinates d) :
    L u = ∑ i : Fin d, u i • L (coordinateVector i) := by
  conv_lhs => rw [coord_eq_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

private lemma metricMatrix_isHermitian {d e : ℕ} (f : Coordinates d → Ambient e)
    (z : Coordinates d) : (metricMatrix f z).IsHermitian := by
  ext i j
  simp [metricMatrix, real_inner_comm]

private lemma metricMatrix_symm {d e : ℕ} (f : Coordinates d → Ambient e)
    (z : Coordinates d) (i j : Fin d) :
    metricMatrix f z i j = metricMatrix f z j i := by
  simp [metricMatrix, real_inner_comm]

private lemma metricMatrix_posDef {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z)) :
    (metricMatrix f z).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨metricMatrix_isHermitian f z, fun u hu => ?_⟩
  have hnorm : 0 < ‖fderiv ℝ f z u‖ ^ 2 := by
    have hne : fderiv ℝ f z u ≠ 0 := fun h => hu (hinj (h.trans (map_zero _).symm))
    positivity
  have hcalc : star u ⬝ᵥ (metricMatrix f z).mulVec u = ‖fderiv ℝ f z u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, linearMap_apply_eq_sum (fderiv ℝ f z) u]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, metricMatrix,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (fderiv ℝ f z (coordinateVector i))]
    ring
  rw [← hcalc] at hnorm
  simpa using hnorm

private lemma metricMatrix_det_pos {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z)) :
    0 < (metricMatrix f z).det :=
  (metricMatrix_posDef hinj).det_pos

private lemma metricMatrix_inv_mul {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z)) :
    (metricMatrix f z)⁻¹ * metricMatrix f z = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metricMatrix_det_pos hinj).ne')

private lemma metricMatrix_mul_inv {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z)) :
    metricMatrix f z * (metricMatrix f z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (metricMatrix_det_pos hinj).ne')

private lemma metricMatrix_inv_symm {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (i j : Fin d) :
    (metricMatrix f z)⁻¹ i j = (metricMatrix f z)⁻¹ j i := by
  have hT : ((metricMatrix f z)⁻¹)ᵀ = (metricMatrix f z)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    ext a b
    exact metricMatrix_symm f z b a
  exact congr_fun (congr_fun hT j) i

private lemma starProjection_eq_sum_metricInv {d e : ℕ} {f : Coordinates d → Ambient e}
    {z : Coordinates d} (hinj : Function.Injective (fderiv ℝ f z)) (v : Ambient e) :
    (LinearMap.range (fderiv ℝ f z).toLinearMap).starProjection v =
      ∑ i : Fin d,
        (∑ j : Fin d, (metricMatrix f z)⁻¹ i j *
          inner ℝ v (fderiv ℝ f z (coordinateVector j))) •
        fderiv ℝ f z (coordinateVector i) := by
  set L := fderiv ℝ f z
  set T := LinearMap.range L.toLinearMap
  set p : Ambient e := ∑ i : Fin d,
    (∑ j : Fin d, (metricMatrix f z)⁻¹ i j * inner ℝ v (L (coordinateVector j))) •
    L (coordinateVector i)
  have hp_mem : p ∈ T := by
    refine Submodule.sum_mem T fun i _ => Submodule.smul_mem T _ ?_
    exact ⟨coordinateVector i, rfl⟩
  have horth : v - p ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    change inner ℝ (L u) (v - p) = 0
    rw [inner_sub_right, sub_eq_zero]
    rw [linearMap_apply_eq_sum L u, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    congr 1
    rw [real_inner_comm v (L (coordinateVector k))]
    simp only [p, inner_sum, real_inner_smul_right]
    have hswap :
        ∑ i : Fin d,
          (∑ j : Fin d, (metricMatrix f z)⁻¹ i j * inner ℝ v (L (coordinateVector j))) *
            inner ℝ (L (coordinateVector k)) (L (coordinateVector i)) =
        ∑ j : Fin d,
          (∑ i : Fin d, metricMatrix f z k i * (metricMatrix f z)⁻¹ i j) *
            inner ℝ v (L (coordinateVector j)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [metricMatrix]
      ring
    rw [hswap]
    have hmul := metricMatrix_mul_inv hinj
    have hrow : ∀ j : Fin d,
        (∑ i : Fin d, metricMatrix f z k i * (metricMatrix f z)⁻¹ i j) =
          if k = j then 1 else 0 := by
      intro j
      have := congr_fun (congr_fun hmul k) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    simp [hrow]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem fun w hw => by
    rw [real_inner_comm]
    exact horth w hw

private lemma norm_sq_starProjection_eq_sum {d e : ℕ} {f : Coordinates d → Ambient e}
    {z : Coordinates d} (hinj : Function.Injective (fderiv ℝ f z)) (v : Ambient e) :
    ‖(LinearMap.range (fderiv ℝ f z).toLinearMap).starProjection v‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        (metricMatrix f z)⁻¹ i j *
          inner ℝ v (fderiv ℝ f z (coordinateVector i)) *
          inner ℝ v (fderiv ℝ f z (coordinateVector j)) := by
  set L := fderiv ℝ f z
  set T := LinearMap.range L.toLinearMap
  have hsq : ‖T.starProjection v‖ ^ 2 = inner ℝ (T.starProjection v) v := by
    rw [← real_inner_self_eq_norm_sq]
    have hsub : inner ℝ (v - T.starProjection v) (T.starProjection v) = 0 :=
      Submodule.starProjection_inner_eq_zero v _ (Submodule.starProjection_apply_mem T v)
    rw [inner_sub_left, sub_eq_zero, real_inner_comm] at hsub
    exact hsub.symm
  rw [hsq, starProjection_eq_sum_metricInv hinj v]
  simp only [sum_inner, real_inner_smul_left, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm (L (coordinateVector i)) v]
  ring

private lemma finrank_tangent {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ f z).toLinearMap) = d := by
  have h1 := LinearMap.finrank_range_of_inj hinj
  simpa [Module.finrank_fin_fun] using h1

private lemma sum_norm_sq_starProjection_onb {d e : ℕ}
    (T : Submodule ℝ (Ambient e)) (hdim : Module.finrank ℝ T = d)
    (b : OrthonormalBasis (Fin e) ℝ (Ambient e)) :
    ∑ j : Fin e, ‖T.starProjection (b j)‖ ^ 2 = (d : ℝ) := by
  let u : OrthonormalBasis (Fin d) ℝ T :=
    (stdOrthonormalBasis ℝ T).reindex (finCongr hdim)
  have hterm : ∀ j : Fin e,
      ‖T.starProjection (b j)‖ ^ 2 =
        ∑ r : Fin d, inner ℝ (b j) (u r : Ambient e) ^ 2 := by
    intro j
    have hmem : T.starProjection (b j) ∈ T := Submodule.starProjection_apply_mem T (b j)
    let pT : T := ⟨T.starProjection (b j), hmem⟩
    have hnorm : ‖T.starProjection (b j)‖ ^ 2 = ‖pT‖ ^ 2 := rfl
    rw [hnorm, ← u.sum_sq_inner_right pT]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    have hsub : inner ℝ (b j - T.starProjection (b j)) (u r : Ambient e) = 0 :=
      Submodule.starProjection_inner_eq_zero (b j) (u r : Ambient e) (u r).2
    rw [inner_sub_left, sub_eq_zero] at hsub
    change inner ℝ (u r : Ambient e) (T.starProjection (b j)) = inner ℝ (b j) (u r : Ambient e)
    rw [real_inner_comm]
    exact hsub.symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcol : ∀ r : Fin d, ∑ j : Fin e, inner ℝ (b j) (u r : Ambient e) ^ 2 = 1 := by
    intro r
    have hsum := b.sum_sq_inner_right (u r : Ambient e)
    rw [hsum]
    have hu1 : ‖(u r : Ambient e)‖ = 1 := by
      change ‖u r‖ = 1
      exact u.orthonormal.1 r
    rw [hu1, one_pow]
  simp [hcol]

-- ============================================================================
-- PART 1b: Smoothness & Immersion Derivative Injectivity on Manifolds
-- ============================================================================

private lemma chart_change_contDiffAt {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {c₁ c₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    ContDiffAt ℝ ∞ (c₂ ∘ c₁.symm) (c₁ x) := by
  have hmem := IsManifold.compatible_of_mem_maximalAtlas hc₁ hc₂
  have hcd : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    simpa [contDiffGroupoid, contDiffPregroupoid] using hmem.1
  have hopen : IsOpen (c₁.symm.trans c₂).source := (c₁.symm.trans c₂).open_source
  have hxmem : c₁ x ∈ (c₁.symm.trans c₂).source := by
    refine ⟨c₁.map_source hx₁, ?_⟩
    simpa [c₁.left_inv hx₁] using hx₂
  exact (hcd.contDiffAt (hopen.mem_nhds hxmem))

private lemma chart_change_fderiv_comp {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {c₁ c₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    (fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x)).comp (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x)) =
      ContinuousLinearMap.id ℝ (Coordinates d) := by
  have h12 : DifferentiableAt ℝ (c₂ ∘ c₁.symm) (c₁ x) :=
    (chart_change_contDiffAt hc₁ hc₂ hx₁ hx₂).differentiableAt (by simp)
  have h21 : DifferentiableAt ℝ (c₁ ∘ c₂.symm) (c₂ x) :=
    (chart_change_contDiffAt hc₂ hc₁ hx₂ hx₁).differentiableAt (by simp)
  have hcomp : HasFDerivAt ((c₁ ∘ c₂.symm) ∘ (c₂ ∘ c₁.symm))
      ((fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x)).comp (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x))) (c₁ x) := by
    have heq : (c₂ ∘ c₁.symm) (c₁ x) = c₂ x := by simp [c₁.left_inv hx₁]
    have h21' : HasFDerivAt (c₁ ∘ c₂.symm) (fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x)) ((c₂ ∘ c₁.symm) (c₁ x)) := by
      rw [heq]; exact h21.hasFDerivAt
    exact h21'.comp (c₁ x) h12.hasFDerivAt
  have hev : (c₁ ∘ c₂.symm) ∘ (c₂ ∘ c₁.symm) =ᶠ[𝓝 (c₁ x)] id := by
    have hopen : IsOpen (c₁.symm.trans c₂).source := (c₁.symm.trans c₂).open_source
    have hxmem : c₁ x ∈ (c₁.symm.trans c₂).source := by
      refine ⟨c₁.map_source hx₁, ?_⟩
      simpa [c₁.left_inv hx₁] using hx₂
    filter_upwards [hopen.mem_nhds hxmem] with z hz
    simp only [Function.comp_apply, id_eq]
    have hz1 : z ∈ c₁.target := hz.1
    have hz2 : c₁.symm z ∈ c₂.source := hz.2
    rw [c₂.left_inv hz2, c₁.right_inv hz1]
  have hid : HasFDerivAt id (ContinuousLinearMap.id ℝ (Coordinates d)) (c₁ x) :=
    hasFDerivAt_id (c₁ x)
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique hid

private lemma embedding_contDiffOn_chart {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e} (hF : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M) :
    ContDiffOn ℝ ∞ (F ∘ c.symm) c.target := by
  intro z hz
  have hx : c.symm z ∈ c.source := c.map_target hz
  have h1 := hF (c.symm z)
  rw [contMDiffAt_iff_of_mem_maximalAtlas hc
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Ambient e)) (F (c.symm z))) hx
    (mem_chart_source (Ambient e) (F (c.symm z)))] at h1
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_id, Function.id_comp,
    c.right_inv hz, Set.range_id] at h2
  have h2' : ContDiffWithinAt ℝ ∞ (F ∘ c.symm) Set.univ z := by
    simpa [Function.comp_def] using h2
  exact h2'.mono (Set.subset_univ _)

private lemma smooth_fun_contDiffOn_chart {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {ψ : M → ℝ} (hψ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ ψ)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M) :
    ContDiffOn ℝ ∞ (ψ ∘ c.symm) c.target := by
  intro z hz
  have hx : c.symm z ∈ c.source := c.map_target hz
  have h1 := hψ (c.symm z)
  rw [contMDiffAt_iff_of_mem_maximalAtlas hc
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ)) (ψ (c.symm z))) hx
    (mem_chart_source ℝ (ψ (c.symm z)))] at h1
  have h2 := h1.2
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    chartAt_self_eq, OpenPartialHomeomorph.refl_apply, Function.comp_id, Function.id_comp,
    c.right_inv hz, Set.range_id] at h2
  have h2' : ContDiffWithinAt ℝ ∞ (ψ ∘ c.symm) Set.univ z := by
    simpa [Function.comp_def] using h2
  exact h2'.mono (Set.subset_univ _)

private lemma immersion_fderiv_injective {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx : x ∈ c.source) :
    Function.Injective (fderiv ℝ (F ∘ c.symm) (c x)) := by
  obtain ⟨F_comp, _, _, himm⟩ := hF.isImmersion.isImmersionAt x
  set φ := himm.domChart
  set ψ := himm.codChart
  set E := himm.equiv
  have hxφ : x ∈ φ.source := himm.mem_domChart_source
  have hfxψ : F x ∈ ψ.source := himm.mem_codChart_source
  have hφ_max : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    himm.domChart_mem_maximalAtlas
  have hψ_max : ψ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Ambient e)) ∞ (Ambient e) :=
    himm.codChart_mem_maximalAtlas
  -- ψ is a smooth chart of Ambient e, so ψ and ψ.symm are C^∞
  have hψ_cd : ContDiffAt ℝ ∞ ψ (F x) := by
    have hmem := IsManifold.compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Ambient e)) (F x)) hψ_max
    have hcd : ContDiffOn ℝ ∞ ((OpenPartialHomeomorph.refl (Ambient e)).symm.trans ψ)
        ((OpenPartialHomeomorph.refl (Ambient e)).symm.trans ψ).source := by
      simpa [contDiffGroupoid, contDiffPregroupoid, chartAt_self_eq] using hmem.1
    have hopen : IsOpen ((OpenPartialHomeomorph.refl (Ambient e)).symm.trans ψ).source :=
      ((OpenPartialHomeomorph.refl (Ambient e)).symm.trans ψ).open_source
    have hmem_src : F x ∈ ((OpenPartialHomeomorph.refl (Ambient e)).symm.trans ψ).source := by
      simpa using hfxψ
    simpa using hcd.contDiffAt (hopen.mem_nhds hmem_src)
  have hψsymm_cd : ContDiffAt ℝ ∞ ψ.symm (ψ (F x)) := by
    have hmem := IsManifold.compatible_of_mem_maximalAtlas hψ_max
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Ambient e)) (F x))
    have hcd : ContDiffOn ℝ ∞ (ψ.symm.trans (OpenPartialHomeomorph.refl (Ambient e)))
        (ψ.symm.trans (OpenPartialHomeomorph.refl (Ambient e))).source := by
      simpa [contDiffGroupoid, contDiffPregroupoid, chartAt_self_eq] using hmem.1
    have hopen : IsOpen (ψ.symm.trans (OpenPartialHomeomorph.refl (Ambient e))).source :=
      (ψ.symm.trans (OpenPartialHomeomorph.refl (Ambient e))).open_source
    have hmem_src : ψ (F x) ∈ (ψ.symm.trans (OpenPartialHomeomorph.refl (Ambient e))).source := by
      simpa using ψ.map_source hfxψ
    simpa using hcd.contDiffAt (hopen.mem_nhds hmem_src)
  have hψ_fderiv_inj : Function.Injective (fderiv ℝ ψ.symm (ψ (F x))) := by
    have hcomp : (fderiv ℝ ψ (F x)).comp (fderiv ℝ ψ.symm (ψ (F x))) =
        ContinuousLinearMap.id ℝ (Ambient e) := by
      have hd1 := hψsymm_cd.differentiableAt (by simp)
      have hd2 : HasFDerivAt ψ (fderiv ℝ ψ (F x)) (ψ.symm (ψ (F x))) := by
        rw [ψ.left_inv hfxψ]; exact (hψ_cd.differentiableAt (by simp)).hasFDerivAt
      have hc := hd2.comp (ψ (F x)) hd1.hasFDerivAt
      have hev : ψ ∘ ψ.symm =ᶠ[𝓝 (ψ (F x))] id := by
        filter_upwards [ψ.open_target.mem_nhds (ψ.map_source hfxψ)] with y hy
        exact ψ.right_inv hy
      exact (hc.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
    intro u v huv
    have h1 : (fderiv ℝ ψ (F x) ∘L fderiv ℝ ψ.symm (ψ (F x))) u =
              (fderiv ℝ ψ (F x) ∘L fderiv ℝ ψ.symm (ψ (F x))) v := congr_arg (fderiv ℝ ψ (F x)) huv
    rw [hcomp] at h1
    exact h1
  -- Express F ∘ c.symm near c x as ψ.symm ∘ E ∘ inl ∘ (φ ∘ c.symm)
  have hwr := himm.writtenInCharts
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    OpenPartialHomeomorph.extend_target, Set.preimage_id, Set.range_id, Set.inter_univ] at hwr
  have hev : (F ∘ c.symm) =ᶠ[𝓝 (c x)]
      (fun z => ψ.symm (E (φ (c.symm z), (0 : F_comp)))) := by
    have hopen : IsOpen (c.symm.trans φ).source := (c.symm.trans φ).open_source
    have hxmem : c x ∈ (c.symm.trans φ).source := by
      refine ⟨c.map_source hx, ?_⟩
      simpa [c.left_inv hx] using hxφ
    filter_upwards [hopen.mem_nhds hxmem] with z hz
    have hcz : c.symm z ∈ φ.source := hz.2
    have hφz : φ (c.symm z) ∈ φ.target := φ.map_source hcz
    have hEq := hwr hφz
    simp only [Function.comp_apply, id_eq] at hEq ⊢
    rw [φ.left_inv hcz] at hEq
    rw [← hEq, ψ.left_inv (himm.source_subset_preimage_source hcz)]
  have h1 := chart_change_contDiffAt hc hφ_max hx hxφ
  have h1d : DifferentiableAt ℝ (φ ∘ c.symm) (c x) := h1.differentiableAt (by simp)
  have hlin : HasFDerivAt (fun w : Coordinates d => E (w, (0 : F_comp)))
      (E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp)) (φ x) :=
    (E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp)).hasFDerivAt
  have hψ_at : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ (F x))) (E (φ x, (0 : F_comp))) := by
    have hEq := hwr (φ.map_source hxφ)
    simp only [Function.comp_apply, id_eq] at hEq
    have hφx : himm.domChart.symm (φ x) = x := φ.left_inv hxφ
    rw [hφx] at hEq
    change ψ (F x) = E (φ x, 0) at hEq
    rw [← hEq]
    exact (hψsymm_cd.differentiableAt (by simp)).hasFDerivAt
  have hcomp_deriv : HasFDerivAt (fun z => ψ.symm (E (φ (c.symm z), (0 : F_comp))))
      ((fderiv ℝ ψ.symm (ψ (F x))).comp
        ((E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp)).comp
          (fderiv ℝ (φ ∘ c.symm) (c x)))) (c x) := by
    have hφcx : (φ ∘ c.symm) (c x) = φ x := by simp [c.left_inv hx]
    have h2 : HasFDerivAt (fun z => E ((φ ∘ c.symm) z, (0 : F_comp)))
        ((E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp)).comp
          (fderiv ℝ (φ ∘ c.symm) (c x))) (c x) := by
      have hlin' : HasFDerivAt (fun w : Coordinates d => E (w, (0 : F_comp)))
          (E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp))
          ((φ ∘ c.symm) (c x)) := by rw [hφcx]; exact hlin
      exact hlin'.comp (c x) h1d.hasFDerivAt
    have hEq2 : E ((φ ∘ c.symm) (c x), (0 : F_comp)) = E (φ x, (0 : F_comp)) := by rw [hφcx]
    have hψ_at' : HasFDerivAt ψ.symm (fderiv ℝ ψ.symm (ψ (F x)))
        (E ((φ ∘ c.symm) (c x), (0 : F_comp))) := by rw [hEq2]; exact hψ_at
    exact hψ_at'.comp (c x) h2
  have hfderiv_eq : fderiv ℝ (F ∘ c.symm) (c x) =
      (fderiv ℝ ψ.symm (ψ (F x))).comp
        ((E.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Coordinates d) F_comp)).comp
          (fderiv ℝ (φ ∘ c.symm) (c x))) :=
    (hcomp_deriv.congr_of_eventuallyEq hev).fderiv
  rw [hfderiv_eq]
  have h1inj : Function.Injective (fderiv ℝ (φ ∘ c.symm) (c x)) := by
    have hc_inv := chart_change_fderiv_comp hc hφ_max hx hxφ
    intro u v huv
    have h2 := congr_arg (fderiv ℝ (c ∘ φ.symm) (φ x)) huv
    change ((fderiv ℝ (c ∘ φ.symm) (φ x)).comp (fderiv ℝ (φ ∘ c.symm) (c x))) u =
           ((fderiv ℝ (c ∘ φ.symm) (φ x)).comp (fderiv ℝ (φ ∘ c.symm) (c x))) v at h2
    rw [hc_inv] at h2
    exact h2
  exact hψ_fderiv_inj.comp (E.injective.comp ((Prod.mk_left_injective (0 : F_comp)).comp h1inj))

private lemma tangent_range_chart_indep {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e} (hF : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c₁ c₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    LinearMap.range (fderiv ℝ (F ∘ c₁.symm) (c₁ x)).toLinearMap =
      LinearMap.range (fderiv ℝ (F ∘ c₂.symm) (c₂ x)).toLinearMap := by
  have hfderiv : fderiv ℝ (F ∘ c₁.symm) (c₁ x) =
      (fderiv ℝ (F ∘ c₂.symm) (c₂ x)).comp (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x)) := by
    have hev : (F ∘ c₁.symm) =ᶠ[𝓝 (c₁ x)] (F ∘ c₂.symm) ∘ (c₂ ∘ c₁.symm) := by
      have hopen : IsOpen (c₁.symm.trans c₂).source := (c₁.symm.trans c₂).open_source
      have hxmem : c₁ x ∈ (c₁.symm.trans c₂).source := by
        refine ⟨c₁.map_source hx₁, ?_⟩
        simpa [c₁.left_inv hx₁] using hx₂
      filter_upwards [hopen.mem_nhds hxmem] with z hz
      simp only [Function.comp_apply]
      have hz2 : c₁.symm z ∈ c₂.source := hz.2
      rw [c₂.left_inv hz2]
    have hd1 : DifferentiableAt ℝ (c₂ ∘ c₁.symm) (c₁ x) :=
      (chart_change_contDiffAt hc₁ hc₂ hx₁ hx₂).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (F ∘ c₂.symm) (c₂ x) :=
      ((embedding_contDiffOn_chart hF hc₂).contDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hx₂))).differentiableAt (by simp)
    have heq : (c₂ ∘ c₁.symm) (c₁ x) = c₂ x := by simp [c₁.left_inv hx₁]
    have hd2' : HasFDerivAt (F ∘ c₂.symm) (fderiv ℝ (F ∘ c₂.symm) (c₂ x)) ((c₂ ∘ c₁.symm) (c₁ x)) := by
      rw [heq]; exact hd2.hasFDerivAt
    exact ((hd2'.comp (c₁ x) hd1.hasFDerivAt).congr_of_eventuallyEq hev).fderiv
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, rfl⟩
    rw [hfderiv]
    exact ⟨fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x) u, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x) w, ?_⟩
    rw [hfderiv, ContinuousLinearMap.comp_apply]
    have hinv := chart_change_fderiv_comp hc₂ hc₁ hx₂ hx₁
    have hcomp : (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x)) (fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x) w) = w := by
      change ((fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x)).comp (fderiv ℝ (c₁ ∘ c₂.symm) (c₂ x))) w = w
      rw [hinv]
      rfl
    rw [hcomp]

-- ============================================================================
-- PART 4: Jacobi Formula & Tangential Hessian Trace = Laplace-Beltrami
-- ============================================================================

private lemma contDiffAt_matrix_det {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) :
    ContDiffAt ℝ ∞ (fun w => (A w).det) z := by
  have heq : (fun w => (A w).det) = fun w =>
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A w (σ i) i := by
    ext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => hA (σ i) i)

private lemma contDiffAt_matrix_adjugate_entry {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => (A w).adjugate i j) z := by
  have heq2 : (fun w => (A w).adjugate i j) =
      fun w => (Matrix.updateRow (A w) j (Pi.single i (1 : ℝ))).det := by
    ext w
    exact Matrix.adjugate_apply (A w) i j
  rw [heq2]
  refine contDiffAt_matrix_det fun a b => ?_
  by_cases h : a = j
  · subst h
    have hconst : (fun (_ : E) => Matrix.updateRow (A z) a (Pi.single i (1 : ℝ)) a b) =
        fun w => Matrix.updateRow (A w) a (Pi.single i (1 : ℝ)) a b := by
      ext w; simp [Matrix.updateRow_self]
    rw [← hconst]
    exact contDiffAt_const
  · simpa [Matrix.updateRow_ne h] using hA a b

private lemma contDiffAt_matrix_inv_entry {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) (hdet : (A z).det ≠ 0) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => (A w)⁻¹ i j) z := by
  have heq : (fun w => (A w)⁻¹ i j) = fun w => ((A w).det)⁻¹ * (A w).adjugate i j := by
    ext w
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_matrix_det hA).inv hdet).mul (contDiffAt_matrix_adjugate_entry hA i j)

private lemma hasFDerivAt_det_at_one {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hB : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z)
    (hB1 : B z = 1) :
    HasFDerivAt (fun w => (B w).det)
      (∑ j : Fin d, fderiv ℝ (fun w => B w j j) z) z := by
  have heq : (fun w => (B w).det) = fun w =>
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, B w (σ i) i := by
    ext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasFDerivAt (fun w => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, B w (σ i) i)
        ((Equiv.Perm.sign σ : ℝ) •
          ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, B z (σ i) i) •
            fderiv ℝ (fun w => B w (σ j) j) z) z := by
    intro σ
    have hprod : HasFDerivAt (fun w => ∏ i : Fin d, B w (σ i) i)
        (∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, B z (σ i) i) •
          fderiv ℝ (fun w => B w (σ j) j) z) z := by
      simpa using HasFDerivAt.finsetProd (u := Finset.univ)
        (fun i _ => (hB (σ i) i).hasFDerivAt)
    simpa [smul_eq_mul] using hprod.const_mul (Equiv.Perm.sign σ : ℝ)
  have hsum := HasFDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) => hterm σ
  have hderiv_eq :
      (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) •
        ∑ j : Fin d, (∏ i ∈ Finset.univ.erase j, B z (σ i) i) •
          fderiv ℝ (fun w => B w (σ j) j) z) =
      ∑ j : Fin d, fderiv ℝ (fun w => B w j j) z := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp [hB1]
    · intro σ _ hσne
      suffices h0 : ∀ j : Fin d, (∏ i ∈ Finset.univ.erase j, B z (σ i) i) = 0 by
        simp [h0]
      intro j
      have hex : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
        by_contra! hall
        apply hσne
        refine Equiv.ext fun k => ?_
        by_cases hk : k = j
        · subst hk
          by_contra hne
          have hne' : σ k ≠ k := by simpa using hne
          have h1 : σ (σ k) = σ k := hall (σ k) (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩)
          exact hne' (σ.injective h1)
        · simpa using hall k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      rcases hex with ⟨i, hi, hne⟩
      refine Finset.prod_eq_zero hi ?_
      simp [hB1, hne]
    · intro h; exact (h (Finset.mem_univ 1)).elim
  rw [hderiv_eq] at hsum
  exact hsum

private lemma fderiv_det_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin d) (Fin d) ℝ} {z : E}
    (hA : ∀ i j, DifferentiableAt ℝ (fun w => A w i j) z)
    (hdet : (A z).det ≠ 0) (u : E) :
    fderiv ℝ (fun w => (A w).det) z u =
      (A z).det * ∑ j : Fin d, ∑ a : Fin d,
        (A z)⁻¹ j a * fderiv ℝ (fun w => A w a j) z u := by
  let B : E → Matrix (Fin d) (Fin d) ℝ := fun w => (A z)⁻¹ * A w
  have hB1 : B z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hBdiff : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z := by
    intro i j
    have : (fun w => B w i j) = fun w => ∑ a : Fin d, (A z)⁻¹ i a * A w a j := by
      ext w; simp [B, Matrix.mul_apply]
    rw [this]
    exact DifferentiableAt.fun_sum fun a _ => (hA a j).const_mul _
  have hdetB : (fun w => (A w).det) = fun w => (A z).det * (B w).det := by
    ext w
    simp only [B, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp [hdet]
  have hBfd := hasFDerivAt_det_at_one hBdiff hB1
  have hAfd : HasFDerivAt (fun w => (A w).det)
      ((A z).det • ∑ j : Fin d, fderiv ℝ (fun w => B w j j) z) z := by
    rw [hdetB]
    exact hBfd.const_mul (A z).det
  rw [hAfd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hBjj : HasFDerivAt (fun w => B w j j)
      (∑ a : Fin d, (A z)⁻¹ j a • fderiv ℝ (fun w => A w a j) z) z := by
    have : (fun w => B w j j) = fun w => ∑ a : Fin d, (A z)⁻¹ j a * A w a j := by
      ext w; simp [B, Matrix.mul_apply]
    rw [this]
    exact HasFDerivAt.fun_sum fun a _ => ((hA a j).hasFDerivAt).const_mul _
  rw [hBjj.fderiv]
  simp [smul_eq_mul]

private lemma metricMatrix_contDiffAt {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hf : ContDiffAt ℝ ∞ f z) (i j : Fin d) :
    ContDiffAt ℝ ∞ (fun w => metricMatrix f w i j) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (coordinateVector i)) z :=
    (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (coordinateVector j)) z :=
    (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  exact h1.inner ℝ h2

private lemma volumeDensity_contDiffAt {d e : ℕ} {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hf : ContDiffAt ℝ ∞ f z) (hinj : Function.Injective (fderiv ℝ f z)) :
    ContDiffAt ℝ ∞ (volumeDensity f) z := by
  have hdet : ContDiffAt ℝ ∞ (fun w => (metricMatrix f w).det) z :=
    contDiffAt_matrix_det fun i j => metricMatrix_contDiffAt hf i j
  exact hdet.sqrt (metricMatrix_det_pos hinj).ne'

private lemma laplaceBeltrami_eq_hessian_trace {d e : ℕ}
    {f : Coordinates d → Ambient e} {φ : Ambient e → ℝ} {z : Coordinates d}
    (hf : ContDiffAt ℝ ∞ f z) (hinj : Function.Injective (fderiv ℝ f z))
    (hφ : ContDiffAt ℝ ∞ φ (f z))
    (hnorm : ∀ v ∈ (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ, fderiv ℝ φ (f z) v = 0) :
    laplaceBeltrami f (φ ∘ f) z =
      ∑ i : Fin d, ∑ j : Fin d,
        (metricMatrix f z)⁻¹ i j *
          (fderiv ℝ (fun y => fderiv ℝ φ y (fderiv ℝ f z (coordinateVector j))) (f z)
            (fderiv ℝ f z (coordinateVector i))) := by
  set G := metricMatrix f
  set ρ := volumeDensity f
  set h := φ ∘ f
  have hdet_pos : 0 < (G z).det := metricMatrix_det_pos hinj
  have hρ_pos : 0 < ρ z := Real.sqrt_pos.mpr hdet_pos
  have hG_cd : ∀ i j, ContDiffAt ℝ ∞ (fun w => G w i j) z :=
    fun i j => metricMatrix_contDiffAt hf i j
  have hGinv_cd : ∀ i j, ContDiffAt ℝ ∞ (fun w => (G w)⁻¹ i j) z :=
    fun i j => contDiffAt_matrix_inv_entry hG_cd hdet_pos.ne' i j
  have hρ_cd : ContDiffAt ℝ ∞ ρ z := volumeDensity_contDiffAt hf hinj
  have hh_cd : ContDiffAt ℝ ∞ h z := hφ.comp z hf
  have hdf_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (coordinateVector j)) z := fun j =>
    (hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hdh_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => fderiv ℝ h w (coordinateVector j)) z := fun j =>
    (hh_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
  -- Step 1: ∂_i (∂_j h) z = D²φ(f z)(∂_i f z, ∂_j f z) + Dφ(f z)(∂_i ∂_j f z)
  have hdh_eq : ∀ j, (fun w => fderiv ℝ h w (coordinateVector j)) =ᶠ[𝓝 z]
      (fun w => fderiv ℝ φ (f w) (fderiv ℝ f w (coordinateVector j))) := by
    intro j
    have hfd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w ∧ DifferentiableAt ℝ φ (f w) := by
      have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
        ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun w hw =>
          hw.differentiableAt (by simp)
      have h2 : ∀ᶠ y in 𝓝 (f z), DifferentiableAt ℝ φ y :=
        ((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun y hy =>
          hy.differentiableAt (by simp)
      exact h1.and (hf.continuousAt.eventually h2)
    filter_upwards [hfd] with w ⟨hfw, hφw⟩
    rw [fderiv_comp w hφw hfw, ContinuousLinearMap.comp_apply]
  have hdidj_h : ∀ i j,
      fderiv ℝ (fun w => fderiv ℝ h w (coordinateVector j)) z (coordinateVector i) =
        fderiv ℝ (fun y => fderiv ℝ φ y (fderiv ℝ f z (coordinateVector j))) (f z)
          (fderiv ℝ f z (coordinateVector i)) +
        fderiv ℝ φ (f z)
          (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector i)) := by
    intro i j
    rw [(hdh_eq j).fderiv_eq]
    have hDfφ : DifferentiableAt ℝ (fun w => fderiv ℝ φ (f w)) z :=
      ((hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).comp z hf).differentiableAt (by simp)
    have hDdf : DifferentiableAt ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z :=
      (hdf_cd j).differentiableAt (by simp)
    have hclm := hDfφ.hasFDerivAt.clm_apply hDdf.hasFDerivAt
    rw [hclm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      add_apply]
    rw [add_comm]
    congr 1
    have h1 : HasFDerivAt (fun w => fderiv ℝ φ (f w))
        ((fderiv ℝ (fderiv ℝ φ) (f z)).comp (fderiv ℝ f z)) z :=
      ((hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt
        (by simp)).hasFDerivAt.comp z (hf.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => fderiv ℝ φ y (fderiv ℝ f z (coordinateVector j)))
        (((ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ f z (coordinateVector j)))).comp
          (fderiv ℝ (fderiv ℝ φ) (f z))) (f z) :=
      (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ f z (coordinateVector j))).hasFDerivAt.comp (f z)
        ((hφ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt
          (by simp)).hasFDerivAt
    rw [h1.fderiv, h2.fderiv]
    rfl
  -- Step 2: Expand laplaceBeltrami by product rule
  have hLB_expand : laplaceBeltrami f h z =
      (∑ i : Fin d, ∑ j : Fin d,
        (G z)⁻¹ i j *
          fderiv ℝ (fun w => fderiv ℝ h w (coordinateVector j)) z (coordinateVector i)) +
      ∑ j : Fin d,
        ((ρ z)⁻¹ * ∑ i : Fin d,
          fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z (coordinateVector i)) *
        fderiv ℝ h z (coordinateVector j) := by
    unfold laplaceBeltrami
    change (ρ z)⁻¹ * ∑ i : Fin d,
        fderiv ℝ (fun w => ρ w * ∑ j : Fin d, (G w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z
          (coordinateVector i) = _
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun w => ρ w * ∑ j : Fin d, (G w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z
          (coordinateVector i) =
        ∑ j : Fin d,
          (fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z (coordinateVector i) *
            fderiv ℝ h z (coordinateVector j) +
           ρ z * (G z)⁻¹ i j *
            fderiv ℝ (fun w => fderiv ℝ h w (coordinateVector j)) z (coordinateVector i)) := by
      intro i
      have heq_fn : (fun w => ρ w * ∑ j : Fin d, (G w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) =
          fun w => ∑ j : Fin d, (ρ w * (G w)⁻¹ i j) * fderiv ℝ h w (coordinateVector j) := by
        ext w; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq_fn]
      have hfd_sum : HasFDerivAt
          (fun w => ∑ j : Fin d, (ρ w * (G w)⁻¹ i j) * fderiv ℝ h w (coordinateVector j))
          (∑ j : Fin d,
            ((fderiv ℝ h z (coordinateVector j)) • fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z +
             (ρ z * (G z)⁻¹ i j) • fderiv ℝ (fun w => fderiv ℝ h w (coordinateVector j)) z)) z := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have hd1 : DifferentiableAt ℝ (fun w => ρ w * (G w)⁻¹ i j) z :=
          (hρ_cd.mul (hGinv_cd i j)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun w => fderiv ℝ h w (coordinateVector j)) z :=
          (hdh_cd j).differentiableAt (by simp)
        simpa [add_comm] using hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt
      rw [hfd_sum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_add]
    rw [add_comm]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hρne : ρ z ≠ 0 := hρ_pos.ne'
      field_simp [hρne]
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, mul_assoc]
  -- Step 3: Substitute hdidj_h and rewrite extra terms as fderiv φ (f z) V
  set V : Ambient e :=
    (∑ i : Fin d, ∑ j : Fin d, (G z)⁻¹ i j •
      fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector i)) +
    ∑ j : Fin d,
      ((ρ z)⁻¹ * ∑ i : Fin d,
        fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z (coordinateVector i)) •
      fderiv ℝ f z (coordinateVector j)
  have hLB_V : laplaceBeltrami f h z =
      (∑ i : Fin d, ∑ j : Fin d,
        (G z)⁻¹ i j *
          fderiv ℝ (fun y => fderiv ℝ φ y (fderiv ℝ f z (coordinateVector j))) (f z)
            (fderiv ℝ f z (coordinateVector i))) +
      fderiv ℝ φ (f z) V := by
    rw [hLB_expand]
    have hdh_z : ∀ j, fderiv ℝ h z (coordinateVector j) =
        fderiv ℝ φ (f z) (fderiv ℝ f z (coordinateVector j)) := fun j => by
      rw [fderiv_comp z (hφ.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
      rfl
    simp_rw [hdidj_h, mul_add, Finset.sum_add_distrib, hdh_z]
    rw [add_assoc]
    congr 1
    simp only [V, map_add, map_sum, map_smul, smul_eq_mul]
  -- Step 4: Prove V ∈ (range (fderiv f z))ᗮ
  have hV_orth : V ∈ (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    change inner ℝ (fderiv ℝ f z u) V = 0
    rw [linearMap_apply_eq_sum (fderiv ℝ f z) u, sum_inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [real_inner_smul_left]
    suffices hk : inner ℝ (fderiv ℝ f z (coordinateVector k)) V = 0 by rw [hk, mul_zero]
    have hsymm_2nd : ∀ a b : Fin d,
        fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector b)) z (coordinateVector a) =
          fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector a)) z (coordinateVector b) := by
      intro a b
      have hsym := hf.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
      have h1 : ∀ c, fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector c)) z =
          (ContinuousLinearMap.apply ℝ (Ambient e) (coordinateVector c)).comp
            (fderiv ℝ (fderiv ℝ f) z) := fun c =>
        ((ContinuousLinearMap.apply ℝ (Ambient e) (coordinateVector c)).hasFDerivAt.comp z
          ((hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      rw [h1 b, h1 a]
      exact hsym.eq (coordinateVector a) (coordinateVector b)
    have hdG : ∀ a b c : Fin d,
        fderiv ℝ (fun w => G w b c) z (coordinateVector a) =
          inner ℝ (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector b)) z (coordinateVector a))
            (fderiv ℝ f z (coordinateVector c)) +
          inner ℝ (fderiv ℝ f z (coordinateVector b))
            (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector c)) z (coordinateVector a)) := by
      intro a b c
      have hinner := ((hdf_cd b).differentiableAt (by simp)).hasFDerivAt.inner ℝ
        ((hdf_cd c).differentiableAt (by simp)).hasFDerivAt
      have heq : (fun w => G w b c) = fun w =>
          inner ℝ (fderiv ℝ f w (coordinateVector b)) (fderiv ℝ f w (coordinateVector c)) := rfl
      rw [heq, hinner.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply]
      rw [real_inner_comm (fderiv ℝ f z (coordinateVector c))]
      ring
    have hdρ : ∀ a : Fin d,
        (ρ z)⁻¹ * fderiv ℝ ρ z (coordinateVector a) =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            (G z)⁻¹ i j * fderiv ℝ (fun w => G w j i) z (coordinateVector a) := by
      intro a
      have hdet_fd : HasFDerivAt (fun w => (G w).det)
          (fderiv ℝ (fun w => (G w).det) z) z :=
        ((contDiffAt_matrix_det hG_cd).differentiableAt (by simp)).hasFDerivAt
      have hsqrt_fd := hdet_fd.sqrt hdet_pos.ne'
      change (ρ z)⁻¹ * fderiv ℝ (fun w => Real.sqrt (G w).det) z (coordinateVector a) = _
      rw [hsqrt_fd.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, one_div]
      rw [fderiv_det_eq (fun i j => (hG_cd i j).differentiableAt (by simp)) hdet_pos.ne']
      have hsq : ρ z * ρ z = (G z).det := Real.mul_self_sqrt hdet_pos.le
      have hρne : ρ z ≠ 0 := hρ_pos.ne'
      change (ρ z)⁻¹ * ((2 * ρ z)⁻¹ * ((G z).det * _)) = _
      rw [← hsq]
      field_simp [hρne]
    have hdGinv_mul : ∀ i : Fin d,
        ∑ j : Fin d, fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i) * G z j k =
          - ∑ j : Fin d, (G z)⁻¹ i j * fderiv ℝ (fun w => G w j k) z (coordinateVector i) := by
      intro i
      have hev_one : (fun w => ∑ j : Fin d, (G w)⁻¹ i j * G w j k) =ᶠ[𝓝 z]
          fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) i k := by
        have hdet_open : ∀ᶠ w in 𝓝 z, (G w).det ≠ 0 :=
          ((contDiffAt_matrix_det hG_cd).continuousAt.eventually_ne hdet_pos.ne')
        filter_upwards [hdet_open] with w hw
        have hm := Matrix.nonsing_inv_mul (G w) (isUnit_iff_ne_zero.mpr hw)
        have := congr_fun (congr_fun hm i) k
        simpa [Matrix.mul_apply] using this
      have hfd0 : fderiv ℝ (fun w => ∑ j : Fin d, (G w)⁻¹ i j * G w j k) z (coordinateVector i) = 0 := by
        rw [hev_one.fderiv_eq, fderiv_const_apply]
        rfl
      have hfd_sum : HasFDerivAt (fun w => ∑ j : Fin d, (G w)⁻¹ i j * G w j k)
          (∑ j : Fin d,
            (G z j k • fderiv ℝ (fun w => (G w)⁻¹ i j) z +
             (G z)⁻¹ i j • fderiv ℝ (fun w => G w j k) z)) z := by
        refine HasFDerivAt.fun_sum fun j _ => ?_
        have hd1 := (hGinv_cd i j).differentiableAt (by simp)
        have hd2 := (hG_cd j k).differentiableAt (by simp)
        simpa [add_comm] using hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt
      rw [hfd_sum.fderiv] at hfd0
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib] at hfd0
      have hcomm : (∑ j : Fin d, G z j k * fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i)) =
          ∑ j : Fin d, fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i) * G z j k :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    simp only [V, inner_add_right, inner_sum, real_inner_smul_right]
    have hprod_term : ∀ i j : Fin d,
        fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z (coordinateVector i) =
          fderiv ℝ ρ z (coordinateVector i) * (G z)⁻¹ i j +
          ρ z * fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i) := by
      intro i j
      have hfd := (hρ_cd.differentiableAt (by simp)).hasFDerivAt.fun_mul
        ((hGinv_cd i j).differentiableAt (by simp)).hasFDerivAt
      rw [hfd.fderiv]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hsecond_term :
        ∑ j : Fin d,
          ((ρ z)⁻¹ * ∑ i : Fin d, fderiv ℝ (fun w => ρ w * (G w)⁻¹ i j) z (coordinateVector i)) *
            inner ℝ (fderiv ℝ f z (coordinateVector k)) (fderiv ℝ f z (coordinateVector j)) =
        (ρ z)⁻¹ * fderiv ℝ ρ z (coordinateVector k) -
        ∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j * fderiv ℝ (fun w => G w j k) z (coordinateVector i) := by
      have hGkj : ∀ j, inner ℝ (fderiv ℝ f z (coordinateVector k)) (fderiv ℝ f z (coordinateVector j)) =
          G z j k := fun j => metricMatrix_symm f z k j
      simp_rw [hGkj, hprod_term, Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_add_distrib]
      rw [sub_eq_add_neg]
      congr 1
      · have h1 : ∀ j, ((ρ z)⁻¹ * ∑ i : Fin d, fderiv ℝ ρ z (coordinateVector i) * (G z)⁻¹ i j) * G z j k =
            ∑ i : Fin d, ((ρ z)⁻¹ * fderiv ℝ ρ z (coordinateVector i)) * ((G z)⁻¹ i j * G z j k) := by
          intro j; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ i, ∑ j : Fin d,
            ((ρ z)⁻¹ * fderiv ℝ ρ z (coordinateVector i)) * ((G z)⁻¹ i j * G z j k) =
            ((ρ z)⁻¹ * fderiv ℝ ρ z (coordinateVector i)) * (if i = k then 1 else 0) := by
          intro i
          rw [← Finset.mul_sum]
          congr 1
          have := congr_fun (congr_fun (metricMatrix_inv_mul hinj) i) k
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
        simp [h2]
      · have hρne : ρ z ≠ 0 := hρ_pos.ne'
        have h1 : ∀ j, ((ρ z)⁻¹ * ∑ i : Fin d, ρ z * fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i)) * G z j k =
            ∑ i : Fin d, fderiv ℝ (fun w => (G w)⁻¹ i j) z (coordinateVector i) * G z j k := by
          intro j
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hρne]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp_rw [hdGinv_mul, Finset.sum_neg_distrib]
    rw [hsecond_term, hdρ k]
    simp_rw [hdG]
    -- Show the remaining sums cancel identically!
    have hsum1 :
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            (inner ℝ (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector k))
              (fderiv ℝ f z (coordinateVector i)) +
             inner ℝ (fderiv ℝ f z (coordinateVector j))
              (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector i)) z (coordinateVector k))) =
        ∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            inner ℝ (fderiv ℝ f z (coordinateVector j))
              (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector i)) z (coordinateVector k)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hswap :
          (∑ i : Fin d, ∑ j : Fin d,
            (G z)⁻¹ i j *
              inner ℝ (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector k))
                (fderiv ℝ f z (coordinateVector i))) =
          (∑ i : Fin d, ∑ j : Fin d,
            (G z)⁻¹ i j *
              inner ℝ (fderiv ℝ f z (coordinateVector j))
                (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector i)) z (coordinateVector k))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [metricMatrix_inv_symm j i, real_inner_comm]
      rw [hswap]
      ring
    rw [hsum1]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hmatch1 :
        (∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            inner ℝ (fderiv ℝ f z (coordinateVector k))
              (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector i))) =
        (∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            inner ℝ (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector j)) z (coordinateVector i))
              (fderiv ℝ f z (coordinateVector k))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
    have hmatch2 :
        (∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            inner ℝ (fderiv ℝ f z (coordinateVector j))
              (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector i)) z (coordinateVector k))) =
        (∑ i : Fin d, ∑ j : Fin d,
          (G z)⁻¹ i j *
            inner ℝ (fderiv ℝ f z (coordinateVector j))
              (fderiv ℝ (fun w => fderiv ℝ f w (coordinateVector k)) z (coordinateVector i))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm_2nd k i]
    linarith
  rw [hLB_V, hnorm V hV_orth, add_zero]

private lemma metricInv_bilinear_eq_onb_trace {d e : ℕ}
    {f : Coordinates d → Ambient e} {z : Coordinates d}
    (hinj : Function.Injective (fderiv ℝ f z))
    (b : OrthonormalBasis (Fin d) ℝ (LinearMap.range (fderiv ℝ f z).toLinearMap))
    (B : Ambient e →ₗ[ℝ] Ambient e →ₗ[ℝ] ℝ) :
    ∑ i : Fin d, ∑ j : Fin d,
      (metricMatrix f z)⁻¹ i j *
        B (fderiv ℝ f z (coordinateVector i)) (fderiv ℝ f z (coordinateVector j)) =
      ∑ r : Fin d, B (b r : Ambient e) (b r : Ambient e) := by
  let L := fderiv ℝ f z
  let T := LinearMap.range L.toLinearMap
  let G := metricMatrix f z
  let C : Matrix (Fin d) (Fin d) ℝ := fun i r => inner ℝ (L (coordinateVector i)) (b r : Ambient e)
  have hL_exp : ∀ i : Fin d,
      L (coordinateVector i) = ∑ r : Fin d, C i r • (b r : Ambient e) := by
    intro i
    let v : T := ⟨L (coordinateVector i), ⟨coordinateVector i, rfl⟩⟩
    have hv := (b.sum_repr' v).symm
    have hval := congr_arg Subtype.val hv
    simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    exact real_inner_comm (L (coordinateVector i)) (b r : Ambient e)
  have hCCT : C * Cᵀ = G := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, G, metricMatrix]
    conv_rhs => rw [hL_exp i, hL_exp j]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    have horth : ∀ r s : Fin d, inner ℝ (b r : Ambient e) (b s : Ambient e) = if r = s then 1 else 0 := by
      intro r s
      change inner ℝ (b r) (b s) = _
      exact orthonormal_iff_ite.mp b.orthonormal r s
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hC_unit : IsUnit C.det := by
    have hdetG : IsUnit G.det := isUnit_iff_ne_zero.mpr (metricMatrix_det_pos hinj).ne'
    rw [← hCCT, Matrix.det_mul, Matrix.det_transpose] at hdetG
    exact isUnit_of_mul_isUnit_left hdetG
  have hCT_Ginv_C : Cᵀ * G⁻¹ * C = 1 := by
    have h1 : C * (Cᵀ * G⁻¹ * C) = C := by
      calc C * (Cᵀ * G⁻¹ * C) = (C * Cᵀ) * G⁻¹ * C := by simp [Matrix.mul_assoc]
        _ = G * G⁻¹ * C := by rw [hCCT]
        _ = 1 * C := by rw [metricMatrix_mul_inv hinj]
        _ = C := Matrix.one_mul C
    have h2 : C⁻¹ * (C * (Cᵀ * G⁻¹ * C)) = C⁻¹ * C := congr_arg (C⁻¹ * ·) h1
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC_unit, Matrix.one_mul] at h2
    exact h2
  have hexp :
      ∑ i : Fin d, ∑ j : Fin d, (G⁻¹ i j) * B (L (coordinateVector i)) (L (coordinateVector j)) =
      ∑ r : Fin d, ∑ s : Fin d, (Cᵀ * G⁻¹ * C) r s * B (b r : Ambient e) (b s : Ambient e) := by
    calc ∑ i : Fin d, ∑ j : Fin d, G⁻¹ i j * B (L (coordinateVector i)) (L (coordinateVector j))
        = ∑ i : Fin d, ∑ j : Fin d, G⁻¹ i j *
            ∑ r : Fin d, ∑ s : Fin d, C i r * C j s * B (b r : Ambient e) (b s : Ambient e) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [hL_exp i, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hL_exp j, map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_smul, smul_eq_mul, smul_eq_mul]
          ring
      _ = ∑ r : Fin d, ∑ s : Fin d,
            (∑ i : Fin d, ∑ j : Fin d, C i r * G⁻¹ i j * C j s) *
              B (b r : Ambient e) (b s : Ambient e) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ r : Fin d, ∑ s : Fin d, (Cᵀ * G⁻¹ * C) r s * B (b r : Ambient e) (b s : Ambient e) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          congr 1
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
  rw [hexp, hCT_Ginv_C]
  simp [Matrix.one_apply]

-- ============================================================================
-- PART 6: 4-Phase Trig Identities & Negation Trick
-- ============================================================================

private lemma four_phase_cos (θ : ℝ) :
    Real.sin (θ + (2 : Fin 4).val * Real.pi / 4) ^ 2 -
      Real.sin (θ + (0 : Fin 4).val * Real.pi / 4) ^ 2 = Real.cos (2 * θ) := by
  have h2 : θ + ((2 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 2 := by norm_num; ring
  have h0 : θ + ((0 : Fin 4).val : ℝ) * Real.pi / 4 = θ := by norm_num
  rw [h2, h0, Real.sin_add_pi_div_two, Real.cos_two_mul']

private lemma four_phase_sin (θ : ℝ) :
    Real.sin (θ + (1 : Fin 4).val * Real.pi / 4) ^ 2 -
      Real.sin (θ + (3 : Fin 4).val * Real.pi / 4) ^ 2 = Real.sin (2 * θ) := by
  have h3 : θ + ((3 : Fin 4).val : ℝ) * Real.pi / 4 =
      (θ + Real.pi / 4) + Real.pi / 2 := by norm_num; ring
  have h1 : θ + ((1 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 4 := by norm_num
  rw [h3, h1, Real.sin_add_pi_div_two]
  have hcos := Real.cos_two_mul' (θ + Real.pi / 4)
  have harg : 2 * (θ + Real.pi / 4) = 2 * θ + Real.pi / 2 := by ring
  rw [harg, Real.cos_add_pi_div_two] at hcos
  linarith

private lemma quadrature_sum_one (θ : ℝ) (q : Fin 4) :
    Real.sin (θ + (q.val : ℝ) * Real.pi / 4) ^ 2 +
      Real.sin (θ + ((q + 2 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = 1 := by
  fin_cases q
  · have h2 : θ + ((2 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 2 := by norm_num; ring
    have h0 : θ + ((0 : Fin 4).val : ℝ) * Real.pi / 4 = θ := by norm_num
    change Real.sin (θ + ((0 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 +
      Real.sin (θ + ((2 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = 1
    rw [h0, h2, Real.sin_add_pi_div_two, Real.sin_sq_add_cos_sq]
  · have h3 : θ + ((3 : Fin 4).val : ℝ) * Real.pi / 4 = (θ + Real.pi / 4) + Real.pi / 2 := by
      norm_num; ring
    have h1 : θ + ((1 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 4 := by norm_num
    change Real.sin (θ + ((1 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 +
      Real.sin (θ + ((3 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = 1
    rw [h1, h3, Real.sin_add_pi_div_two, Real.sin_sq_add_cos_sq]
  · have h2 : θ + ((2 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 2 := by norm_num; ring
    have h0 : θ + ((0 : Fin 4).val : ℝ) * Real.pi / 4 = θ := by norm_num
    change Real.sin (θ + ((2 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 +
      Real.sin (θ + ((0 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = 1
    rw [h2, h0, Real.sin_add_pi_div_two, Real.cos_sq_add_sin_sq]
  · have h3 : θ + ((3 : Fin 4).val : ℝ) * Real.pi / 4 = (θ + Real.pi / 4) + Real.pi / 2 := by
      norm_num; ring
    have h1 : θ + ((1 : Fin 4).val : ℝ) * Real.pi / 4 = θ + Real.pi / 4 := by norm_num
    change Real.sin (θ + ((3 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 +
      Real.sin (θ + ((1 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = 1
    rw [h3, h1, Real.sin_add_pi_div_two, Real.cos_sq_add_sin_sq]

private lemma exists_onb_with_first {e : ℕ} (he : 0 < e) {u : Ambient e} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin e) ℝ (Ambient e), b ⟨0, he⟩ = u := by
  let S : Set (Ambient e) := {u}
  have hS : Orthonormal ℝ ((↑) : S → Ambient e) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    simp [hu]
  obtain ⟨Y, b₀, hsub, hb₀⟩ := hS.exists_orthonormalBasis_extension
  have huY : u ∈ Y := hsub (Set.mem_singleton u)
  have hcardY : Fintype.card Y = e := by
    have h1 := Module.finrank_eq_card_basis b₀.toBasis
    rw [finrank_euclideanSpace, Fintype.card_fin] at h1
    exact h1.symm
  let eq1 : Fin e ≃ Y := (Fintype.equivFinOfCardEq hcardY).symm
  let i0 : Fin e := eq1.symm ⟨u, huY⟩
  let eq2 : Fin e ≃ Y := (Equiv.swap (⟨0, he⟩ : Fin e) i0).trans eq1
  refine ⟨b₀.reindex eq2.symm, ?_⟩
  simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm, eq2, Equiv.trans_apply,
    Equiv.swap_apply_left, i0, Equiv.apply_symm_apply]
  exact congr_fun hb₀ ⟨u, huY⟩

-- ============================================================================
-- PART 3: Zero-Normal-Derivative C_c^∞ Extension to Ambient Space
-- ============================================================================

private lemma exists_tubular_map {d e : ℕ}
    {f : Coordinates d → Ambient e} {U : Set (Coordinates d)} (hU_open : IsOpen U)
    {z₀ : Coordinates d} (hz₀ : z₀ ∈ U)
    (hf_cdOn : ContDiffOn ℝ ∞ f U)
    (hinj : ∀ z ∈ U, Function.Injective (fderiv ℝ f z)) :
    ∃ (ν : Fin (e - d) → Coordinates d → Ambient e)
      (Φ : Coordinates d × (Fin (e - d) → ℝ) → Ambient e)
      (eΦ : OpenPartialHomeomorph (Coordinates d × (Fin (e - d) → ℝ)) (Ambient e))
      (U_inv : Set (Coordinates d × (Fin (e - d) → ℝ)))
      (V_det : Set (Coordinates d)),
      (∀ p : Coordinates d × (Fin (e - d) → ℝ), p.1 ∈ U → ContDiffAt ℝ ∞ Φ p) ∧
      (∀ p, Φ p = f p.1 + ∑ k : Fin (e - d), p.2 k • ν k p.1) ∧
      (∀ p, eΦ p = Φ p) ∧
      (z₀, (0 : Fin (e - d) → ℝ)) ∈ eΦ.source ∧
      f z₀ ∈ eΦ.target ∧
      IsOpen U_inv ∧ (z₀, (0 : Fin (e - d) → ℝ)) ∈ U_inv ∧
      U_inv ⊆ U ×ˢ Set.univ ∧
      (∀ p ∈ U_inv, ∃ E : (Coordinates d × (Fin (e - d) → ℝ)) ≃L[ℝ] Ambient e,
        (E : _ →L[ℝ] _) = fderiv ℝ Φ p) ∧
      IsOpen V_det ∧ z₀ ∈ V_det ∧ V_det ⊆ U ∧
      (∀ z ∈ V_det, ∀ k, ν k z ∈ (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ) ∧
      (∀ z ∈ V_det,
        Submodule.span ℝ (Set.range (fun k : Fin (e - d) => ν k z)) =
          (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ) := by
  let T₀ := LinearMap.range (fderiv ℝ f z₀).toLinearMap
  have hdimT₀ : Module.finrank ℝ T₀ = d := finrank_tangent (hinj z₀ hz₀)
  have hdle : d ≤ e := by
    have h1 := Submodule.finrank_le T₀
    rw [hdimT₀, finrank_euclideanSpace, Fintype.card_fin] at h1
    exact h1
  have hdimN₀ : Module.finrank ℝ (↥T₀ᗮ) = e - d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal T₀
    rw [hdimT₀, finrank_euclideanSpace, Fintype.card_fin] at hadd
    omega
  let n : OrthonormalBasis (Fin (e - d)) ℝ (↥T₀ᗮ) :=
    (stdOrthonormalBasis ℝ (↥T₀ᗮ)).reindex (finCongr hdimN₀)
  let ν : Fin (e - d) → Coordinates d → Ambient e := fun k z =>
    (n k : Ambient e) -
      ∑ i : Fin d, (∑ j : Fin d, (metricMatrix f z)⁻¹ i j *
        inner ℝ (n k : Ambient e) (fderiv ℝ f z (coordinateVector j))) •
      fderiv ℝ f z (coordinateVector i)
  have hν_cd : ∀ k z, z ∈ U → ContDiffAt ℝ ∞ (ν k) z := by
    intro k z hz
    have hfz : ContDiffAt ℝ ∞ f z := hf_cdOn.contDiffAt (hU_open.mem_nhds hz)
    have hG_cd : ∀ i j, ContDiffAt ℝ ∞ (fun w => metricMatrix f w i j) z :=
      fun i j => metricMatrix_contDiffAt hfz i j
    have hGinv_cd : ∀ i j, ContDiffAt ℝ ∞ (fun w => (metricMatrix f w)⁻¹ i j) z :=
      fun i j => contDiffAt_matrix_inv_entry hG_cd (metricMatrix_det_pos (hinj z hz)).ne' i j
    have hdf_cd : ∀ i, ContDiffAt ℝ ∞ (fun w => fderiv ℝ f w (coordinateVector i)) z := fun i =>
      (hfz.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
    refine contDiffAt_const.sub (ContDiffAt.sum fun i _ => ?_)
    exact (ContDiffAt.sum fun j _ =>
      (hGinv_cd i j).mul (contDiffAt_const.inner ℝ (hdf_cd j))).smul (hdf_cd i)
  have hν_orth : ∀ z ∈ U, ∀ k,
      ν k z ∈ (LinearMap.range (fderiv ℝ f z).toLinearMap)ᗮ := by
    intro z hz k
    have heq : ν k z = (n k : Ambient e) -
        (LinearMap.range (fderiv ℝ f z).toLinearMap).starProjection (n k : Ambient e) := by
      rw [starProjection_eq_sum_metricInv (hinj z hz) (n k : Ambient e)]
    rw [heq, Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero (n k : Ambient e) w hw
  have hν_z0 : ∀ k, ν k z₀ = (n k : Ambient e) := by
    intro k
    have hzero : ∀ j : Fin d,
        inner ℝ (n k : Ambient e) (fderiv ℝ f z₀ (coordinateVector j)) = 0 := fun j => by
      rw [real_inner_comm]
      exact (n k).2 _ ⟨coordinateVector j, rfl⟩
    simp [ν, hzero]
  let Φ : Coordinates d × (Fin (e - d) → ℝ) → Ambient e :=
    fun p => f p.1 + ∑ k : Fin (e - d), p.2 k • ν k p.1
  have hΦ_cd : ∀ p : Coordinates d × (Fin (e - d) → ℝ), p.1 ∈ U →
      ContDiffAt ℝ ∞ Φ p := by
    intro p hp
    have hfp : ContDiffAt ℝ ∞ (fun q : Coordinates d × (Fin (e - d) → ℝ) => f q.1) p :=
      (hf_cdOn.contDiffAt (hU_open.mem_nhds hp)).comp p contDiffAt_fst
    refine hfp.add (ContDiffAt.sum fun k _ => ?_)
    have hproj : ContDiffAt ℝ ∞ (fun q : Coordinates d × (Fin (e - d) → ℝ) => q.2 k) p :=
      (ContinuousLinearMap.proj (R := ℝ) k).contDiff.contDiffAt.comp p contDiffAt_snd
    have hνp : ContDiffAt ℝ ∞ (fun q : Coordinates d × (Fin (e - d) → ℝ) => ν k q.1) p :=
      (hν_cd k p.1 hp).comp p contDiffAt_fst
    exact hproj.smul hνp
  let p₀ : Coordinates d × (Fin (e - d) → ℝ) := (z₀, 0)
  let L₀ : Coordinates d × (Fin (e - d) → ℝ) →L[ℝ] Ambient e :=
    (fderiv ℝ f z₀).comp (ContinuousLinearMap.fst ℝ (Coordinates d) (Fin (e - d) → ℝ)) +
    ∑ k : Fin (e - d),
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Coordinates d) (Fin (e - d) → ℝ))).smulRight (n k : Ambient e)
  have hΦ_hasFDeriv : HasFDerivAt Φ L₀ p₀ := by
    have hf1 : HasFDerivAt (fun p : Coordinates d × (Fin (e - d) → ℝ) => f p.1)
        ((fderiv ℝ f z₀).comp (ContinuousLinearMap.fst ℝ (Coordinates d) (Fin (e - d) → ℝ))) p₀ :=
      ((hf_cdOn.contDiffAt (hU_open.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt.comp
        p₀ hasFDerivAt_fst
    have hsum : HasFDerivAt (fun p : Coordinates d × (Fin (e - d) → ℝ) =>
        ∑ k : Fin (e - d), p.2 k • ν k p.1)
        (∑ k : Fin (e - d),
          ((ContinuousLinearMap.proj (R := ℝ) k).comp
            (ContinuousLinearMap.snd ℝ (Coordinates d) (Fin (e - d) → ℝ))).smulRight
              (n k : Ambient e)) p₀ := by
      refine HasFDerivAt.fun_sum fun k _ => ?_
      have h1 : HasFDerivAt (fun p : Coordinates d × (Fin (e - d) → ℝ) => p.2 k)
          ((ContinuousLinearMap.proj (R := ℝ) k).comp
            (ContinuousLinearMap.snd ℝ (Coordinates d) (Fin (e - d) → ℝ))) p₀ :=
        ((ContinuousLinearMap.proj (R := ℝ) k).comp
          (ContinuousLinearMap.snd ℝ (Coordinates d) (Fin (e - d) → ℝ))).hasFDerivAt
      have h2 : HasFDerivAt (fun p : Coordinates d × (Fin (e - d) → ℝ) => ν k p.1)
          ((fderiv ℝ (ν k) z₀).comp
            (ContinuousLinearMap.fst ℝ (Coordinates d) (Fin (e - d) → ℝ))) p₀ := by
        have hνd : HasFDerivAt (ν k) (fderiv ℝ (ν k) p₀.1) p₀.1 :=
          ((hν_cd k z₀ hz₀).differentiableAt (by simp)).hasFDerivAt
        exact hνd.comp p₀ hasFDerivAt_fst
      simpa [p₀, hν_z0 k] using h1.fun_smul h2
    exact hf1.add hsum
  have hL₀_apply : ∀ (u : Coordinates d) (w : Fin (e - d) → ℝ),
      L₀ (u, w) = fderiv ℝ f z₀ u + ∑ k : Fin (e - d), w k • (n k : Ambient e) := by
    intro u w; simp [L₀]
  have hL₀_inj : Function.Injective L₀ := by
    intro p₁ p₂ hp
    rcases p₁ with ⟨u₁, w₁⟩
    rcases p₂ with ⟨u₂, w₂⟩
    have hsub : L₀ (u₁ - u₂, w₁ - w₂) = 0 := by
      have : (u₁ - u₂, w₁ - w₂) = (u₁, w₁) - (u₂, w₂) := rfl
      rw [this, map_sub, hp, sub_self]
    rw [hL₀_apply] at hsub
    set a := fderiv ℝ f z₀ (u₁ - u₂)
    set b := ∑ k : Fin (e - d), (w₁ - w₂) k • (n k : Ambient e)
    have haT : a ∈ T₀ := ⟨u₁ - u₂, rfl⟩
    have hbN : b ∈ T₀ᗮ := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (n k).2
    have hab : inner ℝ a b = 0 := hbN a haT
    have ha0 : a = 0 := by
      have h1 : inner ℝ a (a + b) = 0 := by rw [hsub, inner_zero_right]
      rw [inner_add_right, hab, add_zero, inner_self_eq_zero] at h1
      exact h1
    have hb0 : b = 0 := by rw [ha0, zero_add] at hsub; exact hsub
    have hu : u₁ = u₂ := sub_eq_zero.mp (hinj z₀ hz₀ (ha0.trans (map_zero _).symm))
    have hw : w₁ = w₂ := by
      ext j
      have hj : inner ℝ b (n j : Ambient e) = 0 := by rw [hb0, inner_zero_left]
      have horth : ∀ k, inner ℝ (n k : Ambient e) (n j : Ambient e) = if k = j then 1 else 0 := by
        intro k; change inner ℝ (n k) (n j) = _; exact orthonormal_iff_ite.mp n.orthonormal k j
      simp only [b, sum_inner, real_inner_smul_left, horth, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      exact sub_eq_zero.mp hj
    exact Prod.ext hu hw
  have hdim_eq : Module.finrank ℝ (Coordinates d × (Fin (e - d) → ℝ)) =
      Module.finrank ℝ (Ambient e) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hL₀_bij : Function.Bijective L₀.toLinearMap :=
    ⟨hL₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hL₀_inj⟩
  let E₀ : (Coordinates d × (Fin (e - d) → ℝ)) ≃L[ℝ] Ambient e :=
    (LinearEquiv.ofBijective L₀.toLinearMap hL₀_bij).toContinuousLinearEquiv
  have hE₀_coe : (E₀ : (Coordinates d × (Fin (e - d) → ℝ)) →L[ℝ] Ambient e) = L₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hΦ_hasFDeriv' : HasFDerivAt Φ (E₀ : _ →L[ℝ] _) p₀ := by rwa [hE₀_coe]
  have hΦ_at : ContDiffAt ℝ ∞ Φ p₀ := hΦ_cd p₀ hz₀
  let eΦ := hΦ_at.toOpenPartialHomeomorph Φ hΦ_hasFDeriv' (by simp)
  have heΦ_src : p₀ ∈ eΦ.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_hasFDeriv' (by simp)
  have hΦ_z0 : Φ p₀ = f z₀ := by simp [Φ, p₀]
  have heΦ_tgt : f z₀ ∈ eΦ.target := by
    rw [← hΦ_z0]
    exact hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_hasFDeriv' (by simp)
  let U_inv : Set (Coordinates d × (Fin (e - d) → ℝ)) :=
    (U ×ˢ Set.univ) ∩
      (fderiv ℝ Φ) ⁻¹' Set.range (fun E : (Coordinates d × (Fin (e - d) → ℝ)) ≃L[ℝ] Ambient e =>
        (E : (Coordinates d × (Fin (e - d) → ℝ)) →L[ℝ] Ambient e))
  have hU_inv_open : IsOpen U_inv := by
    have hcont : ContinuousOn (fderiv ℝ Φ) (U ×ˢ Set.univ) := by
      intro p hp
      exact ((hΦ_cd p hp.1).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage (hU_open.prod isOpen_univ) ContinuousLinearEquiv.isOpen
  have hU_inv_mem : p₀ ∈ U_inv := ⟨⟨hz₀, trivial⟩, E₀, hΦ_hasFDeriv'.fderiv.symm⟩
  let Nmat : Coordinates d → Matrix (Fin (e - d)) (Fin (e - d)) ℝ :=
    fun z k l => inner ℝ (ν k z) (ν l z)
  let V_det : Set (Coordinates d) := U ∩ {z | (Nmat z).det ≠ 0}
  have hV_det_open : IsOpen V_det := by
    have hcont : ContinuousOn (fun z => (Nmat z).det) U := by
      intro z hz
      have hNcd : ∀ k l, ContDiffAt ℝ ∞ (fun w => Nmat w k l) z := fun k l =>
        (hν_cd k z hz).inner ℝ (hν_cd l z hz)
      exact (contDiffAt_matrix_det hNcd).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage hU_open isOpen_ne
  have hNmat_z0 : Nmat z₀ = 1 := by
    ext k l
    simp only [Nmat, hν_z0, Matrix.one_apply]
    change inner ℝ (n k) (n l) = _
    exact orthonormal_iff_ite.mp n.orthonormal k l
  have hV_det_mem : z₀ ∈ V_det := ⟨hz₀, by simp [hNmat_z0]⟩
  refine ⟨ν, Φ, eΦ, U_inv, V_det, hΦ_cd, fun _ => rfl, fun _ => rfl,
    heΦ_src, heΦ_tgt, hU_inv_open, hU_inv_mem, fun _ hp => hp.1,
    fun p hp => hp.2, hV_det_open, hV_det_mem, fun _ hz => hz.1,
    fun z hz k => hν_orth z hz.1 k, ?_⟩
  intro z hz
  let Tx := LinearMap.range (fderiv ℝ f z).toLinearMap
  have hle : Submodule.span ℝ (Set.range (fun k : Fin (e - d) => ν k z)) ≤ Txᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hν_orth z hz.1 k
  have hlin : LinearIndependent ℝ (fun k : Fin (e - d) => ν k z) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : (Nmat z).mulVec g = 0 := by
      ext l
      have hl : inner ℝ (∑ k : Fin (e - d), g k • ν k z) (ν l z) = 0 := by
        rw [hg, inner_zero_left]
      simp only [sum_inner, real_inner_smul_left] at hl
      simp only [Matrix.mulVec, dotProduct, Nmat, Pi.zero_apply]
      rw [← hl]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm]; ring
    have hinv := congr_arg (Nmat z)⁻¹.mulVec hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz.2),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    intro k; exact congr_fun hinv k
  have hdim_TxN : Module.finrank ℝ (↥Txᗮ) = e - d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal Tx
    rw [finrank_tangent (hinj z hz.1), finrank_euclideanSpace, Fintype.card_fin] at hadd
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hlin, Fintype.card_fin, hdim_TxN])

private lemma local_normal_extension_deriv_zero {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e} (hF_cd : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {ν : Fin (e - d) → Coordinates d → Ambient e}
    {Φ : Coordinates d × (Fin (e - d) → ℝ) → Ambient e}
    {eΦ : OpenPartialHomeomorph (Coordinates d × (Fin (e - d) → ℝ)) (Ambient e)}
    (hΦ_eq : ∀ p, Φ p = (F ∘ c.symm) p.1 + ∑ k : Fin (e - d), p.2 k • ν k p.1)
    (heΦ_eq : ∀ p, eΦ p = Φ p)
    {ψc : Coordinates d → ℝ}
    {x : M} (hx_src : x ∈ c.source)
    (hcx_src : (c x, (0 : Fin (e - d) → ℝ)) ∈ eΦ.source)
    (hspan : Submodule.span ℝ (Set.range (fun k : Fin (e - d) => ν k (c x))) =
      (LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap)ᗮ)
    (hφ₀_diff : DifferentiableAt ℝ (fun y => ψc (eΦ.symm y).1) (F x)) :
    ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
      (chartAt (Coordinates d) x x)).toLinearMap)ᗮ,
      fderiv ℝ (fun y => ψc (eΦ.symm y).1) (F x) v = 0 := by
  intro v hv
  let φ₀ : Ambient e → ℝ := fun y => ψc (eΦ.symm y).1
  have hdir0 : ∀ k : Fin (e - d), fderiv ℝ φ₀ (F x) (ν k (c x)) = 0 := by
    intro k
    let γ : ℝ → Ambient e := fun t => Φ (c x, t • Pi.single k 1)
    have hγ_eq : ∀ t : ℝ, γ t = F x + t • ν k (c x) := by
      intro t
      have hsum : ∑ j : Fin (e - d), (t • Pi.single k (1 : ℝ)) j • ν j (c x) = t • ν k (c x) := by
        simp [Pi.single_apply]
      dsimp only [γ]
      rw [hΦ_eq, hsum]
      simp [c.left_inv hx_src]
    have hγ_deriv : HasDerivAt γ (ν k (c x)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => F x + t • ν k (c x)) ((1 : ℝ) • ν k (c x)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (ν k (c x))).const_add (F x)
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
    have hγ_0 : γ 0 = F x := by rw [hγ_eq 0, zero_smul, add_zero]
    have hconst : (φ₀ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ => ψc (c x) := by
      have hcont_t : Continuous (fun t : ℝ => (c x, t • Pi.single k (1 : ℝ))) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have hmem_t : (c x, (0 : ℝ) • Pi.single k (1 : ℝ)) ∈ eΦ.source := by simpa using hcx_src
      filter_upwards [(eΦ.open_source.preimage hcont_t).mem_nhds hmem_t] with t ht
      change ψc (eΦ.symm (Φ (c x, t • Pi.single k 1))).1 = _
      rw [← heΦ_eq, eΦ.left_inv ht]
    have hcomp : HasDerivAt (φ₀ ∘ γ) (fderiv ℝ φ₀ (F x) (ν k (c x))) 0 := by
      have hφ₀_at' : HasFDerivAt φ₀ (fderiv ℝ φ₀ (F x)) (γ 0) := by
        rw [hγ_0]; exact hφ₀_diff.hasFDerivAt
      exact hφ₀_at'.comp_hasDerivAt 0 hγ_deriv
    have hzero : HasDerivAt (φ₀ ∘ γ) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (ψc (c x))).congr_of_eventuallyEq hconst
    exact hcomp.unique hzero
  have hT_eq : LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
      (chartAt (Coordinates d) x x)).toLinearMap =
      LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap :=
    tangent_range_chart_indep hF_cd
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x) hc
      (mem_chart_source _ x) hx_src
  rw [hT_eq, ← hspan, Submodule.mem_span_range_iff_exists_fun ℝ] at hv
  obtain ⟨coeff, rfl⟩ := hv
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, hdir0 k, smul_zero]

private lemma local_normal_extension {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} (hψ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ ψ)
    (x₀ : M) :
    ∃ (O : Set (Ambient e)) (φ₀ : Ambient e → ℝ),
      IsOpen O ∧ F x₀ ∈ O ∧ O ⊆ Metric.ball (F x₀) 1 ∧
      ContDiffOn ℝ ∞ φ₀ O ∧
      (∀ x : M, F x ∈ O → φ₀ (F x) = ψ x) ∧
      (∀ x : M, F x ∈ O →
        ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
          (chartAt (Coordinates d) x x)).toLinearMap)ᗮ,
        fderiv ℝ φ₀ (F x) v = 0) := by
  let c := chartAt (Coordinates d) x₀
  have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x₀
  let f : Coordinates d → Ambient e := F ∘ c.symm
  let z₀ : Coordinates d := c x₀
  have hz₀ : z₀ ∈ c.target := c.map_source (mem_chart_source _ x₀)
  have hf_cdOn : ContDiffOn ℝ ∞ f c.target := embedding_contDiffOn_chart hF.contMDiff hc
  have hψ_cdOn : ContDiffOn ℝ ∞ (ψ ∘ c.symm) c.target := smooth_fun_contDiffOn_chart hψ hc
  have hinj : ∀ z ∈ c.target, Function.Injective (fderiv ℝ f z) := fun z hz => by
    have hcz : c (c.symm z) = z := c.right_inv hz
    rw [← hcz]
    exact immersion_fderiv_injective hF hc (c.map_target hz)
  obtain ⟨ν, Φ, eΦ, U_inv, V_det, hΦ_cd, hΦ_eq, heΦ_eq, heΦ_src, heΦ_tgt,
    hU_inv_open, hU_inv_mem, hU_inv_sub, hU_inv_cle, hV_det_open, hV_det_mem,
    hV_det_sub, _, hV_det_span⟩ :=
    exists_tubular_map c.open_target hz₀ hf_cdOn hinj
  have hf_z0 : f z₀ = F x₀ := by simp [f, z₀, c.left_inv (mem_chart_source _ x₀)]
  rw [hf_z0] at heΦ_tgt
  let V₁ : Set (Coordinates d) :=
    V_det ∩ (fun z : Coordinates d => (z, (0 : Fin (e - d) → ℝ))) ⁻¹' (eΦ.source ∩ U_inv)
  have hV₁_open : IsOpen V₁ :=
    hV_det_open.inter ((eΦ.open_source.inter hU_inv_open).preimage
      (continuous_id.prodMk continuous_const))
  have hV₁_mem : z₀ ∈ V₁ := ⟨hV_det_mem, heΦ_src, hU_inv_mem⟩
  have hV₁_sub : V₁ ⊆ c.target := fun z hz => hV_det_sub hz.1
  have hM_open : IsOpen (c.source ∩ c ⁻¹' V₁) :=
    c.continuousOn.isOpen_inter_preimage c.open_source hV₁_open
  obtain ⟨U_emb, hU_emb_open, hU_emb_pre⟩ := hF.isEmbedding.isInducing.isOpen_iff.mp hM_open
  let S_dom : Set (Coordinates d × (Fin (e - d) → ℝ)) :=
    eΦ.source ∩ U_inv ∩ (V₁ ×ˢ Set.univ)
  have hS_dom_open : IsOpen S_dom :=
    (eΦ.open_source.inter hU_inv_open).inter (hV₁_open.prod isOpen_univ)
  let O : Set (Ambient e) :=
    (eΦ.target ∩ eΦ.symm ⁻¹' S_dom) ∩ U_emb ∩ Metric.ball (F x₀) 1
  have hO_open : IsOpen O :=
    ((eΦ.continuousOn_symm.isOpen_inter_preimage eΦ.open_target hS_dom_open).inter
      hU_emb_open).inter Metric.isOpen_ball
  have heΦ_z0 : eΦ (z₀, 0) = F x₀ := by rw [heΦ_eq, hΦ_eq]; simp [hf_z0]
  have heΦ_symm_Fx0 : eΦ.symm (F x₀) = (z₀, 0) := by
    rw [← heΦ_z0]; exact eΦ.left_inv heΦ_src
  have hO_mem : F x₀ ∈ O := by
    refine ⟨⟨⟨heΦ_tgt, ?_⟩, ?_⟩, Metric.mem_ball_self zero_lt_one⟩
    · change eΦ.symm (F x₀) ∈ S_dom
      rw [heΦ_symm_Fx0]
      exact ⟨⟨heΦ_src, hU_inv_mem⟩, hV₁_mem, trivial⟩
    · change x₀ ∈ F ⁻¹' U_emb
      rw [hU_emb_pre]
      exact ⟨mem_chart_source _ x₀, hV₁_mem⟩
  let ψc : Coordinates d → ℝ := fun z => ψ (c.symm z)
  let φ₀ : Ambient e → ℝ := fun y => ψc (eΦ.symm y).1
  have hφ₀_cdAt : ∀ y ∈ O, ContDiffAt ℝ ∞ φ₀ y := by
    intro y hy
    have hy_tgt : y ∈ eΦ.target := hy.1.1.1
    have hy_dom : eΦ.symm y ∈ S_dom := hy.1.1.2
    have hy_Uinv : eΦ.symm y ∈ U_inv := hy_dom.1.2
    obtain ⟨Ey, hEy⟩ := hU_inv_cle (eΦ.symm y) hy_Uinv
    have hcd_p : ContDiffAt ℝ ∞ Φ (eΦ.symm y) := hΦ_cd (eΦ.symm y) (hU_inv_sub hy_Uinv).1
    have hfd_p : HasFDerivAt Φ (Ey : _ →L[ℝ] _) (eΦ.symm y) := by
      rw [hEy]; exact (hcd_p.differentiableAt (by simp)).hasFDerivAt
    have heΦ_eq_fn : (eΦ : _ → Ambient e) = Φ := funext heΦ_eq
    have hcd_e : ContDiffAt ℝ ∞ eΦ (eΦ.symm y) := by rw [heΦ_eq_fn]; exact hcd_p
    have hfd_e : HasFDerivAt eΦ (Ey : _ →L[ℝ] _) (eΦ.symm y) := by rw [heΦ_eq_fn]; exact hfd_p
    have hsymm_cd : ContDiffAt ℝ ∞ eΦ.symm y := eΦ.contDiffAt_symm hy_tgt hfd_e hcd_e
    have hfst_cd : ContDiffAt ℝ ∞ (fun w => (eΦ.symm w).1) y := contDiffAt_fst.comp y hsymm_cd
    have hψ_at : ContDiffAt ℝ ∞ ψc (eΦ.symm y).1 :=
      hψ_cdOn.contDiffAt (c.open_target.mem_nhds (hV₁_sub hy_dom.2.1))
    exact ContDiffAt.comp (g := ψc) (f := fun w => (eΦ.symm w).1) y hψ_at hfst_cd
  refine ⟨O, φ₀, hO_open, hO_mem, fun y hy => hy.2,
    fun y hy => (hφ₀_cdAt y hy).contDiffWithinAt, ?_, ?_⟩
  · intro x hxO
    have hx_pre : x ∈ c.source ∩ c ⁻¹' V₁ := by rw [← hU_emb_pre]; exact hxO.1.2
    have hcx_src : (c x, (0 : Fin (e - d) → ℝ)) ∈ eΦ.source := hx_pre.2.2.1
    have hΦ_cx : eΦ (c x, 0) = F x := by
      rw [heΦ_eq, hΦ_eq]; simp [f, c.left_inv hx_pre.1]
    have hsymm_Fx : eΦ.symm (F x) = (c x, 0) := by
      rw [← hΦ_cx]; exact eΦ.left_inv hcx_src
    simp only [φ₀, ψc, hsymm_Fx, c.left_inv hx_pre.1]
  · intro x hxO
    have hx_pre : x ∈ c.source ∩ c ⁻¹' V₁ := by rw [← hU_emb_pre]; exact hxO.1.2
    exact local_normal_extension_deriv_zero hF.contMDiff hc hΦ_eq heΦ_eq hx_pre.1
      hx_pre.2.2.1 (hV_det_span (c x) hx_pre.2.1) ((hφ₀_cdAt (F x) hxO).differentiableAt (by simp))

private lemma glued_normal_deriv_zero {e : ℕ} {ι : Type*} [Fintype ι]
    {O : ι → Set (Ambient e)} (hO_open : ∀ i, IsOpen (O i))
    {φloc : ι → Ambient e → ℝ} (hφ_cd : ∀ i, ContDiffOn ℝ ∞ (φloc i) (O i))
    {χ : ι → Ambient e → ℝ} (hχ_cd : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχ_sub : ∀ i, tsupport (χ i) ⊆ O i)
    {U : Set (Ambient e)} (hU_open : IsOpen U)
    (hsum_one : ∀ y ∈ U, ∑ i : ι, χ i y = 1)
    (hterm_cd : ∀ i, ContDiff ℝ ∞ (fun y => χ i y * φloc i y))
    {y0 : Ambient e} (hy0 : y0 ∈ U) {c_val : ℝ}
    (hφ_eq : ∀ i, y0 ∈ O i → φloc i y0 = c_val)
    {v : Ambient e} (hφ_orth : ∀ i, y0 ∈ O i → fderiv ℝ (φloc i) y0 v = 0) :
    fderiv ℝ (fun y => ∑ i : ι, χ i y * φloc i y) y0 v = 0 := by
  have hfd_φ : fderiv ℝ (fun y => ∑ i : ι, χ i y * φloc i y) y0 v =
      ∑ i : ι, fderiv ℝ (fun y => χ i y * φloc i y) y0 v := by
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      ((hterm_cd i).differentiable (by simp) y0).hasFDerivAt
    rw [hfd.fderiv]
    simp
  have hterm_fd : ∀ i : ι,
      fderiv ℝ (fun y => χ i y * φloc i y) y0 v = fderiv ℝ (χ i) y0 v * c_val := by
    intro i
    by_cases hy : y0 ∈ O i
    · have hd1 := ((hχ_cd i).differentiable (by simp) y0).hasFDerivAt
      have hd2 := (((hφ_cd i).contDiffAt ((hO_open i).mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt
      rw [(hd1.fun_mul hd2).fderiv]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hφ_eq i hy, hφ_orth i hy, mul_zero, zero_add]
      ring
    · have hnot : y0 ∉ tsupport (χ i) := fun h => hy (hχ_sub i h)
      have hopen_c : IsOpen (tsupport (χ i))ᶜ := (isClosed_tsupport _).isOpen_compl
      have hev1 : (fun y => χ i y * φloc i y) =ᶠ[𝓝 y0] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      have hev2 : (χ i) =ᶠ[𝓝 y0] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_c.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      rw [hev1.fderiv_eq, hev2.fderiv_eq, fderiv_const_apply]
      simp
  rw [hfd_φ]
  simp_rw [hterm_fd, ← Finset.sum_mul]
  have hsum_fd : ∑ i : ι, fderiv ℝ (χ i) y0 v = 0 := by
    have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      ((hχ_cd i).differentiable (by simp) y0).hasFDerivAt
    have hev1 : (fun y => ∑ i : ι, χ i y) =ᶠ[𝓝 y0] fun _ => (1 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hy0] with w hw
      exact hsum_one w hw
    have h0 : fderiv ℝ (fun y => ∑ i : ι, χ i y) y0 v = 0 := by
      rw [hev1.fderiv_eq, fderiv_const_apply]
      rfl
    rw [hfd.fderiv] at h0
    simpa [FunLike.coe_sum] using h0
  rw [hsum_fd, zero_mul]

private lemma exists_finite_normal_cover {d e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} (hψ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ ψ) :
    ∃ (r : ℕ) (O : Fin r → Set (Ambient e)) (φloc : Fin r → Ambient e → ℝ)
      (ctr : Fin r → Ambient e),
      (∀ i, IsOpen (O i)) ∧
      (∀ i, O i ⊆ Metric.ball (ctr i) 1) ∧
      (Set.range F ⊆ ⋃ i : Fin r, O i) ∧
      (∀ i, ContDiffOn ℝ ∞ (φloc i) (O i)) ∧
      (∀ i (x : M), F x ∈ O i → φloc i (F x) = ψ x) ∧
      (∀ i (x : M), F x ∈ O i →
        ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
          (chartAt (Coordinates d) x x)).toLinearMap)ᗮ,
        fderiv ℝ (φloc i) (F x) v = 0) := by
  have hloc : ∀ x : M, ∃ p : Set (Ambient e) × (Ambient e → ℝ),
      IsOpen p.1 ∧ F x ∈ p.1 ∧ p.1 ⊆ Metric.ball (F x) 1 ∧
      ContDiffOn ℝ ∞ p.2 p.1 ∧
      (∀ y : M, F y ∈ p.1 → p.2 (F y) = ψ y) ∧
      (∀ y : M, F y ∈ p.1 →
        ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) y).symm)
          (chartAt (Coordinates d) y y)).toLinearMap)ᗮ,
        fderiv ℝ p.2 (F y) v = 0) := fun x => by
    obtain ⟨O, φ₀, h1, h2, h3, h4, h5, h6⟩ := local_normal_extension hF hψ x
    exact ⟨⟨O, φ₀⟩, h1, h2, h3, h4, h5, h6⟩
  choose P hP using hloc
  have hK_compact : IsCompact (Set.range F) := isCompact_range hF.contMDiff.continuous
  have hK_cov : Set.range F ⊆ ⋃ x : M, (P x).1 := by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_iUnion.mpr ⟨x, (hP x).2.1⟩
  obtain ⟨t, ht_cov⟩ := hK_compact.elim_finite_subcover (fun x => (P x).1) (fun x => (hP x).1) hK_cov
  have hcard : Fintype.card ↥t = t.card := Fintype.card_coe t
  let idx : Fin t.card → M := fun i => ((Fintype.equivFinOfCardEq hcard).symm i).1
  refine ⟨t.card, fun i => (P (idx i)).1, fun i => (P (idx i)).2, fun i => F (idx i),
    fun i => (hP (idx i)).1, fun i => (hP (idx i)).2.2.1, ?_,
    fun i => (hP (idx i)).2.2.2.1, fun i => (hP (idx i)).2.2.2.2.1,
    fun i => (hP (idx i)).2.2.2.2.2⟩
  intro y hy
  rcases Set.mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hxy⟩
  let i : Fin t.card := (Fintype.equivFinOfCardEq hcard) ⟨x, hxt⟩
  have hidx : idx i = x := by simp [idx, i]
  exact Set.mem_iUnion.mpr ⟨i, by rwa [hidx]⟩

private lemma exists_euclidean_partition_of_unity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℕ}
    {s : Set E} (hs : IsClosed s) {O : Fin r → Set E} (hO : ∀ i, IsOpen (O i))
    (hcov : s ⊆ ⋃ i : Fin r, O i) :
    ∃ χ : Fin r → E → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ O i) ∧
      (∀ y ∈ s, ∑ i : Fin r, χ i y = 1) := by
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) hs O hO hcov
  refine ⟨fun i y => χ i y, fun i => contMDiff_iff_contDiff.mp (χ i).contMDiff,
    fun i => hχ_sub i, fun y hy => ?_⟩
  simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one hy

private lemma exists_smooth_compact_extension {d e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} (hψ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ ψ) :
    ∃ φ : Ambient e → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x : M, φ (F x) = ψ x) ∧
      (∀ x : M, ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
        (chartAt (Coordinates d) x x)).toLinearMap)ᗮ,
        fderiv ℝ φ (F x) v = 0) := by
  obtain ⟨r, O, φloc, ctr, hO_open, hO_ball, hK_cov, hφ_cd, hφ_eq, hφ_orth⟩ :=
    exists_finite_normal_cover hF hψ
  have hK_compact : IsCompact (Set.range F) := isCompact_range hF.contMDiff.continuous
  have hW_open : IsOpen (⋃ i : Fin r, O i) := isOpen_iUnion hO_open
  obtain ⟨U, hU_open, hKU, hU_clos_sub, _⟩ :=
    exists_open_between_and_isCompact_closure hK_compact hW_open hK_cov
  obtain ⟨χ, hχ_cd, hχ_sub, hχ_sum⟩ :=
    exists_euclidean_partition_of_unity (E := Ambient e) isClosed_closure hO_open hU_clos_sub
  let φ : Ambient e → ℝ := fun y => ∑ i : Fin r, χ i y * φloc i y
  have hterm_cd : ∀ i : Fin r, ContDiff ℝ ∞ (fun y => χ i y * φloc i y) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O i
    · exact (hχ_cd i).contDiffAt.mul ((hφ_cd i).contDiffAt ((hO_open i).mem_nhds hy))
    · have hnot : y ∉ tsupport (χ i) := fun h => hy (hχ_sub i h)
      have hev0 : (fun w => χ i w * φloc i w) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hφ_smooth : ContDiff ℝ ∞ φ := ContDiff.sum fun i _ => hterm_cd i
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i : Fin r => isCompact_closedBall (ctr i) 1) ?_
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have h0 : φ y = 0 := Finset.sum_eq_zero fun i _ => by
      have hni : y ∉ tsupport (χ i) := fun hm =>
        hnot i (Metric.ball_subset_closedBall (hO_ball i (hχ_sub i hm)))
      simp [image_eq_zero_of_notMem_tsupport hni]
    exact hy h0
  have hsum_one : ∀ y ∈ U, ∑ i : Fin r, χ i y = 1 := fun y hy => hχ_sum y (subset_closure hy)
  refine ⟨φ, hφ_smooth, hφ_supp, ?_, ?_⟩
  · intro x
    have hFxU : F x ∈ U := hKU ⟨x, rfl⟩
    have hterm : ∀ i : Fin r, χ i (F x) * φloc i (F x) = χ i (F x) * ψ x := by
      intro i
      by_cases hy : F x ∈ O i
      · rw [hφ_eq i x hy]
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hχ_sub i h))]
    simp only [φ, hterm, ← Finset.sum_mul, hsum_one (F x) hFxU, one_mul]
  · intro x v hv
    exact glued_normal_deriv_zero hO_open hφ_cd hχ_cd
      hχ_sub hU_open hsum_one hterm_cd (hKU ⟨x, rfl⟩)
      (fun i hy => hφ_eq i x hy) (fun i hy => hφ_orth i x hy v hv)

-- ============================================================================
-- PART 2: Chart-Invariance of Laplace-Beltrami, Intrinsic Gradient, Mean Zero
-- ============================================================================

private lemma laplaceBeltrami_eq_onb_hessian {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} {φ : Ambient e → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_eq : ∀ x : M, φ (F x) = ψ x)
    (hφ_orth : ∀ x : M, ∀ v ∈ (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
      (chartAt (Coordinates d) x x)).toLinearMap)ᗮ, fderiv ℝ φ (F x) v = 0)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx : x ∈ c.source)
    (b : OrthonormalBasis (Fin d) ℝ
      (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
        (chartAt (Coordinates d) x x)).toLinearMap)) :
    laplaceBeltrami (F ∘ c.symm) (ψ ∘ c.symm) (c x) =
      ∑ r : Fin d,
        fderiv ℝ (fun y => fderiv ℝ φ y (b r : Ambient e)) (F x) (b r : Ambient e) := by
  let f := F ∘ c.symm
  have hf_cd : ContDiffAt ℝ ∞ f (c x) :=
    (embedding_contDiffOn_chart hF.contMDiff hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hx))
  have hinj : Function.Injective (fderiv ℝ f (c x)) := immersion_fderiv_injective hF hc hx
  have hf_cx : f (c x) = F x := by simp [f, c.left_inv hx]
  have hT_eq : LinearMap.range (fderiv ℝ f (c x)).toLinearMap =
      LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
        (chartAt (Coordinates d) x x)).toLinearMap :=
    tangent_range_chart_indep hF.contMDiff hc
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) x) hx (mem_chart_source _ x)
  have hev_ψ : (ψ ∘ c.symm) =ᶠ[𝓝 (c x)] (φ ∘ f) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with z _
    exact (hφ_eq (c.symm z)).symm
  have hLB_congr : laplaceBeltrami f (ψ ∘ c.symm) (c x) = laplaceBeltrami f (φ ∘ f) (c x) := by
    unfold laplaceBeltrami
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev_inner :
        (fun w => volumeDensity f w * ∑ j : Fin d, (metricMatrix f w)⁻¹ i j *
          fderiv ℝ (ψ ∘ c.symm) w (coordinateVector j)) =ᶠ[𝓝 (c x)]
        (fun w => volumeDensity f w * ∑ j : Fin d, (metricMatrix f w)⁻¹ i j *
          fderiv ℝ (φ ∘ f) w (coordinateVector j)) := by
      filter_upwards [hev_ψ.eventuallyEq_nhds] with w hw
      simp only [hw.fderiv_eq]
    rw [hev_inner.fderiv_eq]
  rw [hLB_congr, laplaceBeltrami_eq_hessian_trace hf_cd hinj hφ_cd.contDiffAt (by
    rw [hf_cx, hT_eq]; exact hφ_orth x)]
  -- Build bilinear form B u v = fderiv (fun y => fderiv φ y v) (F x) u
  have hD2 : DifferentiableAt ℝ (fderiv ℝ φ) (F x) :=
    (hφ_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) (F x)
  let B : Ambient e →ₗ[ℝ] Ambient e →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ φ) (F x)).toLinearMap
  have hB_apply : ∀ u v : Ambient e,
      B u v = fderiv ℝ (fun y => fderiv ℝ φ y v) (F x) u := by
    intro u v
    have hfd : HasFDerivAt (fun y => fderiv ℝ φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) (F x))) (F x) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (F x) hD2.hasFDerivAt
    rw [hfd.fderiv]
    rfl
  let b' : OrthonormalBasis (Fin d) ℝ (LinearMap.range (fderiv ℝ f (c x)).toLinearMap) :=
    b.map (LinearIsometryEquiv.ofEq _ _ hT_eq.symm)
  have hb'_val : ∀ r : Fin d, (b' r : Ambient e) = (b r : Ambient e) := fun _ => rfl
  have htr := metricInv_bilinear_eq_onb_trace hinj b' B
  simp_rw [hB_apply, hb'_val] at htr
  simpa [hf_cx] using htr

private lemma laplaceBeltrami_chart_indep_eigen {d e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} {lam0 : ℝ} (hψ : IsLaplaceEigenfunction (d := d) F ψ lam0)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx : x ∈ c.source) :
    laplaceBeltrami (F ∘ c.symm) (ψ ∘ c.symm) (c x) = -(lam0 * ψ x) := by
  obtain ⟨φ, hφ_cd, _, hφ_eq, hφ_orth⟩ := exists_smooth_compact_extension hF hψ.1
  let Tx := LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
    (chartAt (Coordinates d) x x)).toLinearMap
  have hdim : Module.finrank ℝ Tx = d :=
    finrank_tangent (immersion_fderiv_injective hF
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) x) (mem_chart_source _ x))
  let b : OrthonormalBasis (Fin d) ℝ Tx := (stdOrthonormalBasis ℝ Tx).reindex (finCongr hdim)
  rw [laplaceBeltrami_eq_onb_hessian hF hφ_cd hφ_eq hφ_orth hc hx b,
    ← laplaceBeltrami_eq_onb_hessian hF hφ_cd hφ_eq hφ_orth
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) x) (mem_chart_source _ x) b]
  exact hψ.2 x

private lemma integral_fderiv_compactSupport_eq_zero {d : ℕ} (hd : 0 < d)
    {u : Coordinates d → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (i : Fin d) :
    ∫ z : Coordinates d, fderiv ℝ u z (coordinateVector i) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let g : Coordinates (m + 1) → ℝ := fun z => fderiv ℝ u z (coordinateVector i)
  have hg_cont : Continuous g :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz => ?_
    by_contra hnot
    have hev : u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have h0 : g z = 0 := by
      change fderiv ℝ u z (coordinateVector i) = 0
      rw [hev.fderiv_eq, fderiv_const_apply]
      rfl
    exact hz h0
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  -- Fubini via volume_preserving_piFinSuccAbove
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hins : ∀ p : ℝ × (Fin m → ℝ),
      Fin.insertNthEquiv (fun _ : Fin (m + 1) => ℝ) i p =
        i.insertNth (α := fun _ => ℝ) p.1 p.2 := fun _ => rfl
  have h1 : ∫ z : Coordinates (m + 1), g z =
      ∫ p : ℝ × (Fin m → ℝ), g (i.insertNth (α := fun _ => ℝ) p.1 p.2) ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, hins] using (hmp.integral_comp' g).symm
  have hg_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => g (i.insertNth (α := fun _ => ℝ) p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmp_int := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurableEmbedding).mpr hg_int
    have hfn : (g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm) =
        fun p : ℝ × (Fin m → ℝ) => g (i.insertNth (α := fun _ => ℝ) p.1 p.2) :=
      funext fun _ => rfl
    rwa [hfn] at hmp_int
  rw [h1, MeasureTheory.integral_prod_symm _ hg_prod_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change ∫ t : ℝ, g (i.insertNth (α := fun _ => ℝ) t y) = 0
  -- Pick R > 0 so tsupport u ⊆ Metric.ball 0 R
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport u ⊆ Metric.ball 0 R := by
    obtain ⟨C, hC⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Coordinates (m + 1))
    refine ⟨max C 1, by positivity, hC.trans (Metric.ball_subset_ball (le_max_left C 1))⟩
  have hzero_out : ∀ t : ℝ, R ≤ |t| →
      u (i.insertNth (α := fun _ => ℝ) t y) = 0 ∧ g (i.insertNth (α := fun _ => ℝ) t y) = 0 := by
    intro t ht
    have hnot : i.insertNth (α := fun _ => ℝ) t y ∉ tsupport u := by
      intro hmem
      have hlt : ‖i.insertNth (α := fun _ => ℝ) t y‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hR_sub hmem
      have hle : |t| ≤ ‖i.insertNth (α := fun _ => ℝ) t y‖ := by
        simpa [Fin.insertNth_apply_same] using norm_le_pi_norm (i.insertNth (α := fun _ => ℝ) t y) i
      linarith
    have hu0 : u (i.insertNth (α := fun _ => ℝ) t y) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hg0 : g (i.insertNth (α := fun _ => ℝ) t y) = 0 := by
      have hev : u =ᶠ[𝓝 (i.insertNth (α := fun _ => ℝ) t y)] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      change fderiv ℝ u (i.insertNth (α := fun _ => ℝ) t y) (coordinateVector i) = 0
      rw [hev.fderiv_eq, fderiv_const_apply]; rfl
    exact ⟨hu0, hg0⟩
  have hset_eq : (∫ t : ℝ, g (i.insertNth (α := fun _ => ℝ) t y)) =
      ∫ t in Set.Ioc (-R) R, g (i.insertNth (α := fun _ => ℝ) t y) := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have habs : R ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hlt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact (hzero_out t habs).2
  rw [hset_eq, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hderiv : ∀ t ∈ Set.uIcc (-R) R,
      HasDerivAt (fun s => u (i.insertNth (α := fun _ => ℝ) s y))
        (g (i.insertNth (α := fun _ => ℝ) t y)) t := by
    intro t _
    have hline : ∀ s : ℝ, i.insertNth (α := fun _ => ℝ) s y =
        i.insertNth (α := fun _ => ℝ) 0 y + s • coordinateVector i := by
      intro s
      ext j
      by_cases hj : j = i
      · subst hj; simp [coordinateVector, Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [coordinateVector, Fin.insertNth_apply_succAbove, Fin.succAbove_ne i k]
    have hγ : HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s y) (coordinateVector i) t := by
      have h1 : HasDerivAt (fun s : ℝ => i.insertNth (α := fun _ => ℝ) 0 y + s • coordinateVector i)
          ((1 : ℝ) • coordinateVector i) t :=
        ((hasDerivAt_id t).smul_const (coordinateVector i)).const_add _
      rw [one_smul] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hline)
    exact (hu.differentiable (by simp) (i.insertNth (α := fun _ => ℝ) t y)).hasFDerivAt.comp_hasDerivAt t hγ
  have hint_ivl : IntervalIntegrable (fun t => g (i.insertNth (α := fun _ => ℝ) t y)) volume (-R) R :=
    (hg_cont.comp (by
      have : (fun t : ℝ => i.insertNth (α := fun _ => ℝ) t y) =
          fun t => i.insertNth (α := fun _ => ℝ) 0 y + t • coordinateVector i := by
        ext t j
        by_cases hj : j = i
        · subst hj; simp [coordinateVector, Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [coordinateVector, Fin.insertNth_apply_succAbove, Fin.succAbove_ne i k]
      rw [this]; exact continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl,
    (hzero_out R (by rw [abs_of_pos hR_pos])).1,
    (hzero_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])).1, sub_self]

private lemma integral_manifold_eq_chart_integral {d e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {μ : Measure M} (hvol : IsInducedVolume (d := d) F μ)
    (x₀ : M) {q : M → ℝ} (hq_cont : Continuous q)
    (hq_supp : tsupport q ⊆ (chartAt (Coordinates d) x₀).source) :
    ∫ x, q x ∂μ =
      ∫ z in (chartAt (Coordinates d) x₀).target,
        q ((chartAt (Coordinates d) x₀).symm z) *
          volumeDensity (F ∘ (chartAt (Coordinates d) x₀).symm) z ∂volume := by
  classical
  let c := chartAt (Coordinates d) x₀
  have h1 : ∫ x, q x ∂μ = ∫ x in c.source, q x ∂μ := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hq_supp h))
  let q_ext : Coordinates d → ℝ := fun z => if z ∈ c.target then q (c.symm z) else 0
  have hc_aemeas : AEMeasurable c (μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  have hK_comp : IsCompact (c '' tsupport q) :=
    (isClosed_tsupport q).isCompact.image_of_continuousOn (c.continuousOn.mono hq_supp)
  have hK_sub : c '' tsupport q ⊆ c.target := by
    rintro _ ⟨y, hy, rfl⟩; exact c.map_source (hq_supp hy)
  have hq_ext_cont : Continuous q_ext := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hzt : z ∈ c.target
    · have hcont : ContinuousAt (q ∘ c.symm) z :=
        (hq_cont.continuousAt.comp (c.continuousAt_symm hzt))
      have hev : q_ext =ᶠ[𝓝 z] (q ∘ c.symm) := by
        filter_upwards [c.open_target.mem_nhds hzt] with w hw; simp [q_ext, hw]
      exact hcont.congr hev.symm
    · have hnot : z ∉ c '' tsupport q := fun hm => hzt (hK_sub hm)
      have hev : q_ext =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with w hw
        by_cases hwt : w ∈ c.target
        · have hnot' : c.symm w ∉ tsupport q := fun hm => hw ⟨c.symm w, hm, c.right_inv hwt⟩
          simp [q_ext, hwt, image_eq_zero_of_notMem_tsupport hnot']
        · simp [q_ext, hwt]
      exact continuousAt_const.congr hev.symm
  have hq_ext_meas : AEStronglyMeasurable q_ext (Measure.map c (μ.restrict c.source)) :=
    hq_ext_cont.aestronglyMeasurable
  have h2 : ∫ x in c.source, q x ∂μ = ∫ z, q_ext z ∂(Measure.map c (μ.restrict c.source)) := by
    rw [MeasureTheory.integral_map hc_aemeas hq_ext_meas]
    refine MeasureTheory.setIntegral_congr_fun c.open_source.measurableSet fun x hx => ?_
    simp only [q_ext, c.map_source hx, ↓reduceIte, c.left_inv hx]
  rw [h1, h2, hvol x₀]
  have hvd_cont : ContinuousOn (volumeDensity (F ∘ c.symm)) c.target := by
    intro z hz
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x₀
    have hf_cd := (embedding_contDiffOn_chart hF.contMDiff hc_max).contDiffAt (c.open_target.mem_nhds hz)
    have hinj : Function.Injective (fderiv ℝ (F ∘ c.symm) z) := by
      have hcz : c (c.symm z) = z := c.right_inv hz
      rw [← hcz]
      exact immersion_fderiv_injective hF hc_max (c.map_target hz)
    exact (volumeDensity_contDiffAt hf_cd hinj).continuousAt.continuousWithinAt
  have hdens_aemeas : AEMeasurable
      (fun z => ENNReal.ofReal (volumeDensity (F ∘ c.symm) z))
      (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hvd_cont).aemeasurable c.open_target.measurableSet
  have hdens_fin : ∀ᵐ z ∂(volume.restrict c.target),
      ENNReal.ofReal (volumeDensity (F ∘ c.symm) z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [restrict_withDensity c.open_target.measurableSet,
    integral_withDensity_eq_integral_toReal_smul₀ hdens_aemeas hdens_fin]
  refine MeasureTheory.setIntegral_congr_fun c.open_target.measurableSet fun z hz => ?_
  have hnn : 0 ≤ volumeDensity (F ∘ c.symm) z := Real.sqrt_nonneg _
  simp only [q_ext, hz, ↓reduceIte, smul_eq_mul, ENNReal.toReal_ofReal hnn, mul_comm]
  rfl

private def chartGrad {d e : ℕ} {M : Type} [TopologicalSpace M]
    (F : M → Ambient e) (c : OpenPartialHomeomorph M (Coordinates d))
    (u : M → ℝ) (x : M) : Ambient e :=
  ∑ i : Fin d,
    (∑ j : Fin d, (metricMatrix (F ∘ c.symm) (c x))⁻¹ i j *
      fderiv ℝ (u ∘ c.symm) (c x) (coordinateVector j)) •
    fderiv ℝ (F ∘ c.symm) (c x) (coordinateVector i)

private lemma chartGrad_mem_tangent {d e : ℕ} {M : Type} [TopologicalSpace M]
    (F : M → Ambient e) (c : OpenPartialHomeomorph M (Coordinates d))
    (u : M → ℝ) (x : M) :
    chartGrad F c u x ∈ LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨coordinateVector i, rfl⟩

private lemma chartGrad_inner_fderiv {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (u : M → ℝ) {x : M} (hx : x ∈ c.source) (v : Coordinates d) :
    inner ℝ (chartGrad F c u x) (fderiv ℝ (F ∘ c.symm) (c x) v) =
      fderiv ℝ (u ∘ c.symm) (c x) v := by
  have hinj := immersion_fderiv_injective hF hc hx
  rw [coord_eq_sum_single v, map_sum, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, real_inner_smul_right, smul_eq_mul]
  congr 1
  simp only [chartGrad, sum_inner, real_inner_smul_left]
  have hswap :
      ∑ i : Fin d,
        (∑ j : Fin d, (metricMatrix (F ∘ c.symm) (c x))⁻¹ i j *
          fderiv ℝ (u ∘ c.symm) (c x) (coordinateVector j)) *
          inner ℝ (fderiv ℝ (F ∘ c.symm) (c x) (coordinateVector i))
            (fderiv ℝ (F ∘ c.symm) (c x) (coordinateVector k)) =
      ∑ j : Fin d,
        (∑ i : Fin d, (metricMatrix (F ∘ c.symm) (c x))⁻¹ j i *
          metricMatrix (F ∘ c.symm) (c x) i k) *
          fderiv ℝ (u ∘ c.symm) (c x) (coordinateVector j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [metricMatrix_inv_symm i j]
    simp only [metricMatrix]
    ring
  rw [hswap]
  have hrow : ∀ j : Fin d,
      (∑ i : Fin d, (metricMatrix (F ∘ c.symm) (c x))⁻¹ j i *
        metricMatrix (F ∘ c.symm) (c x) i k) = if j = k then 1 else 0 := fun j => by
    have := congr_fun (congr_fun (metricMatrix_inv_mul hinj) j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp [hrow]

private lemma chartGrad_chart_indep {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {u : M → ℝ} (hu : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u)
    {c₁ c₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hc₁ : c₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hc₂ : c₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {x : M} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    chartGrad F c₁ u x = chartGrad F c₂ u x := by
  have hT_eq := tangent_range_chart_indep hF.contMDiff hc₁ hc₂ hx₁ hx₂
  have hmem : chartGrad F c₁ u x - chartGrad F c₂ u x ∈
      LinearMap.range (fderiv ℝ (F ∘ c₁.symm) (c₁ x)).toLinearMap :=
    Submodule.sub_mem _ (chartGrad_mem_tangent F c₁ u x)
      (hT_eq.symm ▸ chartGrad_mem_tangent F c₂ u x)
  suffices horth : ∀ v : Coordinates d,
      inner ℝ (chartGrad F c₁ u x - chartGrad F c₂ u x)
        (fderiv ℝ (F ∘ c₁.symm) (c₁ x) v) = 0 by
    rcases hmem with ⟨v, hv⟩
    have hv' : fderiv ℝ (F ∘ c₁.symm) (c₁ x) v = chartGrad F c₁ u x - chartGrad F c₂ u x := hv
    have h0 := horth v
    rw [hv', inner_self_eq_zero] at h0
    exact sub_eq_zero.mp h0
  intro v
  rw [inner_sub_left, chartGrad_inner_fderiv hF hc₁ u hx₁ v]
  -- Chain rule for F ∘ c₁.symm and u ∘ c₁.symm via c₂ ∘ c₁.symm
  have hd_tr : DifferentiableAt ℝ (c₂ ∘ c₁.symm) (c₁ x) :=
    (chart_change_contDiffAt hc₁ hc₂ hx₁ hx₂).differentiableAt (by simp)
  have heq_pt : (c₂ ∘ c₁.symm) (c₁ x) = c₂ x := by simp [c₁.left_inv hx₁]
  have hF_chain : fderiv ℝ (F ∘ c₁.symm) (c₁ x) v =
      fderiv ℝ (F ∘ c₂.symm) (c₂ x) (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x) v) := by
    have hev : (F ∘ c₁.symm) =ᶠ[𝓝 (c₁ x)] (F ∘ c₂.symm) ∘ (c₂ ∘ c₁.symm) := by
      have hopen := (c₁.symm.trans c₂).open_source
      have hmem0 : c₁ x ∈ (c₁.symm.trans c₂).source :=
        ⟨c₁.map_source hx₁, by simpa [c₁.left_inv hx₁] using hx₂⟩
      filter_upwards [hopen.mem_nhds hmem0] with z hz
      have hz2 : c₁.symm z ∈ c₂.source := hz.2
      simp only [Function.comp_apply]; rw [c₂.left_inv hz2]
    have hd2 : HasFDerivAt (F ∘ c₂.symm) (fderiv ℝ (F ∘ c₂.symm) (c₂ x)) ((c₂ ∘ c₁.symm) (c₁ x)) := by
      rw [heq_pt]
      exact (((embedding_contDiffOn_chart hF.contMDiff hc₂).contDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hx₂))).differentiableAt (by simp)).hasFDerivAt
    rw [((hd2.comp (c₁ x) hd_tr.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
    rfl
  have hu_chain : fderiv ℝ (u ∘ c₁.symm) (c₁ x) v =
      fderiv ℝ (u ∘ c₂.symm) (c₂ x) (fderiv ℝ (c₂ ∘ c₁.symm) (c₁ x) v) := by
    have hev : (u ∘ c₁.symm) =ᶠ[𝓝 (c₁ x)] (u ∘ c₂.symm) ∘ (c₂ ∘ c₁.symm) := by
      have hopen := (c₁.symm.trans c₂).open_source
      have hmem0 : c₁ x ∈ (c₁.symm.trans c₂).source :=
        ⟨c₁.map_source hx₁, by simpa [c₁.left_inv hx₁] using hx₂⟩
      filter_upwards [hopen.mem_nhds hmem0] with z hz
      have hz2 : c₁.symm z ∈ c₂.source := hz.2
      simp only [Function.comp_apply]; rw [c₂.left_inv hz2]
    have hd2 : HasFDerivAt (u ∘ c₂.symm) (fderiv ℝ (u ∘ c₂.symm) (c₂ x)) ((c₂ ∘ c₁.symm) (c₁ x)) := by
      rw [heq_pt]
      exact (((smooth_fun_contDiffOn_chart hu hc₂).contDiffAt
        (c₂.open_target.mem_nhds (c₂.map_source hx₂))).differentiableAt (by simp)).hasFDerivAt
    rw [((hd2.comp (c₁ x) hd_tr.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
    rfl
  rw [hF_chain, hu_chain, chartGrad_inner_fderiv hF hc₂ u hx₂, sub_self]

private lemma inner_chartGrad_eq {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {c : OpenPartialHomeomorph M (Coordinates d)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (u₁ u₂ : M → ℝ) {x : M} (hx : x ∈ c.source) :
    inner ℝ (chartGrad F c u₁ x) (chartGrad F c u₂ x) =
      ∑ i : Fin d, ∑ j : Fin d,
        (metricMatrix (F ∘ c.symm) (c x))⁻¹ i j *
          fderiv ℝ (u₁ ∘ c.symm) (c x) (coordinateVector i) *
          fderiv ℝ (u₂ ∘ c.symm) (c x) (coordinateVector j) := by
  conv_lhs => arg 3; unfold chartGrad
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, chartGrad_inner_fderiv hF hc u₁ hx (coordinateVector i),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma inner_gradM_continuous {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {u₁ u₂ : M → ℝ}
    (hu₁ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u₁)
    (hu₂ : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ u₂) :
    Continuous (fun x => inner ℝ (chartGrad F (chartAt (Coordinates d) x) u₁ x)
      (chartGrad F (chartAt (Coordinates d) x) u₂ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let cx := chartAt (Coordinates d) x
  have hcx := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x
  have hev : (fun y => inner ℝ (chartGrad F (chartAt (Coordinates d) y) u₁ y)
      (chartGrad F (chartAt (Coordinates d) y) u₂ y)) =ᶠ[𝓝 x]
      fun y => ∑ i : Fin d, ∑ j : Fin d,
        (metricMatrix (F ∘ cx.symm) (cx y))⁻¹ i j *
          fderiv ℝ (u₁ ∘ cx.symm) (cx y) (coordinateVector i) *
          fderiv ℝ (u₂ ∘ cx.symm) (cx y) (coordinateVector j) := by
    filter_upwards [cx.open_source.mem_nhds (mem_chart_source _ x)] with y hy
    rw [chartGrad_chart_indep hF hu₁
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) y) hcx
        (mem_chart_source _ y) hy,
      chartGrad_chart_indep hF hu₂
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) y) hcx
        (mem_chart_source _ y) hy,
      inner_chartGrad_eq hF hcx u₁ u₂ hy]
  refine ContinuousAt.congr ?_ hev.symm
  have hfx := (embedding_contDiffOn_chart hF.contMDiff hcx).contDiffAt
    (cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x)))
  have hu₁x := (smooth_fun_contDiffOn_chart hu₁ hcx).contDiffAt
    (cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x)))
  have hu₂x := (smooth_fun_contDiffOn_chart hu₂ hcx).contDiffAt
    (cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x)))
  have hinjx := immersion_fderiv_injective hF hcx (mem_chart_source _ x)
  have hsum_cd : ContDiffAt ℝ ∞ (fun z => ∑ i : Fin d, ∑ j : Fin d,
      (metricMatrix (F ∘ cx.symm) z)⁻¹ i j *
        fderiv ℝ (u₁ ∘ cx.symm) z (coordinateVector i) *
        fderiv ℝ (u₂ ∘ cx.symm) z (coordinateVector j)) (cx x) :=
    ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((contDiffAt_matrix_inv_entry (fun a b => metricMatrix_contDiffAt hfx a b)
        (metricMatrix_det_pos hinjx).ne' i j).mul
        ((hu₁x.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
          contDiffAt_const)).mul
        ((hu₂x.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
          contDiffAt_const)
  exact hsum_cd.continuousAt.comp (cx.continuousAt (mem_chart_source _ x))

private lemma eigenfunction_integral_zero {d e : ℕ} (hd : 2 ≤ d)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {μ : Measure M} (hvol : IsInducedVolume (d := d) F μ)
    (hfin : μ Set.univ < ⊤)
    {ψ : M → ℝ} {lam0 : ℝ} (hlam : 0 < lam0)
    (hψ : IsLaplaceEigenfunction (d := d) F ψ lam0) :
    ∫ x, ψ x ∂μ = 0 := by
  classical
  have : IsFiniteMeasure μ := ⟨hfin⟩
  -- Finite open cover of compact M by chartAt sources
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Coordinates d) x).source)
    (fun x => (chartAt (Coordinates d) x).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  have ht_cov' : (Set.univ : Set M) ⊆ ⋃ m : ↥t, (chartAt (Coordinates d) m.1).source := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (ht_cov hx) with ⟨y, hyt, hxy⟩
    exact Set.mem_iUnion.mpr ⟨⟨y, hyt⟩, hxy⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Coordinates d))
    isClosed_univ (fun m : ↥t => (chartAt (Coordinates d) m.1).source)
    (fun m => (chartAt (Coordinates d) m.1).open_source) ht_cov'
  let gradM : (M → ℝ) → M → Ambient e := fun u x => chartGrad F (chartAt (Coordinates d) x) u x
  -- For each m : ↥t, IBP in chart c_m gives ∫ ρ m * (-lam0 * ψ) + ∫ ⟪gradM (ρ m), gradM ψ⟫ = 0
  have hIBP : ∀ m : ↥t,
      (∫ x, ρ m x * (-(lam0 * ψ x)) ∂μ) +
      (∫ x, inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x) ∂μ) = 0 := by
    intro m
    let c := chartAt (Coordinates d) m.1
    have hc : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) m.1
    let f := F ∘ c.symm
    let h := ψ ∘ c.symm
    let r := (fun y => ρ m y) ∘ c.symm
    have hf_cd : ContDiffOn ℝ ∞ f c.target := embedding_contDiffOn_chart hF.contMDiff hc
    have hh_cd : ContDiffOn ℝ ∞ h c.target := smooth_fun_contDiffOn_chart hψ.1 hc
    have hr_cd : ContDiffOn ℝ ∞ r c.target := smooth_fun_contDiffOn_chart (ρ m).contMDiff hc
    have hinj : ∀ z ∈ c.target, Function.Injective (fderiv ℝ f z) := fun z hz => by
      rw [← c.right_inv hz]; exact immersion_fderiv_injective hF hc (c.map_target hz)
    -- Compact subset K_m = c '' tsupport (ρ m) ⊆ c.target
    have hK_comp : IsCompact (c '' tsupport (fun y => ρ m y)) :=
      ((isClosed_tsupport _).isCompact).image_of_continuousOn
        (c.continuousOn.mono (hρ_sub m))
    have hK_sub : c '' tsupport (fun y => ρ m y) ⊆ c.target := by
      rintro _ ⟨y, hy, rfl⟩; exact c.map_source (hρ_sub m hy)
    -- Define compactly supported C^∞ vector field V i on Coordinates d
    let V : Fin d → Coordinates d → ℝ := fun i z =>
      if z ∈ c.target then
        r z * (volumeDensity f z * ∑ j : Fin d, (metricMatrix f z)⁻¹ i j *
          fderiv ℝ h z (coordinateVector j))
      else 0
    have hV_zero_compl : ∀ i z, z ∉ c '' tsupport (fun y => ρ m y) → V i z = 0 := by
      intro i z hz
      by_cases hzt : z ∈ c.target
      · have hnot : c.symm z ∉ tsupport (fun y => ρ m y) := fun hm =>
          hz ⟨c.symm z, hm, c.right_inv hzt⟩
        have hr0 : r z = 0 := image_eq_zero_of_notMem_tsupport (f := fun y => ρ m y) hnot
        simp [V, hzt, hr0]
      · simp [V, hzt]
    have hV_cd : ∀ i, ContDiff ℝ 1 (V i) := by
      intro i
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzt : z ∈ c.target
      · have hfz : ContDiffAt ℝ ∞ f z := hf_cd.contDiffAt (c.open_target.mem_nhds hzt)
        have hhz : ContDiffAt ℝ ∞ h z := hh_cd.contDiffAt (c.open_target.mem_nhds hzt)
        have hrz : ContDiffAt ℝ ∞ r z := hr_cd.contDiffAt (c.open_target.mem_nhds hzt)
        have hG_cd : ∀ a b, ContDiffAt ℝ ∞ (fun w => metricMatrix f w a b) z :=
          fun a b => metricMatrix_contDiffAt hfz a b
        have hGinv_cd : ∀ a b, ContDiffAt ℝ ∞ (fun w => (metricMatrix f w)⁻¹ a b) z :=
          fun a b => contDiffAt_matrix_inv_entry hG_cd (metricMatrix_det_pos (hinj z hzt)).ne' a b
        have hvd_cd : ContDiffAt ℝ ∞ (volumeDensity f) z := volumeDensity_contDiffAt hfz (hinj z hzt)
        have hdh_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => fderiv ℝ h w (coordinateVector j)) z := fun j =>
          (hhz.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
        have hcd_loc : ContDiffAt ℝ 1
            (fun w => r w * (volumeDensity f w * ∑ j : Fin d, (metricMatrix f w)⁻¹ i j *
              fderiv ℝ h w (coordinateVector j))) z :=
          ((hrz.mul (hvd_cd.mul (ContDiffAt.sum fun j _ =>
            (hGinv_cd i j).mul (hdh_cd j)))).of_le (by simp))
        have hev : V i =ᶠ[𝓝 z] fun w => r w * (volumeDensity f w *
            ∑ j : Fin d, (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) := by
          filter_upwards [c.open_target.mem_nhds hzt] with w hw
          simp [V, hw]
        exact hcd_loc.congr_of_eventuallyEq hev
      · have hnot : z ∉ c '' tsupport (fun y => ρ m y) := fun hm => hzt (hK_sub hm)
        have hev : V i =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with w hw
          exact hV_zero_compl i w hw
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hV_supp : ∀ i, HasCompactSupport (V i) := fun i =>
      HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz => by
        by_contra hnot; exact hz (hV_zero_compl i z hnot)
    -- Sum of integrals of ∂_i (V i) is 0
    have hsum0 : ∫ z : Coordinates d, ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) = 0 := by
      have hint : ∀ i : Fin d, Integrable (fun z => fderiv ℝ (V i) z (coordinateVector i)) volume := by
        intro i
        have hcont : Continuous (fun z => fderiv ℝ (V i) z (coordinateVector i)) :=
          ((hV_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
        have hsupp : HasCompactSupport (fun z => fderiv ℝ (V i) z (coordinateVector i)) := by
          refine HasCompactSupport.of_support_subset_isCompact hK_comp fun z hz => ?_
          by_contra hnot
          have hev : V i =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with w hw
            exact hV_zero_compl i w hw
          have h0 : fderiv ℝ (V i) z (coordinateVector i) = 0 := by
            rw [hev.fderiv_eq, fderiv_const_apply]; rfl
          exact hz h0
        exact hcont.integrable_of_hasCompactSupport hsupp
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
      exact Finset.sum_eq_zero fun i _ =>
        integral_fderiv_compactSupport_eq_zero (by omega) (hV_cd i) (hV_supp i) i
    -- Restrict integral to c.target (integrand is 0 outside c.target)
    have hsum0_tgt :
        ∫ z in c.target, ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) = 0 := by
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hsum0
      · intro z hzt
        have hnot : z ∉ c '' tsupport (fun y => ρ m y) := fun hm => hzt (hK_sub hm)
        refine Finset.sum_eq_zero fun i _ => ?_
        have hev : V i =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnot] with w hw
          exact hV_zero_compl i w hw
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
    -- Compute integrand on c.target
    have hintegrand_eq : ∀ z ∈ c.target,
        ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) =
          (ρ m (c.symm z) * (-(lam0 * ψ (c.symm z))) +
            inner ℝ (gradM (fun y => ρ m y) (c.symm z)) (gradM ψ (c.symm z))) *
            volumeDensity f z := by
      intro z hz
      have hfz : ContDiffAt ℝ ∞ f z := hf_cd.contDiffAt (c.open_target.mem_nhds hz)
      have hhz : ContDiffAt ℝ ∞ h z := hh_cd.contDiffAt (c.open_target.mem_nhds hz)
      have hrz : ContDiffAt ℝ ∞ r z := hr_cd.contDiffAt (c.open_target.mem_nhds hz)
      have hG_cd : ∀ a b, ContDiffAt ℝ ∞ (fun w => metricMatrix f w a b) z :=
        fun a b => metricMatrix_contDiffAt hfz a b
      have hGinv_cd : ∀ a b, ContDiffAt ℝ ∞ (fun w => (metricMatrix f w)⁻¹ a b) z :=
        fun a b => contDiffAt_matrix_inv_entry hG_cd (metricMatrix_det_pos (hinj z hz)).ne' a b
      have hvd_cd : ContDiffAt ℝ ∞ (volumeDensity f) z := volumeDensity_contDiffAt hfz (hinj z hz)
      have hdh_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => fderiv ℝ h w (coordinateVector j)) z := fun j =>
        (hhz.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const
      have hterm : ∀ i : Fin d,
          fderiv ℝ (V i) z (coordinateVector i) =
            fderiv ℝ r z (coordinateVector i) *
              (volumeDensity f z * ∑ j : Fin d, (metricMatrix f z)⁻¹ i j *
                fderiv ℝ h z (coordinateVector j)) +
            r z * fderiv ℝ (fun w => volumeDensity f w * ∑ j : Fin d,
              (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z (coordinateVector i) := by
        intro i
        have hev : V i =ᶠ[𝓝 z] fun w => r w * (volumeDensity f w *
            ∑ j : Fin d, (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) := by
          filter_upwards [c.open_target.mem_nhds hz] with w hw; simp [V, hw]
        rw [hev.fderiv_eq]
        have hd1 : DifferentiableAt ℝ r z := hrz.differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun w => volumeDensity f w *
            ∑ j : Fin d, (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z :=
          (hvd_cd.mul (ContDiffAt.sum fun j _ => (hGinv_cd i j).mul (hdh_cd j))).differentiableAt (by simp)
        rw [(hd1.hasFDerivAt.fun_mul hd2.hasFDerivAt).fderiv]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hx_src : c.symm z ∈ c.source := c.map_target hz
      have hcz : c (c.symm z) = z := c.right_inv hz
      have hLB := laplaceBeltrami_chart_indep_eigen hF hψ hc hx_src
      rw [hcz] at hLB
      have hvd_pos : 0 < volumeDensity f z := Real.sqrt_pos.mpr (metricMatrix_det_pos (hinj z hz))
      have hsecond : ∑ i : Fin d, r z * fderiv ℝ (fun w => volumeDensity f w *
          ∑ j : Fin d, (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z (coordinateVector i) =
          ρ m (c.symm z) * (-(lam0 * ψ (c.symm z))) * volumeDensity f z := by
        rw [← Finset.mul_sum]
        have hdiv : (∑ i : Fin d, fderiv ℝ (fun w => volumeDensity f w *
            ∑ j : Fin d, (metricMatrix f w)⁻¹ i j * fderiv ℝ h w (coordinateVector j)) z
              (coordinateVector i)) =
            laplaceBeltrami f h z * volumeDensity f z := by
          unfold laplaceBeltrami
          have hne : volumeDensity f z ≠ 0 := hvd_pos.ne'
          field_simp [hne]
        rw [hdiv, hLB]
        change ρ m (c.symm z) * (-(lam0 * ψ (c.symm z)) * volumeDensity f z) = _
        ring
      have hfirst : ∑ i : Fin d, fderiv ℝ r z (coordinateVector i) *
          (volumeDensity f z * ∑ j : Fin d, (metricMatrix f z)⁻¹ i j *
            fderiv ℝ h z (coordinateVector j)) =
          inner ℝ (gradM (fun y => ρ m y) (c.symm z)) (gradM ψ (c.symm z)) * volumeDensity f z := by
        have hg1 : gradM (fun y => ρ m y) (c.symm z) = chartGrad F c (fun y => ρ m y) (c.symm z) :=
          chartGrad_chart_indep hF (ρ m).contMDiff
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (c.symm z)) hc
            (mem_chart_source _ _) hx_src
        have hg2 : gradM ψ (c.symm z) = chartGrad F c ψ (c.symm z) :=
          chartGrad_chart_indep hF hψ.1
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (c.symm z)) hc
            (mem_chart_source _ _) hx_src
        rw [hg1, hg2, inner_chartGrad_eq hF hc _ _ hx_src, hcz, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfirst, hsecond]
      ring
    -- Both manifold functions are continuous and supported in c.source
    have hq1_cont : Continuous (fun x => ρ m x * (-(lam0 * ψ x))) :=
      (ρ m).contMDiff.continuous.mul (continuous_const.mul hψ.1.continuous).neg
    have hq2_cont : Continuous (fun x => inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) :=
      inner_gradM_continuous hF (ρ m).contMDiff hψ.1
    have hq_sum_supp : tsupport (fun x => ρ m x * (-(lam0 * ψ x)) +
        inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) ⊆ c.source := by
      refine (tsupport_add _ _).trans (Set.union_subset ?_ ?_)
      · exact (tsupport_mul_subset_left (f := fun x => ρ m x)).trans (hρ_sub m)
      · refine (closure_minimal ?_ (isClosed_tsupport (fun y => ρ m y))).trans (hρ_sub m)
        intro x hx
        by_contra hnot
        have hev0 : (fun y => ρ m y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        have hgrad0 : gradM (fun y => ρ m y) x = 0 := by
          let cx := chartAt (Coordinates d) x
          have hev_c : ((fun y => ρ m y) ∘ cx.symm) =ᶠ[𝓝 (cx x)] fun _ => (0 : ℝ) := by
            have hcont := cx.continuousAt_symm (cx.map_source (mem_chart_source _ x))
            have heq : cx.symm (cx x) = x := cx.left_inv (mem_chart_source _ x)
            rw [← heq] at hev0
            exact hcont.eventually hev0
          change ∑ i : Fin d, (∑ j : Fin d, (metricMatrix (F ∘ cx.symm) (cx x))⁻¹ i j *
            fderiv ℝ ((fun y => ρ m y) ∘ cx.symm) (cx x) (coordinateVector j)) •
            fderiv ℝ (F ∘ cx.symm) (cx x) (coordinateVector i) = 0
          have h0 : ∀ j, fderiv ℝ ((fun y => ρ m y) ∘ cx.symm) (cx x) (coordinateVector j) = 0 := fun j => by
            rw [hev_c.fderiv_eq, fderiv_const_apply]; rfl
          simp [h0]
        exact hx (by simp [hgrad0])
    have hint1 : Integrable (fun x => ρ m x * (-(lam0 * ψ x))) μ :=
      hq1_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x => inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) μ :=
      hq2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_add hint1 hint2]
    have hq_sum_cont : Continuous (fun x => ρ m x * (-(lam0 * ψ x)) +
        inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) := hq1_cont.add hq2_cont
    rw [integral_manifold_eq_chart_integral hF hvol m.1 hq_sum_cont hq_sum_supp]
    rw [← hsum0_tgt]
    exact MeasureTheory.setIntegral_congr_fun c.open_target.measurableSet fun z hz =>
      (hintegrand_eq z hz).symm
  -- Sum hIBP over all m : ↥t
  have hsum_all :
      (∑ m : ↥t, ∫ x, ρ m x * (-(lam0 * ψ x)) ∂μ) +
      (∑ m : ↥t, ∫ x, inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x) ∂μ) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun m _ => hIBP m
  have hint_term1 : ∀ m : ↥t, Integrable (fun x => ρ m x * (-(lam0 * ψ x))) μ := fun m =>
    ((ρ m).contMDiff.continuous.mul (continuous_const.mul hψ.1.continuous).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpart1 : (∑ m : ↥t, ∫ x, ρ m x * (-(lam0 * ψ x)) ∂μ) = -(lam0 * ∫ x, ψ x ∂μ) := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun m _ => hint_term1 m)]
    have hpt : ∀ x : M, (∑ m : ↥t, ρ m x * (-(lam0 * ψ x))) = -(lam0 * ψ x) := by
      intro x
      rw [← Finset.sum_mul]
      have h1 : ∑ m : ↥t, ρ m x = 1 := by
        simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
      rw [h1, one_mul]
    simp_rw [hpt]
    rw [MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
  have hpart2 : (∑ m : ↥t, ∫ x, inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x) ∂μ) = 0 := by
    have hint_term2 : ∀ m : ↥t, Integrable (fun x => inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) μ :=
      fun m => (inner_gradM_continuous hF (ρ m).contMDiff hψ.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun m _ => hint_term2 m)]
    refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change (∑ m : ↥t, inner ℝ (gradM (fun y => ρ m y) x) (gradM ψ x)) = 0
    rw [← sum_inner]
    suffices h0 : ∑ m : ↥t, gradM (fun y => ρ m y) x = 0 by rw [h0, inner_zero_left]
    let cx := chartAt (Coordinates d) x
    have hcx := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x
    have hsum_fd : ∀ j : Fin d,
        ∑ m : ↥t, fderiv ℝ ((fun y => ρ m y) ∘ cx.symm) (cx x) (coordinateVector j) = 0 := by
      intro j
      have hfd := HasFDerivAt.fun_sum (u := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
        (((smooth_fun_contDiffOn_chart (ρ m).contMDiff hcx).contDiffAt
          (cx.open_target.mem_nhds (cx.map_source (mem_chart_source _ x)))).differentiableAt
          (by simp)).hasFDerivAt
      have heq : (fun z => ∑ m : ↥t, ((fun y => ρ m y) ∘ cx.symm) z) = fun _ => (1 : ℝ) := by
        ext z
        simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ (cx.symm z))
      have h0 : fderiv ℝ (fun z => ∑ m : ↥t, ((fun y => ρ m y) ∘ cx.symm) z) (cx x)
          (coordinateVector j) = 0 := by
        rw [heq, fderiv_const_apply]; rfl
      rw [hfd.fderiv] at h0
      simpa [FunLike.coe_sum] using h0
    simp only [gradM, chartGrad]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_smul]
    suffices hc0 : ∑ m : ↥t, ∑ j : Fin d,
        (metricMatrix (F ∘ cx.symm) (cx x))⁻¹ i j *
          fderiv ℝ ((fun y => ρ m y) ∘ cx.symm) (cx x) (coordinateVector j) = 0 by
      rw [hc0, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hsum_fd j, mul_zero]
  rw [hpart1, hpart2, add_zero] at hsum_all
  have hmul : lam0 * ∫ x, ψ x ∂μ = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hlam.ne'

-- ============================================================================
-- PART 5: Fourier Inversion, Twice Differentiation, Uniform Riemann Sum
-- ============================================================================

private lemma fourier_hessian_repr {e : ℕ} {φ : Ambient e → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    ∃ (A B M : Ambient e → ℝ),
      Continuous A ∧ Continuous B ∧
      Integrable M volume ∧
      (∀ ξ, 0 ≤ M ξ) ∧
      (∀ ξ, (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (|A ξ| + |B ξ|) ≤ M ξ) ∧
      ∀ (y u : Ambient e),
        fderiv ℝ (fun w => fderiv ℝ φ w u) y u =
          -(∫ ξ : Ambient e,
            (2 * Real.pi * inner ℝ ξ u) ^ 2 *
              (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ y) -
               B ξ * Real.sin (2 * Real.pi * inner ℝ ξ y))) := by
  let φℂ : Ambient e → ℂ := fun y => (φ y : ℂ)
  have hφℂ_cd : ContDiff ℝ ∞ φℂ := Complex.ofRealCLM.contDiff.comp hφ_cd
  have hφℂ_supp : HasCompactSupport φℂ := hφ_supp.comp_left Complex.ofReal_zero
  let Φ : SchwartzMap (Ambient e) ℂ := hφℂ_supp.toSchwartzMap hφℂ_cd
  let Ψ : SchwartzMap (Ambient e) ℂ := 𝓕 Φ
  let A : Ambient e → ℝ := fun ξ => (Ψ ξ).re
  let B : Ambient e → ℝ := fun ξ => (Ψ ξ).im
  let M : Ambient e → ℝ := fun ξ => 8 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Ψ ξ‖)
  have hA_cont : Continuous A := Complex.continuous_re.comp Ψ.continuous
  have hB_cont : Continuous B := Complex.continuous_im.comp Ψ.continuous
  have hM_int : Integrable M volume :=
    (SchwartzMap.integrable_pow_mul (volume : Measure (Ambient e)) Ψ 2).const_mul (8 * Real.pi ^ 2)
  have hM_nonneg : ∀ ξ, 0 ≤ M ξ := fun ξ => by positivity
  have hM_bound : ∀ ξ, (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (|A ξ| + |B ξ|) ≤ M ξ := by
    intro ξ
    have hA : |A ξ| ≤ ‖Ψ ξ‖ := Complex.abs_re_le_norm (Ψ ξ)
    have hB : |B ξ| ≤ ‖Ψ ξ‖ := Complex.abs_im_le_norm (Ψ ξ)
    have h1 : |A ξ| + |B ξ| ≤ 2 * ‖Ψ ξ‖ := by linarith
    have h2 : 0 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by positivity
    calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (|A ξ| + |B ξ|)
        ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (2 * ‖Ψ ξ‖) := mul_le_mul_of_nonneg_left h1 h2
      _ = M ξ := by simp only [M]; ring
  have hinv_re : ∀ y : Ambient e,
      φ y = ∫ ξ : Ambient e,
        (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ y) -
         B ξ * Real.sin (2 * Real.pi * inner ℝ ξ y)) := by
    intro y
    have hinv : (𝓕⁻ Ψ) y = Φ y := congr_arg (fun f : SchwartzMap (Ambient e) ℂ => f y)
      (FourierTransform.fourierInv_fourier_eq Φ)
    have hcoe : (𝓕⁻ Ψ) y = 𝓕⁻ (Ψ : Ambient e → ℂ) y :=
      congr_fun (SchwartzMap.fourierInv_coe Ψ) y
    rw [hcoe, Real.fourierInv_eq'] at hinv
    have hΦy : (Φ y).re = φ y := Complex.ofReal_re (φ y)
    rw [← hΦy, ← hinv]
    have hint_exp : Integrable
        (fun ξ : Ambient e => Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) • Ψ ξ) volume := by
      have hdom : Integrable Ψ volume := Ψ.integrable
      refine hdom.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)).smul Ψ.continuous).aestronglyMeasurable
      · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre := (Complex.reCLM.integral_comp_comm hint_exp).symm
    change Complex.reCLM (∫ ξ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) • Ψ ξ) = _
    rw [hre]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change (Complex.exp (↑(2 * Real.pi * inner ℝ ξ y) * Complex.I) * Ψ ξ).re = _
    rw [Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
      A, B]
    ring
  -- First derivative under the integral sign
  let K₀ : Ambient e → Ambient e → ℝ := fun y ξ =>
    A ξ * Real.cos (2 * Real.pi * inner ℝ ξ y) - B ξ * Real.sin (2 * Real.pi * inner ℝ ξ y)
  let K₁ : Ambient e → Ambient e → Ambient e →L[ℝ] ℝ := fun y ξ =>
    (-(2 * Real.pi) * (A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y) +
      B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y))) • innerSL ℝ ξ
  have hK₀_diff : ∀ (ξ y : Ambient e), HasFDerivAt (fun w => K₀ w ξ) (K₁ y ξ) y := by
    intro ξ y
    have hθ : HasFDerivAt (fun w => 2 * Real.pi * inner ℝ ξ w) ((2 * Real.pi) • innerSL ℝ ξ) y := by
      have h1 : HasFDerivAt (fun w => inner ℝ ξ w) (innerSL ℝ ξ) y := (innerSL ℝ ξ).hasFDerivAt
      exact h1.const_mul (2 * Real.pi)
    have hcos : HasFDerivAt (fun w => Real.cos (2 * Real.pi * inner ℝ ξ w))
        ((-Real.sin (2 * Real.pi * inner ℝ ξ y)) • ((2 * Real.pi) • innerSL ℝ ξ)) y :=
      (Real.hasDerivAt_cos _).comp_hasFDerivAt y hθ
    have hsin : HasFDerivAt (fun w => Real.sin (2 * Real.pi * inner ℝ ξ w))
        ((Real.cos (2 * Real.pi * inner ℝ ξ y)) • ((2 * Real.pi) • innerSL ℝ ξ)) y :=
      (Real.hasDerivAt_sin _).comp_hasFDerivAt y hθ
    have hsub := (hcos.const_mul (A ξ)).sub (hsin.const_mul (B ξ))
    have hderiv_eq : (A ξ • (-Real.sin (2 * Real.pi * inner ℝ ξ y)) • ((2 * Real.pi) • innerSL ℝ ξ) -
        B ξ • (Real.cos (2 * Real.pi * inner ℝ ξ y)) • ((2 * Real.pi) • innerSL ℝ ξ)) = K₁ y ξ := by
      ext v
      simp only [K₁, sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        innerSL_apply_apply]
      ring
    rw [← hderiv_eq]
    exact hsub
  have hnorm_innerSL : ∀ ξ : Ambient e, ‖innerSL ℝ ξ‖ ≤ ‖ξ‖ := fun ξ =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      simpa [Real.norm_eq_abs, innerSL_apply_apply] using abs_real_inner_le_norm ξ v
  have hK₁_bound : ∀ (y ξ : Ambient e), ‖K₁ y ξ‖ ≤ 4 * Real.pi * (‖ξ‖ * ‖Ψ ξ‖) := by
    intro y ξ
    rw [norm_smul, Real.norm_eq_abs]
    have hA : |A ξ| ≤ ‖Ψ ξ‖ := Complex.abs_re_le_norm (Ψ ξ)
    have hB : |B ξ| ≤ ‖Ψ ξ‖ := Complex.abs_im_le_norm (Ψ ξ)
    have hsin : |Real.sin (2 * Real.pi * inner ℝ ξ y)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (2 * Real.pi * inner ℝ ξ y)| ≤ 1 := Real.abs_cos_le_one _
    have h1 : |A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y) + B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y)| ≤
        2 * ‖Ψ ξ‖ := by
      calc |A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y) + B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y)|
          ≤ |A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y)| + |B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y)| :=
            abs_add_le _ _
        _ = |A ξ| * |Real.sin (2 * Real.pi * inner ℝ ξ y)| + |B ξ| * |Real.cos (2 * Real.pi * inner ℝ ξ y)| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖Ψ ξ‖ * 1 + ‖Ψ ξ‖ * 1 := add_le_add
            (mul_le_mul hA hsin (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hB hcos (abs_nonneg _) (norm_nonneg _))
        _ = 2 * ‖Ψ ξ‖ := by ring
    have h2 : |-(2 * Real.pi) * (A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y) +
        B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y))| ≤ 4 * Real.pi * ‖Ψ ξ‖ := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    calc |-(2 * Real.pi) * (A ξ * Real.sin (2 * Real.pi * inner ℝ ξ y) +
            B ξ * Real.cos (2 * Real.pi * inner ℝ ξ y))| * ‖innerSL ℝ ξ‖
        ≤ (4 * Real.pi * ‖Ψ ξ‖) * ‖ξ‖ :=
          mul_le_mul h2 (hnorm_innerSL ξ) (norm_nonneg _) (by positivity)
      _ = 4 * Real.pi * (‖ξ‖ * ‖Ψ ξ‖) := by ring
  have hK₀_int : ∀ y : Ambient e, Integrable (K₀ y) volume := by
    intro y
    refine (Ψ.integrable.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((hA_cont.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.inner continuous_const)))).sub
        (hB_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.inner continuous_const))))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc |K₀ y ξ|
          ≤ |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ y)| + |B ξ * Real.sin (2 * Real.pi * inner ℝ ξ y)| :=
            abs_sub _ _
        _ = |A ξ| * |Real.cos (2 * Real.pi * inner ℝ ξ y)| + |B ξ| * |Real.sin (2 * Real.pi * inner ℝ ξ y)| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖Ψ ξ‖ * 1 + ‖Ψ ξ‖ * 1 := add_le_add
            (mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (Complex.abs_im_le_norm _) (Real.abs_sin_le_one _) (abs_nonneg _) (norm_nonneg _))
        _ = 2 * ‖Ψ ξ‖ := by ring
  have hK₁_meas : ∀ y : Ambient e, AEStronglyMeasurable (K₁ y) volume := by
    intro y
    have hc : Continuous (K₁ y) :=
      ((continuous_const.mul
        ((hA_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.inner continuous_const)))).add
         (hB_cont.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.inner continuous_const)))))).smul
        (innerSL ℝ).continuous)
    exact hc.aestronglyMeasurable
  have hK₁_int : ∀ y : Ambient e, Integrable (K₁ y) volume := fun y =>
    ((SchwartzMap.integrable_pow_mul (volume : Measure (Ambient e)) Ψ 1).const_mul (4 * Real.pi)).mono'
      (hK₁_meas y) (Eventually.of_forall fun ξ => by simpa using hK₁_bound y ξ)
  have hfderiv1 : ∀ (y u : Ambient e),
      fderiv ℝ φ y u = ∫ ξ : Ambient e, K₁ y ξ u := by
    intro y u
    have hfd : HasFDerivAt (fun w => ∫ ξ, K₀ w ξ) (∫ ξ, K₁ y ξ) y :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
        (Eventually.of_forall fun w => (hK₀_int w).aestronglyMeasurable)
        (hK₀_int y) (hK₁_meas y)
        (Eventually.of_forall fun ξ w _ => hK₁_bound w ξ)
        (by simpa using (SchwartzMap.integrable_pow_mul (volume : Measure (Ambient e)) Ψ 1).const_mul (4 * Real.pi))
        (Eventually.of_forall fun ξ w _ => hK₀_diff ξ w)
    have hφ_eq_int : φ = fun w => ∫ ξ, K₀ w ξ := funext hinv_re
    rw [hφ_eq_int, hfd.fderiv]
    exact ContinuousLinearMap.integral_apply (hK₁_int y) u
  -- Second derivative under the integral sign for fixed u
  refine ⟨A, B, M, hA_cont, hB_cont, hM_int, hM_nonneg, hM_bound, ?_⟩
  intro y u
  let L₁ : Ambient e → Ambient e → ℝ := fun w ξ => K₁ w ξ u
  let L₂ : Ambient e → Ambient e → Ambient e →L[ℝ] ℝ := fun w ξ =>
    (-(2 * Real.pi) ^ 2 * inner ℝ ξ u * K₀ w ξ) • innerSL ℝ ξ
  have hL₁_diff : ∀ (ξ w : Ambient e), HasFDerivAt (fun x => L₁ x ξ) (L₂ w ξ) w := by
    intro ξ w
    have hθ : HasFDerivAt (fun x => 2 * Real.pi * inner ℝ ξ x) ((2 * Real.pi) • innerSL ℝ ξ) w :=
      ((innerSL ℝ ξ).hasFDerivAt).const_mul (2 * Real.pi)
    have hsin : HasFDerivAt (fun x => Real.sin (2 * Real.pi * inner ℝ ξ x))
        ((Real.cos (2 * Real.pi * inner ℝ ξ w)) • ((2 * Real.pi) • innerSL ℝ ξ)) w :=
      (Real.hasDerivAt_sin _).comp_hasFDerivAt w hθ
    have hcos : HasFDerivAt (fun x => Real.cos (2 * Real.pi * inner ℝ ξ x))
        ((-Real.sin (2 * Real.pi * inner ℝ ξ w)) • ((2 * Real.pi) • innerSL ℝ ξ)) w :=
      (Real.hasDerivAt_cos _).comp_hasFDerivAt w hθ
    have hsum := ((hsin.const_mul (A ξ)).add (hcos.const_mul (B ξ))).const_mul
      (-(2 * Real.pi) * inner ℝ ξ u)
    have heq : (fun x => L₁ x ξ) = fun x =>
        (-(2 * Real.pi) * inner ℝ ξ u) *
          (A ξ * Real.sin (2 * Real.pi * inner ℝ ξ x) +
           B ξ * Real.cos (2 * Real.pi * inner ℝ ξ x)) := by
      ext x
      simp only [L₁, K₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rw [heq]
    have hderiv_eq : ((-(2 * Real.pi) * inner ℝ ξ u) •
        (A ξ • (Real.cos (2 * Real.pi * inner ℝ ξ w)) • ((2 * Real.pi) • innerSL ℝ ξ) +
         B ξ • (-Real.sin (2 * Real.pi * inner ℝ ξ w)) • ((2 * Real.pi) • innerSL ℝ ξ))) = L₂ w ξ := by
      ext v
      simp only [L₂, K₀, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rw [← hderiv_eq]
    exact hsum
  have hL₂_bound : ∀ (w ξ : Ambient e), ‖L₂ w ξ‖ ≤ ‖u‖ * M ξ := by
    intro w ξ
    rw [norm_smul, Real.norm_eq_abs]
    have hK0 : |K₀ w ξ| ≤ |A ξ| + |B ξ| := by
      calc |K₀ w ξ|
          ≤ |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ w)| + |B ξ * Real.sin (2 * Real.pi * inner ℝ ξ w)| :=
            abs_sub _ _
        _ = |A ξ| * |Real.cos (2 * Real.pi * inner ℝ ξ w)| + |B ξ| * |Real.sin (2 * Real.pi * inner ℝ ξ w)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |A ξ| * 1 + |B ξ| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |A ξ| + |B ξ| := by ring
    have hcs : |inner ℝ ξ u| ≤ ‖ξ‖ * ‖u‖ := abs_real_inner_le_norm ξ u
    have hpi : 0 ≤ (2 * Real.pi) ^ 2 := by positivity
    calc |-(2 * Real.pi) ^ 2 * inner ℝ ξ u * K₀ w ξ| * ‖innerSL ℝ ξ‖
        ≤ |-(2 * Real.pi) ^ 2 * inner ℝ ξ u * K₀ w ξ| * ‖ξ‖ :=
          mul_le_mul_of_nonneg_left (hnorm_innerSL ξ) (abs_nonneg _)
      _ = (2 * Real.pi) ^ 2 * |inner ℝ ξ u| * |K₀ w ξ| * ‖ξ‖ := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi]
      _ ≤ (2 * Real.pi) ^ 2 * (‖ξ‖ * ‖u‖) * (|A ξ| + |B ξ|) * ‖ξ‖ := by
          gcongr
      _ = ‖u‖ * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (|A ξ| + |B ξ|)) := by ring
      _ ≤ ‖u‖ * M ξ := mul_le_mul_of_nonneg_left (hM_bound ξ) (norm_nonneg _)
  have hL₁_int : ∀ w : Ambient e, Integrable (L₁ w) volume := fun w =>
    (ContinuousLinearMap.apply ℝ ℝ u).integrable_comp (hK₁_int w)
  have hL₂_meas : AEStronglyMeasurable (L₂ y) volume := by
    have hc : Continuous (L₂ y) :=
      (((continuous_const.mul (continuous_id.inner continuous_const)).mul
        ((hA_cont.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_id.inner continuous_const)))).sub
         (hB_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.inner continuous_const)))))).smul
        (innerSL ℝ).continuous)
    exact hc.aestronglyMeasurable
  have hL₂_int : Integrable (L₂ y) volume :=
    (hM_int.const_mul ‖u‖).mono' hL₂_meas (Eventually.of_forall fun ξ => hL₂_bound y ξ)
  have hfd2 : HasFDerivAt (fun w => ∫ ξ, L₁ w ξ) (∫ ξ, L₂ y ξ) y :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun w => (hL₁_int w).aestronglyMeasurable)
      (hL₁_int y) hL₂_meas
      (Eventually.of_forall fun ξ w _ => hL₂_bound w ξ)
      (hM_int.const_mul ‖u‖)
      (Eventually.of_forall fun ξ w _ => hL₁_diff ξ w)
  have hfn_eq : (fun w => fderiv ℝ φ w u) = fun w => ∫ ξ, L₁ w ξ := funext fun w => hfderiv1 w u
  rw [hfn_eq, hfd2.fderiv, ContinuousLinearMap.integral_apply hL₂_int u, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [L₂, K₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma starProjection_congr {e : ℕ} {T₁ T₂ : Submodule ℝ (Ambient e)}
    (h : T₁ = T₂) (v : Ambient e) : T₁.starProjection v = T₂.starProjection v := by
  subst h; rfl

private lemma continuous_starProjection_norm_sq {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F) :
    Continuous (fun p : M × Ambient e =>
      ‖(LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) p.1).symm)
        (chartAt (Coordinates d) p.1 p.1)).toLinearMap).starProjection p.2‖ ^ 2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, v₀⟩
  let c := chartAt (Coordinates d) x₀
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x₀
  have hev : (fun p : M × Ambient e =>
      ‖(LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) p.1).symm)
        (chartAt (Coordinates d) p.1 p.1)).toLinearMap).starProjection p.2‖ ^ 2) =ᶠ[𝓝 (x₀, v₀)]
      fun p : M × Ambient e =>
        ∑ i : Fin d, ∑ j : Fin d,
          (metricMatrix (F ∘ c.symm) (c p.1))⁻¹ i j *
            inner ℝ p.2 (fderiv ℝ (F ∘ c.symm) (c p.1) (coordinateVector i)) *
            inner ℝ p.2 (fderiv ℝ (F ∘ c.symm) (c p.1) (coordinateVector j)) := by
    have hnhd : c.source ×ˢ (Set.univ : Set (Ambient e)) ∈ 𝓝 (x₀, v₀) :=
      (c.open_source.prod isOpen_univ).mem_nhds ⟨mem_chart_source _ x₀, trivial⟩
    filter_upwards [hnhd] with p hp
    have hx : p.1 ∈ c.source := hp.1
    have hT := tangent_range_chart_indep hF.contMDiff
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) p.1) hc
      (mem_chart_source _ p.1) hx
    rw [starProjection_congr hT p.2,
      norm_sq_starProjection_eq_sum (immersion_fderiv_injective hF hc hx) p.2]
  refine ContinuousAt.congr ?_ hev.symm
  have hfx := (embedding_contDiffOn_chart hF.contMDiff hc).contDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x₀)))
  have hinjx := immersion_fderiv_injective hF hc (mem_chart_source _ x₀)
  let expr : Coordinates d × Ambient e → ℝ := fun q =>
    ∑ i : Fin d, ∑ j : Fin d,
      (metricMatrix (F ∘ c.symm) q.1)⁻¹ i j *
        inner ℝ q.2 (fderiv ℝ (F ∘ c.symm) q.1 (coordinateVector i)) *
        inner ℝ q.2 (fderiv ℝ (F ∘ c.symm) q.1 (coordinateVector j))
  have hcd_pair : ContDiffAt ℝ ∞ expr (c x₀, v₀) := by
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    have hGinv : ContDiffAt ℝ ∞ (fun q : Coordinates d × Ambient e =>
        (metricMatrix (F ∘ c.symm) q.1)⁻¹ i j) (c x₀, v₀) :=
      (contDiffAt_matrix_inv_entry (fun a b => metricMatrix_contDiffAt hfx a b)
        (metricMatrix_det_pos hinjx).ne' i j).comp (c x₀, v₀) contDiffAt_fst
    have hdi : ContDiffAt ℝ ∞ (fun q : Coordinates d × Ambient e =>
        fderiv ℝ (F ∘ c.symm) q.1 (coordinateVector i)) (c x₀, v₀) :=
      ((hfx.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiffAt_const).comp (c x₀, v₀) contDiffAt_fst
    have hdj : ContDiffAt ℝ ∞ (fun q : Coordinates d × Ambient e =>
        fderiv ℝ (F ∘ c.symm) q.1 (coordinateVector j)) (c x₀, v₀) :=
      ((hfx.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
        contDiffAt_const).comp (c x₀, v₀) contDiffAt_fst
    exact (hGinv.mul (contDiffAt_snd.inner ℝ hdi)).mul (contDiffAt_snd.inner ℝ hdj)
  have hmap_cont : ContinuousAt (fun p : M × Ambient e => (c p.1, p.2)) (x₀, v₀) :=
    (c.continuousAt (mem_chart_source _ x₀)).prodMap continuousAt_id
  exact ContinuousAt.comp (g := expr) (f := fun p : M × Ambient e => (c p.1, p.2))
    hcd_pair.continuousAt hmap_cont

private lemma compact_cube_riemann_approx {e : ℕ} {M : Type} [TopologicalSpace M]
    [CompactSpace M]
    {G : M × (Fin e → ℝ) → ℝ} (hG_cont : Continuous G)
    {Mdom : (Fin e → ℝ) → ℝ} (hM_int : Integrable Mdom volume)
    (hM_bound : ∀ x w, |G (x, w)| ≤ Mdom w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (wt : Fin K → ℝ) (pts : Fin K → (Fin e → ℝ)),
      (∀ k, 0 ≤ wt k) ∧
      ∀ x : M, |(∫ w : Fin e → ℝ, G (x, w)) - ∑ k : Fin K, wt k * G (x, pts k)| ≤ ε := by
  classical
  -- Step 1: Truncate to cube Q R = [-R, R)^e so tail of Mdom is ≤ ε / 2
  let Q : ℕ → Set (Fin e → ℝ) := fun R => Set.pi Set.univ fun _ => Set.Ico (-(R : ℝ)) (R : ℝ)
  have hQ_meas : ∀ R, MeasurableSet (Q R) := fun R =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have htail_lim : Tendsto (fun R : ℕ => ∫ w in (Q R)ᶜ, Mdom w) atTop (nhds 0) := by
    have h1 : (fun R : ℕ => ∫ w in (Q R)ᶜ, Mdom w) =
        fun R : ℕ => ∫ w, (Q R)ᶜ.indicator Mdom w := by
      ext R; exact (MeasureTheory.integral_indicator (hQ_meas R).compl).symm
    rw [h1]
    have h0 : (0 : ℝ) = ∫ (_ : Fin e → ℝ), (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun w => ‖Mdom w‖) ?_ hM_int.norm ?_ ?_
    · intro R; exact hM_int.aestronglyMeasurable.indicator (hQ_meas R).compl
    · intro R
      refine Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ (Q R)ᶜ
      · simp [Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem hw]
    · refine Eventually.of_forall fun w => ?_
      have hR0 : ∃ N : ℕ, ∀ R ≥ N, w ∈ Q R := by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
        refine ⟨N, fun R hR j _ => ?_⟩
        have hj : |w j| ≤ ‖w‖ := norm_le_pi_norm w j
        have hlt : ‖w‖ < (R : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hR)
        rw [abs_le] at hj
        exact ⟨by linarith, by linarith⟩
      rcases hR0 with ⟨N, hN⟩
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun R hR => ?_
      exact Set.indicator_of_notMem (not_not.mpr (hN R hR)) _
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htail_lim (ε / 2) (by linarith))
  let R : ℕ := max R₀ 1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have htail_le : ∫ w in (Q R)ᶜ, Mdom w ≤ ε / 2 := by
    have h := hR₀ R (le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  -- Step 2: Uniform continuity on compact M × [-R, R]^e
  let Qc : Set (Fin e → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-(R : ℝ)) (R : ℝ)
  have hQc_comp : IsCompact Qc := isCompact_univ_pi fun _ => isCompact_Icc
  let volQ : ℝ := (2 * (R : ℝ)) ^ e
  have hvolQ_pos : 0 < volQ := by positivity
  let η : ℝ := ε / (2 * volQ)
  have hη_pos : 0 < η := by positivity
  have huc : ∃ δ : ℝ, 0 < δ ∧
      ∀ x : M, ∀ w₁ ∈ Qc, ∀ w₂ ∈ Qc, dist w₁ w₂ < δ → |G (x, w₁) - G (x, w₂)| < η := by
    have hloc : ∀ p : M × (Fin e → ℝ),
        ∃ (U : Set M) (r : ℝ), IsOpen U ∧ p.1 ∈ U ∧ 0 < r ∧
          ∀ x ∈ U, ∀ w : Fin e → ℝ, dist w p.2 < 2 * r → |G (x, w) - G p| < η / 2 := by
      intro p
      have hnhd : {q : M × (Fin e → ℝ) | |G q - G p| < η / 2} ∈ 𝓝 p := by
        have hopen : IsOpen {q : M × (Fin e → ℝ) | |G q - G p| < η / 2} :=
          isOpen_lt (continuous_abs.comp (hG_cont.sub continuous_const)) continuous_const
        exact hopen.mem_nhds (by simp; linarith)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhd
      rcases hnhd with ⟨U₀, hU₀, V₀, hV₀, hsub⟩
      rcases mem_nhds_iff.mp hU₀ with ⟨U, hUU₀, hU_open, hpU⟩
      rcases Metric.mem_nhds_iff.mp hV₀ with ⟨r₀, hr₀, hr₀V⟩
      refine ⟨U, r₀ / 2, hU_open, hpU, by linarith, fun x hx w hw => ?_⟩
      have h2r : 2 * (r₀ / 2) = r₀ := by ring
      rw [h2r] at hw
      exact hsub ⟨hUU₀ hx, hr₀V hw⟩
    choose U r hU_open hpU hr_pos hball using hloc
    have hcomp : IsCompact ((Set.univ : Set M) ×ˢ Qc) := isCompact_univ.prod hQc_comp
    have hcov : ((Set.univ : Set M) ×ˢ Qc) ⊆
        ⋃ p : M × (Fin e → ℝ), U p ×ˢ Metric.ball p.2 (r p) := fun p _ =>
      Set.mem_iUnion.mpr ⟨p, hpU p, Metric.mem_ball_self (hr_pos p)⟩
    obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
      (fun p => U p ×ˢ Metric.ball p.2 (r p))
      (fun p => (hU_open p).prod Metric.isOpen_ball) hcov
    by_cases hs : s.Nonempty
    · let δ := s.inf' hs r
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs).mpr fun p _ => hr_pos p
      refine ⟨δ, hδ_pos, fun x w₁ hw₁ w₂ hw₂ hdist => ?_⟩
      rcases Set.mem_iUnion₂.mp (hs_cov (show (x, w₁) ∈ (Set.univ : Set M) ×ˢ Qc from ⟨Set.mem_univ x, hw₁⟩))
        with ⟨p, hps, hxU, hw₁B⟩
      have hδ_le : δ ≤ r p := Finset.inf'_le r hps
      have hw₁_lt : dist w₁ p.2 < 2 * r p := by
        have := Metric.mem_ball.mp hw₁B; linarith [hr_pos p]
      have hw₂_lt : dist w₂ p.2 < 2 * r p := by
        have := Metric.mem_ball.mp hw₁B
        calc dist w₂ p.2 ≤ dist w₂ w₁ + dist w₁ p.2 := dist_triangle _ _ _
          _ = dist w₁ w₂ + dist w₁ p.2 := by rw [dist_comm]
          _ < δ + r p := add_lt_add hdist this
          _ ≤ 2 * r p := by linarith
      have h1 := hball p x hxU w₁ hw₁_lt
      have h2 := hball p x hxU w₂ hw₂_lt
      calc |G (x, w₁) - G (x, w₂)|
          = |(G (x, w₁) - G p) - (G (x, w₂) - G p)| := by ring_nf
        _ ≤ |G (x, w₁) - G p| + |G (x, w₂) - G p| := abs_sub _ _
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      refine ⟨1, zero_lt_one, fun x w₁ hw₁ _ _ _ => ?_⟩
      exfalso
      have hmem := hs_cov (show (x, w₁) ∈ (Set.univ : Set M) ×ˢ Qc from ⟨Set.mem_univ x, hw₁⟩)
      simp [hs] at hmem
  obtain ⟨δ, hδ_pos, huc_bound⟩ := huc
  -- Step 3: Partition Q R into m^e sub-cubes of side h = 2R / m < δ
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((2 * (R : ℝ)) / δ)
  let m : ℕ := max m₀ 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let h : ℝ := (2 * (R : ℝ)) / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have hlt : (2 * (R : ℝ)) / δ < (m : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_left m₀ 1))
    rw [div_lt_iff₀ hδ_pos] at hlt
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)
  let C : (Fin e → Fin m) → Set (Fin e → ℝ) := fun p =>
    Set.pi Set.univ fun j =>
      Set.Ico (-(R : ℝ) + (p j : ℝ) * h) (-(R : ℝ) + ((p j : ℝ) + 1) * h)
  let pts : (Fin e → Fin m) → (Fin e → ℝ) := fun p j => -(R : ℝ) + (p j : ℝ) * h
  have hC_meas : ∀ p, MeasurableSet (C p) := fun p => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hC_union : (⋃ p : Fin e → Fin m, C p) = Q R := by
    ext w
    simp only [Set.mem_iUnion, C, Q, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ico]
    constructor
    · rintro ⟨p, hp⟩ j
      have hlo := (hp j).1
      have hhi := (hp j).2
      have hp_lt : ((p j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (p j).isLt
      have hmh : (m : ℝ) * h = 2 * (R : ℝ) := by simp only [h]; field_simp [hm_pos.ne']
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (p j : ℕ)], ?_⟩
      calc w j < -(R : ℝ) + ((p j : ℝ) + 1) * h := hhi
        _ ≤ -(R : ℝ) + (m : ℝ) * h := by nlinarith
        _ = (R : ℝ) := by linarith
    · intro hw
      have hcoord : ∀ j : Fin e, ∃ k : Fin m,
          -(R : ℝ) + (k : ℝ) * h ≤ w j ∧ w j < -(R : ℝ) + ((k : ℝ) + 1) * h := by
        intro j
        have hnonneg : 0 ≤ (w j + (R : ℝ)) / h := div_nonneg (by linarith [(hw j).1]) hh_pos.le
        let k_nat : ℕ := Nat.floor ((w j + (R : ℝ)) / h)
        have hk_lt : k_nat < m := by
          have hmh : (m : ℝ) * h = 2 * (R : ℝ) := by simp only [h]; field_simp [hm_pos.ne']
          have hdiv_lt : (w j + (R : ℝ)) / h < (m : ℝ) := by
            rw [div_lt_iff₀ hh_pos]; linarith [(hw j).2]
          exact (Nat.floor_lt hnonneg).mpr hdiv_lt
        refine ⟨⟨k_nat, hk_lt⟩, ?_, ?_⟩
        · have h1 := Nat.floor_le hnonneg
          have h2 := (le_div_iff₀ hh_pos).mp h1
          linarith
        · have h1 := Nat.lt_floor_add_one ((w j + (R : ℝ)) / h)
          have h2 := (div_lt_iff₀ hh_pos).mp h1
          linarith
      choose p hp using hcoord
      exact ⟨p, hp⟩
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro p₁ p₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    have hex : ∃ j : Fin e, p₁ j ≠ p₂ j := by
      by_contra! hall; exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    have h1 := hw₁ j (Set.mem_univ j)
    have h2 := hw₂ j (Set.mem_univ j)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hle : ((p₁ j : ℕ) : ℝ) + 1 ≤ (p₂ j : ℝ) := by exact_mod_cast hlt
      nlinarith [h1.2, h2.1]
    · have hle : ((p₂ j : ℕ) : ℝ) + 1 ≤ (p₁ j : ℝ) := by exact_mod_cast hgt
      nlinarith [h2.2, h1.1]
  have hC_vol : ∀ p, (volume (C p)).toReal = h ^ e := by
    intro p
    have hv : volume (C p) = ENNReal.ofReal (h ^ e) := by
      rw [MeasureTheory.volume_pi_pi]
      have hfactor : ∀ j : Fin e,
          volume (Set.Ico (-(R : ℝ) + (p j : ℝ) * h) (-(R : ℝ) + ((p j : ℝ) + 1) * h)) =
            ENNReal.ofReal h := fun j => by
        rw [Real.volume_Ico]; congr 1; ring
      simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (ENNReal.ofReal_pow hh_pos.le e).symm
    rw [hv, ENNReal.toReal_ofReal (by positivity)]
  -- Bound the Riemann sum error for each x : M
  have happrox : ∀ x : M,
      |(∫ w : Fin e → ℝ, G (x, w)) - ∑ p : Fin e → Fin m, h ^ e * G (x, pts p)| ≤ ε := by
    intro x
    have hGx_int : Integrable (fun w => G (x, w)) volume :=
      hM_int.mono' (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]
          exact hM_bound x w)
    have hsplit : (∫ w : Fin e → ℝ, G (x, w)) =
        (∫ w in Q R, G (x, w)) + (∫ w in (Q R)ᶜ, G (x, w)) :=
      (MeasureTheory.integral_add_compl (hQ_meas R) hGx_int).symm
    have htail : |∫ w in (Q R)ᶜ, G (x, w)| ≤ ε / 2 := by
      calc |∫ w in (Q R)ᶜ, G (x, w)|
          ≤ ∫ w in (Q R)ᶜ, |G (x, w)| := by
            simpa [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm (fun w => G (x, w))
        _ ≤ ∫ w in (Q R)ᶜ, Mdom w :=
            MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              hM_int.integrableOn (Eventually.of_forall fun w => hM_bound x w)
        _ ≤ ε / 2 := htail_le
    have hQR_sum : (∫ w in Q R, G (x, w)) = ∑ p : Fin e → Fin m, ∫ w in C p, G (x, w) := by
      rw [← hC_union]
      have hfin : (⋃ p : Fin e → Fin m, C p) = ⋃ p ∈ (Finset.univ : Finset (Fin e → Fin m)), C p := by
        simp
      rw [hfin]
      exact MeasureTheory.integral_biUnion_finset Finset.univ (fun p _ => hC_meas p)
        (fun p₁ _ p₂ _ hne => hC_disj hne) (fun p _ => hGx_int.integrableOn)
    have hcell : ∀ p : Fin e → Fin m,
        |(∫ w in C p, G (x, w)) - h ^ e * G (x, pts p)| ≤ h ^ e * η := by
      intro p
      have hconst_int : ∫ _ in C p, G (x, pts p) = h ^ e * G (x, pts p) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hC_vol p]
      have hC_fin : volume (C p) < ⊤ := by
        rw [MeasureTheory.volume_pi_pi]
        refine ENNReal.prod_lt_top fun j _ => ?_
        rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
      have hconst_integrable : IntegrableOn (fun _ => G (x, pts p)) (C p) volume :=
        integrableOn_const hC_fin.ne
      rw [← hconst_int, ← MeasureTheory.integral_sub hGx_int.integrableOn hconst_integrable]
      calc |∫ w in C p, (G (x, w) - G (x, pts p))|
          ≤ ∫ w in C p, |G (x, w) - G (x, pts p)| := by
            simpa [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm (fun w => G (x, w) - G (x, pts p))
        _ ≤ ∫ _ in C p, η := by
            refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const hC_fin.ne) (hC_meas p) ?_
            · exact (hGx_int.integrableOn.sub hconst_integrable).norm
            · intro w hw
              have hw_Qc : w ∈ Qc := by
                have hwQ : w ∈ Q R := hC_union ▸ Set.mem_iUnion.mpr ⟨p, hw⟩
                intro j _
                exact ⟨(hwQ j (Set.mem_univ j)).1, (hwQ j (Set.mem_univ j)).2.le⟩
              have hpts_Qc : pts p ∈ Qc := by
                intro j _
                have hp_lt : ((p j : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (p j).isLt
                have hmh : (m : ℝ) * h = 2 * (R : ℝ) := by simp only [h]; field_simp [hm_pos.ne']
                exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (p j : ℕ)], by nlinarith⟩
              have hdist : dist w (pts p) < δ := by
                rw [dist_pi_lt_iff hδ_pos]
                intro j
                have hj := hw j (Set.mem_univ j)
                rw [Real.dist_eq, abs_of_nonneg (by linarith [hj.1])]
                linarith [hj.2]
              exact (huc_bound x w hw_Qc (pts p) hpts_Qc hdist).le
        _ = h ^ e * η := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hC_vol p]
    have hriem : |(∫ w in Q R, G (x, w)) - ∑ p : Fin e → Fin m, h ^ e * G (x, pts p)| ≤ ε / 2 := by
      rw [hQR_sum, ← Finset.sum_sub_distrib]
      calc |∑ p : Fin e → Fin m, ((∫ w in C p, G (x, w)) - h ^ e * G (x, pts p))|
          ≤ ∑ p : Fin e → Fin m, |(∫ w in C p, G (x, w)) - h ^ e * G (x, pts p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin e → Fin m, (h ^ e * η) := Finset.sum_le_sum fun p _ => hcell p
        _ = (m : ℝ) ^ e * (h ^ e * η) := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_fin]
        _ = volQ * η := by
            have hmh : (m : ℝ) * h = 2 * (R : ℝ) := by simp only [h]; field_simp [hm_pos.ne']
            rw [← mul_assoc, ← mul_pow, hmh]
        _ = ε / 2 := by simp only [η]; field_simp [hvolQ_pos.ne']
    rw [hsplit]
    calc |(∫ w in Q R, G (x, w)) + (∫ w in (Q R)ᶜ, G (x, w)) - ∑ p, h ^ e * G (x, pts p)|
        = |((∫ w in Q R, G (x, w)) - ∑ p, h ^ e * G (x, pts p)) + ∫ w in (Q R)ᶜ, G (x, w)| := by
          ring_nf
      _ ≤ |(∫ w in Q R, G (x, w)) - ∑ p, h ^ e * G (x, pts p)| + |∫ w in (Q R)ᶜ, G (x, w)| :=
          abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hriem htail
      _ = ε := by ring
  let eqF : (Fin e → Fin m) ≃ Fin (Fintype.card (Fin e → Fin m)) := Fintype.equivFin _
  refine ⟨Fintype.card (Fin e → Fin m), fun _ => h ^ e, fun k => pts (eqF.symm k),
    fun _ => by positivity, fun x => ?_⟩
  have hsum_eq : ∑ k : Fin (Fintype.card (Fin e → Fin m)), h ^ e * G (x, pts (eqF.symm k)) =
      ∑ p : Fin e → Fin m, h ^ e * G (x, pts p) :=
    Fintype.sum_equiv eqF.symm _ _ fun _ => rfl
  rw [hsum_eq]
  exact happrox x

-- ============================================================================
-- FINAL ASSEMBLY: Split into Pointwise Fourier Integral + Positivity + Main
-- ============================================================================

private def fourierIntegrand {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M]
    (F : M → Ambient e) (A B : Ambient e → ℝ) (s lam0 : ℝ) (p : M × (Fin e → ℝ)) : ℝ :=
  (s / lam0) *
    (fun q : M × Ambient e =>
      ‖(LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) q.1).symm)
        (chartAt (Coordinates d) q.1 q.1)).toLinearMap).starProjection q.2‖ ^ 2)
      (p.1, (2 * Real.pi) • WithLp.toLp 2 p.2) *
    (A (WithLp.toLp 2 p.2) * Real.cos (2 * Real.pi * inner ℝ (WithLp.toLp 2 p.2) (F p.1)) -
     B (WithLp.toLp 2 p.2) * Real.sin (2 * Real.pi * inner ℝ (WithLp.toLp 2 p.2) (F p.1)))

private lemma fourierIntegrand_continuous {d e : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {A B : Ambient e → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (s lam0 : ℝ) :
    Continuous (fourierIntegrand (d := d) F A B s lam0) := by
  have htoLp : Continuous (fun w : Fin e → ℝ => WithLp.toLp 2 w) :=
    (EuclideanSpace.equiv (Fin e) ℝ).symm.continuous
  have hmap : Continuous (fun p : M × (Fin e → ℝ) =>
      (p.1, (2 * Real.pi) • WithLp.toLp 2 p.2)) :=
    continuous_fst.prodMk ((htoLp.comp continuous_snd).const_smul (2 * Real.pi))
  have hproj := (continuous_starProjection_norm_sq hF).comp hmap
  have hθ : Continuous (fun p : M × (Fin e → ℝ) =>
      2 * Real.pi * inner ℝ (WithLp.toLp 2 p.2) (F p.1)) :=
    ((htoLp.comp continuous_snd).inner (hF.contMDiff.continuous.comp continuous_fst)).const_mul
      (2 * Real.pi)
  have hfac1 := hproj.const_mul (s / lam0)
  have hfac2 : Continuous (fun p : M × (Fin e → ℝ) =>
      A (WithLp.toLp 2 p.2) * Real.cos (2 * Real.pi * inner ℝ (WithLp.toLp 2 p.2) (F p.1)) -
      B (WithLp.toLp 2 p.2) * Real.sin (2 * Real.pi * inner ℝ (WithLp.toLp 2 p.2) (F p.1))) :=
    ((hA_cont.comp (htoLp.comp continuous_snd)).mul (Real.continuous_cos.comp hθ)).sub
     ((hB_cont.comp (htoLp.comp continuous_snd)).mul (Real.continuous_sin.comp hθ))
  exact hfac1.mul hfac2

private lemma pointwise_fourier_repr {d e : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    {ψ : M → ℝ} {lam0 : ℝ} (hlam : 0 < lam0)
    (hψ : IsLaplaceEigenfunction (d := d) F ψ lam0)
    {s : ℝ} (hs : |s| = 1) :
    ∃ (A B : Ambient e → ℝ) (Mdom_pi : (Fin e → ℝ) → ℝ),
      Continuous (fourierIntegrand (d := d) F A B s lam0) ∧
      Integrable Mdom_pi volume ∧
      (∀ x w, |fourierIntegrand (d := d) F A B s lam0 (x, w)| ≤ Mdom_pi w) ∧
      (∀ x : M, s * ψ x = ∫ w : Fin e → ℝ, fourierIntegrand (d := d) F A B s lam0 (x, w)) := by
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_eq, hφ_orth⟩ := exists_smooth_compact_extension hF hψ.1
  obtain ⟨A, B, Mdom, hA_cont, hB_cont, hM_int, hM_nonneg, hM_bound, hHess⟩ :=
    fourier_hessian_repr hφ_cd hφ_supp
  let Mdom_pi : (Fin e → ℝ) → ℝ := fun w => (1 / lam0) * Mdom (WithLp.toLp 2 w)
  refine ⟨A, B, Mdom_pi, fourierIntegrand_continuous hF hA_cont hB_cont s lam0, ?_, ?_, ?_⟩
  · -- Integrable Mdom_pi
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)).symm
    have h1 := (hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin e → ℝ)).measurableEmbedding).mpr hM_int
    exact h1.const_mul (1 / lam0)
  · -- Pointwise bound
    intro x w
    let ξ : Ambient e := WithLp.toLp 2 w
    let c := chartAt (Coordinates d) x
    let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
    have hproj_le : ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 : ‖T.starProjection ((2 * Real.pi) • ξ)‖ ≤ ‖(2 * Real.pi) • ξ‖ :=
        T.norm_starProjection_apply_le _
      have h2 : ‖(2 * Real.pi) • ξ‖ = (2 * Real.pi) * ‖ξ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [h2] at h1
      calc ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2
          ≤ ((2 * Real.pi) * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := mul_pow _ _ 2
    have htrig : |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
        B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))| ≤ |A ξ| + |B ξ| := by
      calc |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
            B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))|
          ≤ |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x))| +
            |B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))| := abs_sub _ _
        _ = |A ξ| * |Real.cos (2 * Real.pi * inner ℝ ξ (F x))| +
            |B ξ| * |Real.sin (2 * Real.pi * inner ℝ ξ (F x))| := by rw [abs_mul, abs_mul]
        _ ≤ |A ξ| * 1 + |B ξ| * 1 := add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
        _ = |A ξ| + |B ξ| := by ring
    change |(s / lam0) * ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 *
        (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
         B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x)))| ≤ (1 / lam0) * Mdom ξ
    rw [abs_mul, abs_mul, abs_div, hs, abs_of_pos hlam, abs_of_nonneg (sq_nonneg _)]
    calc (1 / lam0) * ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 *
          |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
           B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))|
        ≤ (1 / lam0) * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * (|A ξ| + |B ξ|) := by gcongr
      _ = (1 / lam0) * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * (|A ξ| + |B ξ|)) := by ring
      _ ≤ (1 / lam0) * Mdom ξ := mul_le_mul_of_nonneg_left (hM_bound ξ) (by positivity)
  · -- Pointwise identity s * ψ x = ∫ w, fourierIntegrand ... (x, w)
    intro x
    let c := chartAt (Coordinates d) x
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x
    let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
    have hdimT : Module.finrank ℝ T = d :=
      finrank_tangent (immersion_fderiv_injective hF hc (mem_chart_source _ x))
    let b : OrthonormalBasis (Fin d) ℝ T := (stdOrthonormalBasis ℝ T).reindex (finCongr hdimT)
    have hLB : -(lam0 * ψ x) =
        ∑ r : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y (b r : Ambient e)) (F x) (b r : Ambient e) := by
      rw [← hψ.2 x]
      exact laplaceBeltrami_eq_onb_hessian hF hφ_cd hφ_eq hφ_orth hc (mem_chart_source _ x) b
    simp_rw [hHess (F x)] at hLB
    have hint_r : ∀ r : Fin d, Integrable (fun ξ : Ambient e =>
        (2 * Real.pi * inner ℝ ξ (b r : Ambient e)) ^ 2 *
          (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
           B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x)))) volume := by
      intro r
      refine hM_int.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact (((continuous_const.mul (continuous_id.inner continuous_const)).pow 2).mul
          ((hA_cont.mul (Real.continuous_cos.comp
            (continuous_const.mul (continuous_id.inner continuous_const)))).sub
           (hB_cont.mul (Real.continuous_sin.comp
            (continuous_const.mul (continuous_id.inner continuous_const)))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hbr : ‖(b r : Ambient e)‖ = 1 := by change ‖b r‖ = 1; exact b.orthonormal.1 r
        have hcs : |inner ℝ ξ (b r : Ambient e)| ≤ ‖ξ‖ := by
          simpa [hbr] using abs_real_inner_le_norm ξ (b r : Ambient e)
        have hsq : (2 * Real.pi * inner ℝ ξ (b r : Ambient e)) ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
          rw [mul_pow]
          have h2 : (inner ℝ ξ (b r : Ambient e)) ^ 2 ≤ ‖ξ‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
          exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        have htrig : |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
            B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))| ≤ |A ξ| + |B ξ| := by
          calc |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
                B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))|
              ≤ |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x))| +
                |B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))| := abs_sub _ _
            _ = |A ξ| * |Real.cos (2 * Real.pi * inner ℝ ξ (F x))| +
                |B ξ| * |Real.sin (2 * Real.pi * inner ℝ ξ (F x))| := by rw [abs_mul, abs_mul]
            _ ≤ |A ξ| * 1 + |B ξ| * 1 := add_le_add
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            _ = |A ξ| + |B ξ| := by ring
        calc (2 * Real.pi * inner ℝ ξ (b r : Ambient e)) ^ 2 *
              |A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
               B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))|
            ≤ ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * (|A ξ| + |B ξ|) :=
              mul_le_mul hsq htrig (abs_nonneg _) (by positivity)
          _ ≤ Mdom ξ := hM_bound ξ
    rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum Finset.univ (fun r _ => hint_r r)] at hLB
    have hsum_proj : ∀ ξ : Ambient e,
        ∑ r : Fin d, (2 * Real.pi * inner ℝ ξ (b r : Ambient e)) ^ 2 =
          ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 := by
      intro ξ
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        mul_pow]
      have h1 : ∑ r : Fin d, (2 * Real.pi * inner ℝ ξ (b r : Ambient e)) ^ 2 =
          (2 * Real.pi) ^ 2 * ∑ r : Fin d, (inner ℝ ξ (b r : Ambient e)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [h1]
      congr 1
      let pT : T := ⟨T.starProjection ξ, Submodule.starProjection_apply_mem T ξ⟩
      have hnorm : ‖T.starProjection ξ‖ ^ 2 = ‖pT‖ ^ 2 := rfl
      rw [hnorm, ← b.sum_sq_inner_right pT]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hsub : inner ℝ (ξ - T.starProjection ξ) (b r : Ambient e) = 0 :=
        Submodule.starProjection_inner_eq_zero ξ (b r : Ambient e) (b r).2
      rw [inner_sub_left, sub_eq_zero] at hsub
      change inner ℝ ξ (b r : Ambient e) = inner ℝ (b r : Ambient e) (T.starProjection ξ)
      rw [real_inner_comm (T.starProjection ξ) (b r : Ambient e)]
      exact hsub
    have hlam_eq : lam0 * ψ x = ∫ ξ : Ambient e,
        ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 *
          (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
           B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))) := by
      have hneg := neg_inj.mp hLB
      rw [hneg]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.sum_mul, hsum_proj ξ]
    have hs_eq : s * ψ x = ∫ ξ : Ambient e,
        (s / lam0) * ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 *
          (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
           B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x))) := by
      have h1 : s * ψ x = (s / lam0) * (lam0 * ψ x) := by field_simp [hlam.ne']
      rw [h1, hlam_eq, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ξ => by ring)
    rw [hs_eq]
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin e)).symm
    exact (hmp.integral_comp' _).symm

private lemma eliminate_negative_probe {d e : ℕ} (he_pos : 0 < e)
    {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]
    {F : M → Ambient e}
    (hF : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F)
    (ν : Measure M) [IsProbabilityMeasure ν]
    (hW_cont : ∀ (v : Ambient e) (q : Fin 4), Continuous (fun x : M =>
      ‖(LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x).symm)
        (chartAt (Coordinates d) x x)).toLinearMap).starProjection v‖ ^ 2 *
      Real.sin (inner ℝ v (F x) + (q.val : ℝ) * Real.pi / 4) ^ 2))
    (c0 : ℝ) (v0 : Ambient e) (q0 : Fin 4) :
    let W := fun (v : Ambient e) (q : Fin 4) (x : M) =>
      let c := chartAt (Coordinates d) x
      let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
      ‖T.starProjection v‖ ^ 2 * Real.sin (inner ℝ v (F x) + q.val * Real.pi / 4) ^ 2
    ∃ L : List (ℝ × Ambient e × Fin 4),
      (∀ t ∈ L, 0 ≤ t.1) ∧
      ∀ x : M, c0 * (W v0 q0 x - ∫ y, W v0 q0 y ∂ν) =
        (L.map fun t => t.1 * (W t.2.1 t.2.2 x - ∫ y, W t.2.1 t.2.2 y ∂ν)).sum := by
  intro W
  by_cases hc0 : 0 ≤ c0
  · refine ⟨[(c0, v0, q0)], by simp [hc0], fun x => by simp⟩
  · push Not at hc0
    by_cases hv0 : v0 = 0
    · refine ⟨[], by simp, fun x => ?_⟩
      have hW0 : ∀ y : M, W v0 q0 y = 0 := fun y => by simp [W, hv0]
      simp [hW0]
    · have hr_pos : 0 < ‖v0‖ := norm_pos_iff.mpr hv0
      let u0 : Ambient e := ‖v0‖⁻¹ • v0
      have hu0 : ‖u0‖ = 1 := by
        simp [u0, norm_smul, inv_mul_cancel₀ hr_pos.ne']
      obtain ⟨b, hb0⟩ := exists_onb_with_first he_pos hu0
      let w : Fin e → Ambient e := fun j => ‖v0‖ • b j
      have hw0 : w ⟨0, he_pos⟩ = v0 := by
        simp [w, hb0, u0, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      have hconst_sum : ∀ x : M,
          ∑ j : Fin e, (W (w j) q0 x + W (w j) (q0 + 2) x) = (d : ℝ) * ‖v0‖ ^ 2 := by
        intro x
        let cx := chartAt (Coordinates d) x
        let Tx := LinearMap.range (fderiv ℝ (F ∘ cx.symm) (cx x)).toLinearMap
        have hdimTx : Module.finrank ℝ Tx = d :=
          finrank_tangent (immersion_fderiv_injective hF
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x)
            (mem_chart_source _ x))
        have hterm : ∀ j : Fin e,
            W (w j) q0 x + W (w j) (q0 + 2) x = ‖v0‖ ^ 2 * ‖Tx.starProjection (b j)‖ ^ 2 := by
          intro j
          change ‖Tx.starProjection (w j)‖ ^ 2 * Real.sin (inner ℝ (w j) (F x) + (q0.val : ℝ) * Real.pi / 4) ^ 2 +
            ‖Tx.starProjection (w j)‖ ^ 2 * Real.sin (inner ℝ (w j) (F x) + ((q0 + 2 : Fin 4).val : ℝ) * Real.pi / 4) ^ 2 = _
          rw [← mul_add, quadrature_sum_one, mul_one]
          simp only [w, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow]
        simp_rw [hterm, ← Finset.mul_sum, sum_norm_sq_starProjection_onb Tx hdimTx b, mul_comm]
      have hcentered_zero : ∀ x : M,
          ∑ j : Fin e, ((W (w j) q0 x - ∫ y, W (w j) q0 y ∂ν) +
            (W (w j) (q0 + 2) x - ∫ y, W (w j) (q0 + 2) y ∂ν)) = 0 := by
        intro x
        have hint_j : ∀ j : Fin e, Integrable (fun y => W (w j) q0 y + W (w j) (q0 + 2) y) ν :=
          fun j => ((hW_cont (w j) q0).add (hW_cont (w j) (q0 + 2))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hmean_sum : ∑ j : Fin e, ((∫ y, W (w j) q0 y ∂ν) + (∫ y, W (w j) (q0 + 2) y ∂ν)) =
            (d : ℝ) * ‖v0‖ ^ 2 := by
          have h1 : ∀ j : Fin e, (∫ y, W (w j) q0 y ∂ν) + (∫ y, W (w j) (q0 + 2) y ∂ν) =
              ∫ y, (W (w j) q0 y + W (w j) (q0 + 2) y) ∂ν := fun j =>
            (MeasureTheory.integral_add
              ((hW_cont (w j) q0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              ((hW_cont (w j) (q0 + 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
          simp_rw [h1, ← MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hint_j j)]
          simp_rw [hconst_sum]
          simp [MeasureTheory.integral_const, probReal_univ]
        have hrearr :
            ∑ j : Fin e, ((W (w j) q0 x - ∫ y, W (w j) q0 y ∂ν) +
              (W (w j) (q0 + 2) x - ∫ y, W (w j) (q0 + 2) y ∂ν)) =
            (∑ j : Fin e, (W (w j) q0 x + W (w j) (q0 + 2) x)) -
            (∑ j : Fin e, ((∫ y, W (w j) q0 y ∂ν) + (∫ y, W (w j) (q0 + 2) y ∂ν))) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hrearr, hconst_sum x, hmean_sum, sub_self]
      let i0 : Fin e := ⟨0, he_pos⟩
      let rest_j : List (Fin e) := (Finset.univ.erase i0).toList
      let L : List (ℝ × Ambient e × Fin 4) :=
        (-c0, w i0, q0 + 2) ::
          (rest_j.map (fun j => (-c0, w j, q0)) ++ rest_j.map (fun j => (-c0, w j, q0 + 2)))
      refine ⟨L, ?_, ?_⟩
      · intro t ht
        simp only [L, List.mem_cons, List.mem_append, List.mem_map] at ht
        rcases ht with rfl | ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> linarith
      · intro x
        let Wc : Ambient e → Fin 4 → ℝ := fun v q => W v q x - ∫ y, W v q y ∂ν
        have hL_sum : (L.map fun t => t.1 * Wc t.2.1 t.2.2).sum =
            (-c0) * Wc (w i0) (q0 + 2) +
              ∑ j ∈ Finset.univ.erase i0, ((-c0) * Wc (w j) q0 + (-c0) * Wc (w j) (q0 + 2)) := by
          simp only [L, List.map_cons, List.map_append, List.map_map, List.sum_cons,
            List.sum_append, Function.comp_def]
          congr 1
          have hsum1 : (rest_j.map fun j => -c0 * Wc (w j) q0).sum =
              ∑ j ∈ Finset.univ.erase i0, -c0 * Wc (w j) q0 := by
            simp [rest_j]
          have hsum2 : (rest_j.map fun j => -c0 * Wc (w j) (q0 + 2)).sum =
              ∑ j ∈ Finset.univ.erase i0, -c0 * Wc (w j) (q0 + 2) := by
            simp [rest_j]
          rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        change c0 * Wc v0 q0 = (L.map fun t => t.1 * Wc t.2.1 t.2.2).sum
        rw [hL_sum]
        have h0 := hcentered_zero x
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : Fin e => Wc (w j) q0 + Wc (w j) (q0 + 2)) (Finset.mem_univ i0)
        change ∑ j : Fin e, (Wc (w j) q0 + Wc (w j) (q0 + 2)) = 0 at h0
        rw [← hsplit, hw0] at h0
        have hmul : ∑ j ∈ Finset.univ.erase i0, (-c0 * Wc (w j) q0 + -c0 * Wc (w j) (q0 + 2)) =
            (-c0) * ∑ j ∈ Finset.univ.erase i0, (Wc (w j) q0 + Wc (w j) (q0 + 2)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hmul, hw0]
        nlinarith

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma sum_fin_list_map {α : Type*} (L : List α) (f : α → ℝ) :
    ∑ i : Fin L.length, f L[i] = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t _ => simp [Fin.sum_univ_succ]

theorem que_h2_main :
    ∀ (d e : ℕ), 2 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates d) M]
      [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M] [MeasurableSpace M] [BorelSpace M],
    ∀ F : M → Ambient e,
      IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ F →
    ∀ μ : Measure M, IsInducedVolume (d := d) F μ →
      0 < μ Set.univ → μ Set.univ < ⊤ →
      let ν := (μ Set.univ)⁻¹ • μ
      let W := fun (v : Ambient e) (q : Fin 4) (x : M) =>
        let c := chartAt (Coordinates d) x
        let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
        ‖T.starProjection v‖ ^ 2 * Real.sin (inner ℝ v (F x) + q.val * Real.pi / 4) ^ 2
      ∀ (ψ : M → ℝ) (lam0 : ℝ), 0 < lam0 → IsLaplaceEigenfunction (d := d) F ψ lam0 →
        ∀ (s ε : ℝ), |s| = 1 → 0 < ε →
        ∃ (N : ℕ) (a : Fin N → ℝ) (v : Fin N → Ambient e) (q : Fin N → Fin 4),
          (∀ i, 0 ≤ a i ∧ Continuous (W (v i) (q i))) ∧
          ∀ x, s * ψ x ≤ ε + ∑ i, a i * (W (v i) (q i) x - ∫ y, W (v i) (q i) y ∂ν) := by
  intro d e hd M _ _ _ _ _ _ _ _ _ F hF μ hvol hpos hfin ν W ψ lam0 hlam hψ s ε hs hε
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hfin.ne
  have hneM : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    have huniv : (Set.univ : Set M) = ∅ := Set.eq_empty_of_isEmpty _
    rw [huniv, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x_ref⟩ := hneM
  have hdle : d ≤ e := by
    have hinj := immersion_fderiv_injective hF
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Coordinates d)) (n := ∞) x_ref)
      (mem_chart_source _ x_ref)
    have h1 := Submodule.finrank_le
      (LinearMap.range (fderiv ℝ (F ∘ (chartAt (Coordinates d) x_ref).symm)
        (chartAt (Coordinates d) x_ref x_ref)).toLinearMap)
    rw [finrank_tangent hinj, finrank_euclideanSpace, Fintype.card_fin] at h1
    exact h1
  have he_pos : 0 < e := by omega
  have hW_cont : ∀ v q, Continuous (W v q) := fun v q =>
    ((continuous_starProjection_norm_sq hF).comp (continuous_id.prodMk continuous_const)).mul
      ((Real.continuous_sin.comp
        ((continuous_const.inner hF.contMDiff.continuous).add continuous_const)).pow 2)
  have hψ_mean0 : ∫ x, ψ x ∂ν = 0 := by
    have hμ0 := eigenfunction_integral_zero hd hF hvol hfin hlam hψ
    simp only [ν, integral_smul_measure, hμ0, smul_zero]
  obtain ⟨A, B, Mdom_pi, hG_cont, hMdom_pi_int, hMdom_pi_bound, hG_repr⟩ :=
    pointwise_fourier_repr hF hlam hψ hs
  obtain ⟨K, wt, pts, _, hriem⟩ :=
    compact_cube_riemann_approx hG_cont hMdom_pi_int hMdom_pi_bound (by linarith : 0 < ε / 2)
  let c4 : Fin K → Fin 4 → ℝ := fun k q =>
    let ξ : Ambient e := WithLp.toLp 2 (pts k)
    let fac : ℝ := 4 * wt k * (s / lam0)
    match q with
    | ⟨0, _⟩ => -(fac * A ξ)
    | ⟨1, _⟩ => -(fac * B ξ)
    | ⟨2, _⟩ => fac * A ξ
    | ⟨3, _⟩ => fac * B ξ
  let v4 : Fin K → Ambient e := fun k => Real.pi • WithLp.toLp 2 (pts k)
  have hexpand : ∀ (x : M) (k : Fin K),
      wt k * fourierIntegrand (d := d) F A B s lam0 (x, pts k) =
      ∑ q : Fin 4, c4 k q * W (v4 k) q x := by
    intro x k
    let ξ : Ambient e := WithLp.toLp 2 (pts k)
    let c := chartAt (Coordinates d) x
    let T := LinearMap.range (fderiv ℝ (F ∘ c.symm) (c x)).toLinearMap
    let θ : ℝ := inner ℝ (v4 k) (F x)
    have h2θ : 2 * Real.pi * inner ℝ ξ (F x) = 2 * θ := by
      simp only [θ, v4, ξ, real_inner_smul_left]; ring
    have hproj4 : ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 =
        4 * ‖T.starProjection (v4 k)‖ ^ 2 := by
      have h2v : (2 * Real.pi) • ξ = (2 : ℝ) • v4 k := by simp only [v4, ξ, smul_smul]
      rw [h2v, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_pow]
      norm_num
    rw [Fin.sum_univ_four]
    change wt k * ((s / lam0) * ‖T.starProjection ((2 * Real.pi) • ξ)‖ ^ 2 *
        (A ξ * Real.cos (2 * Real.pi * inner ℝ ξ (F x)) -
         B ξ * Real.sin (2 * Real.pi * inner ℝ ξ (F x)))) = _
    rw [hproj4, h2θ, ← four_phase_cos θ, ← four_phase_sin θ]
    simp only [c4, W, θ, ξ]
    ring
  have happrox_W : ∀ x : M,
      |s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x| ≤ ε / 2 := by
    intro x
    have hsum_eq : ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x =
        ∑ k : Fin K, wt k * fourierIntegrand (d := d) F A B s lam0 (x, pts k) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun k _ => (hexpand x k).symm
    rw [hsum_eq, hG_repr x]
    exact hriem x
  have hmean_bound : |∑ p : Fin K × Fin 4, c4 p.1 p.2 * ∫ y, W (v4 p.1) p.2 y ∂ν| ≤ ε / 2 := by
    have hint_p : ∀ p : Fin K × Fin 4, Integrable (fun x => c4 p.1 p.2 * W (v4 p.1) p.2 x) ν :=
      fun p => (continuous_const.mul (hW_cont (v4 p.1) p.2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_ψ : Integrable (fun x => s * ψ x) ν :=
      (continuous_const.mul hψ.1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_diff : Integrable
        (fun x => s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x) ν :=
      hint_ψ.sub (integrable_finsetSum Finset.univ fun p _ => hint_p p)
    have hint_eq : ∫ x, (s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x) ∂ν =
        -(∑ p : Fin K × Fin 4, c4 p.1 p.2 * ∫ y, W (v4 p.1) p.2 y ∂ν) := by
      rw [MeasureTheory.integral_sub hint_ψ (integrable_finsetSum Finset.univ fun p _ => hint_p p),
        MeasureTheory.integral_const_mul, hψ_mean0, mul_zero, zero_sub,
        MeasureTheory.integral_finsetSum Finset.univ fun p _ => hint_p p]
      congr 1
      refine Finset.sum_congr rfl fun p _ => MeasureTheory.integral_const_mul _ _
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (fun x => s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x) (μ := ν)
    rw [hint_eq, Real.norm_eq_abs, abs_neg] at hnorm
    have hle : ∫ x, ‖s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x‖ ∂ν ≤ ε / 2 := by
      calc ∫ x, ‖s * ψ x - ∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x‖ ∂ν
          ≤ ∫ (_ : M), (ε / 2) ∂ν :=
            MeasureTheory.integral_mono hint_diff.norm (integrable_const _) fun x => by
              simpa [Real.norm_eq_abs] using happrox_W x
        _ = ε / 2 := by simp [MeasureTheory.integral_const, probReal_univ]
    exact hnorm.trans hle
  have hcentered : ∀ x : M,
      s * ψ x ≤ ε + ∑ p : Fin K × Fin 4,
        c4 p.1 p.2 * (W (v4 p.1) p.2 x - ∫ y, W (v4 p.1) p.2 y ∂ν) := by
    intro x
    have h1 := (abs_sub_le_iff.mp (happrox_W x)).1
    have h2 := (abs_le.mp hmean_bound).2
    have halg : (∑ p : Fin K × Fin 4, c4 p.1 p.2 * W (v4 p.1) p.2 x) =
        (∑ p : Fin K × Fin 4, c4 p.1 p.2 * (W (v4 p.1) p.2 x - ∫ y, W (v4 p.1) p.2 y ∂ν)) +
        (∑ p : Fin K × Fin 4, c4 p.1 p.2 * ∫ y, W (v4 p.1) p.2 y ∂ν) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  choose L_p hL_nonneg hL_eq using fun p : Fin K × Fin 4 =>
    eliminate_negative_probe he_pos hF ν hW_cont (c4 p.1 p.2) (v4 p.1) p.2
  let allP : List (Fin K × Fin 4) := (Finset.univ : Finset (Fin K × Fin 4)).toList
  let L_all : List (ℝ × Ambient e × Fin 4) := allP.flatMap L_p
  have hL_all_nonneg : ∀ t ∈ L_all, 0 ≤ t.1 := by
    intro t ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨p, _, htp⟩
    exact hL_nonneg p t htp
  have hL_all_eq : ∀ x : M,
      ∑ p : Fin K × Fin 4, c4 p.1 p.2 * (W (v4 p.1) p.2 x - ∫ y, W (v4 p.1) p.2 y ∂ν) =
        ∑ i : Fin L_all.length,
          (L_all[i]).1 * (W (L_all[i]).2.1 (L_all[i]).2.2 x - ∫ y, W (L_all[i]).2.1 (L_all[i]).2.2 y ∂ν) := by
    intro x
    let f : ℝ × Ambient e × Fin 4 → ℝ :=
      fun t => t.1 * (W t.2.1 t.2.2 x - ∫ y, W t.2.1 t.2.2 y ∂ν)
    have h1 : (∑ i : Fin L_all.length, f (L_all[i])) = (L_all.map f).sum :=
      sum_fin_list_map L_all f
    change _ = ∑ i : Fin L_all.length, f (L_all[i])
    rw [h1, List.map_flatMap, list_sum_flatMap]
    have h2 : (allP.map fun p => (L_p p |>.map f).sum).sum =
        ∑ p : Fin K × Fin 4, (L_p p |>.map f).sum := by
      simp [allP]
    rw [h2]
    exact Finset.sum_congr rfl fun p _ => hL_eq p x
  refine ⟨L_all.length, fun i => (L_all[i]).1, fun i => (L_all[i]).2.1, fun i => (L_all[i]).2.2,
    fun i => ⟨hL_all_nonneg _ (List.getElem_mem _), hW_cont _ _⟩, fun x => ?_⟩
  rw [← hL_all_eq x]
  exact hcentered x


end

end OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1_H2

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1.H2 :=
  OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H2_R1_H2.que_h2_main
