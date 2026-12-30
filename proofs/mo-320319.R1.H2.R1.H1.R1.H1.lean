import OMAReductions.R_mo_320319_R1_H2_R1_H1_R1

-- Step mo-320319.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-320319.R1.H2.R1.H1.R1
-- Credit: @bdolan02
-- Builds on reduction mo-320319.R1.H2.R1.H1.R1 (PR #395294) and boundary-chart conventions
-- by @bigdegenenergy, implementing a noncompact boundary retraction via ambient-chart
-- local inverse projections and sequential convex-chart gluing over a locally finite
-- SmoothBumpCovering.

namespace OMA.P_mo_320319_R1_H2_R1_H1_R1_H1

open Set Filter Function Topology Manifold WithLp OMA.S_mo_320319
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev I := (𝓡∂ 4)
private abbrev M4 := EuclideanHalfSpace 4
private abbrev l0 : R 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0

/-- Linear projection `ℝ⁴ → ℝ³` dropping the boundary-normal coordinate `0`. -/
private def proj3 : R 4 →L[ℝ] R 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toLp 2 (fun i : Fin 3 => v i.succ)
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl }

/-- Linear inclusion `ℝ³ → ℝ⁴` prepending coordinate `0`. -/
private def incl3 : R 3 →L[ℝ] R 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => toLp 2 (Fin.cons (0 : ℝ) (fun i : Fin 3 => u i))
      map_add' := fun u v => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c u => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }

private lemma incl3_proj3_of_l0_eq_zero {v : R 4} (hv : l0 v = 0) :
    incl3 (proj3 v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [incl3, proj3, l0] using hv.symm
  · simp [incl3, proj3]

private lemma boundary_l0_eq_zero {X : Type} [TopologicalSpace X]
    [ChartedSpace M4 X] [IsManifold I ∞ X] {x u : X}
    (hu : u ∈ (chartAt M4 x).source) (hb : I.IsBoundaryPoint u) :
    l0 (extChartAt I x u) = 0 := by
  rw [I.isBoundaryPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
    (chart_mem_atlas M4 x) hu] at hb
  change extChartAt I x u ∈ frontier (extChartAt I x).target at hb
  have hq : (extChartAt I x).target =ᶠ[𝓝 (extChartAt I x u)] range I :=
    (chartAt M4 x).extend_target_eventuallyEq (I := I) hu
  have ht : extChartAt I x u ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (by rwa [extChartAt_source])
  have hr : extChartAt I x u ∈ range I := extChartAt_target_subset_range x ht
  rw [mem_frontier_iff_notMem_interior ht, hq.mem_interior_iff,
    ← mem_frontier_iff_notMem_interior hr,
    frontier_range_modelWithCornersEuclideanHalfSpace] at hb
  exact hb.symm

/-! ### Part 1: Local smooth boundary retraction into a convex chart ball -/

private structure LocalRetraction {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) (z₀ : B) where
  U : Set X
  r : X → B
  δ : ℝ
  hU_open : IsOpen U
  hbz_mem : b z₀ ∈ U
  hδ_pos : 0 < δ
  hball_target : Metric.ball (chartAt (R 3) z₀ z₀) δ ⊆ (chartAt (R 3) z₀).target
  hr_fix : ∀ w, b w ∈ U → r (b w) = w
  hr_smooth : ∀ y ∈ U, ContMDiffAt I (𝓡 3) ∞ r y
  hr_ball : ∀ y ∈ U, r y ∈ (chartAt (R 3) z₀).source ∧
    chartAt (R 3) z₀ (r y) ∈ Metric.ball (chartAt (R 3) z₀ z₀) δ

private lemma exists_local_boundary_retraction {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) (hb : IsBoundaryRealization b) (z : B) :
    Nonempty (LocalRetraction b z) := by
  let x : X := b z
  let P := extChartAt I x
  let ψ := chartAt (R 3) z
  let ξ : R 3 := ψ z
  let G : R 3 → R 4 := writtenInExtChartAt (𝓡 3) I z b
  let g : R 3 → R 3 := proj3 ∘ G
  let S : Set (R 3) := ψ.target ∩ ψ.symm ⁻¹' (b ⁻¹' (chartAt M4 x).source)
  have hS_open : IsOpen S :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target
      ((chartAt M4 x).open_source.preimage hb.2.1.continuous)
  have hξS : ξ ∈ S := by
    refine ⟨mem_chart_target (R 3) z, ?_⟩
    change b (ψ.symm (ψ z)) ∈ (chartAt M4 x).source
    rw [ψ.left_inv (mem_chart_source (R 3) z)]
    exact mem_chart_source M4 x
  have hG_at : ∀ u ∈ S, ContDiffAt ℝ ∞ G u := by
    intro u hu
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ.symm u :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hu.1
    have h2 : ContMDiffAt (𝓡 3) I ∞ b (ψ.symm u) := hb.2.1 (ψ.symm u)
    have h3 : ContMDiffAt I 𝓘(ℝ, R 4) ∞ P (b (ψ.symm u)) :=
      contMDiffAt_extChartAt' (I := I) (x := x) hu.2
    have hcomp : ContMDiffAt 𝓘(ℝ, R 3) 𝓘(ℝ, R 4) ∞ G u :=
      (h3.comp (ψ.symm u) h2).comp u h1
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hg_at : ∀ u ∈ S, ContDiffAt ℝ ∞ g u := fun u hu =>
    proj3.contDiff.contDiffAt.comp u (hG_at u hu)
  have hG_eq : G =ᶠ[𝓝 ξ] incl3 ∘ g := by
    filter_upwards [hS_open.mem_nhds hξS] with u hu
    have hbd : I.IsBoundaryPoint (b (ψ.symm u)) := by
      have : b (ψ.symm u) ∈ range b := mem_range_self _
      rwa [hb.2.2.2] at this
    exact (incl3_proj3_of_l0_eq_zero (boundary_l0_eq_zero hu.2 hbd)).symm
  have hg_inj : Injective (fderiv ℝ g ξ) := by
    have hgd : HasFDerivAt g (fderiv ℝ g ξ) ξ :=
      ((hg_at ξ hξS).differentiableAt (by simp)).hasFDerivAt
    have hcomp : fderiv ℝ G ξ = incl3.comp (fderiv ℝ g ξ) := by
      rw [hG_eq.fderiv_eq]
      exact (incl3.hasFDerivAt.comp ξ hgd).fderiv
    have hmf : mfderiv (𝓡 3) I b z = fderiv ℝ G ξ := by
      classical
      have hmd : MDifferentiableAt (𝓡 3) I b z := (hb.2.1 z).mdifferentiableAt (by simp)
      have h1 : mfderiv (𝓡 3) I b z = fderivWithin ℝ G (range (𝓡 3)) (extChartAt (𝓡 3) z z) :=
        if_pos hmd
      simpa [ξ, ψ, fderivWithin_univ] using h1
    have hG_inj : Injective (fderiv ℝ G ξ) := hmf ▸ hb.2.2.1 z
    rw [hcomp] at hG_inj
    intro u v huv
    exact hG_inj (by simp [ContinuousLinearMap.comp_apply, huv])
  let L : R 3 ≃L[ℝ] R 3 :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g ξ).toLinearMap hg_inj rfl).toContinuousLinearEquiv
  have hL : HasFDerivAt g L.toContinuousLinearMap ξ :=
    ((hg_at ξ hξS).differentiableAt (by simp)).hasFDerivAt
  let e : OpenPartialHomeomorph (R 3) (R 3) :=
    (hg_at ξ hξS).toOpenPartialHomeomorph g hL (by simp)
  have hξ_e : ξ ∈ e.source := (hg_at ξ hξS).mem_toOpenPartialHomeomorph_source hL (by simp)
  have hcont_fd : ContinuousAt (fderiv ℝ g) ξ := by
    have hc := (hg_at ξ hξS).contDiffWithinAt.continuousWithinAt_fderivWithin
      uniqueDiffOn_univ (by simp) (mem_univ ξ)
    simpa [continuousWithinAt_univ, fderivWithin_univ] using hc
  have hnear_inj : ∀ᶠ u in 𝓝 ξ, Injective (fderiv ℝ g u) :=
    hcont_fd.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hg_inj)
  obtain ⟨S₀, hS₀_inj, hS₀_open, hξS₀⟩ := eventually_nhds_iff.mp hnear_inj
  let S' : Set (R 3) := e.source ∩ S ∩ S₀
  have hS'_open : IsOpen S' := (e.open_source.inter hS_open).inter hS₀_open
  have hξS' : ξ ∈ S' := ⟨⟨hξ_e, hξS⟩, hξS₀⟩
  let T' : Set (R 3) := e.target ∩ e.symm ⁻¹' S'
  have hT'_open : IsOpen T' := e.continuousOn_symm.isOpen_inter_preimage e.open_target hS'_open
  have hgξ_T' : g ξ ∈ T' := by
    refine ⟨(hg_at ξ hξS).image_mem_toOpenPartialHomeomorph_target hL (by simp), ?_⟩
    change e.symm (e ξ) ∈ S'
    rw [e.left_inv hξ_e]
    exact hξS'
  have he_symm_smooth : ∀ v ∈ T', ContDiffAt ℝ ∞ e.symm v := by
    intro v hv
    let u := e.symm v
    have huS' : u ∈ S' := hv.2
    have hu_inj : Injective (fderiv ℝ g u) := hS₀_inj u huS'.2
    let Lu : R 3 ≃L[ℝ] R 3 :=
      (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ g u).toLinearMap hu_inj rfl).toContinuousLinearEquiv
    have hLu : HasFDerivAt e Lu.toContinuousLinearMap u :=
      ((hg_at u huS'.1.2).differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hv.1 hLu (hg_at u huS'.1.2)
  let r : X → B := fun y => ψ.symm (e.symm (proj3 (P y)))
  obtain ⟨δ, hδ_pos, hball_target⟩ :=
    Metric.isOpen_iff.mp ψ.open_target ξ (mem_chart_target (R 3) z)
  let V : Set B := ψ.source ∩ ψ ⁻¹' Metric.ball ξ δ
  have hV_open : IsOpen V := ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
  let U₁ : Set X := (chartAt M4 x).source ∩ (proj3 ∘ P) ⁻¹' T'
  have hP_contOn : ContinuousOn (proj3 ∘ P) (chartAt M4 x).source :=
    proj3.continuous.comp_continuousOn
      ((continuousOn_extChartAt x).mono (by rw [extChartAt_source]))
  have hU₁_open : IsOpen U₁ := hP_contOn.isOpen_inter_preimage (chartAt M4 x).open_source hT'_open
  have hxU₁ : x ∈ U₁ := by
    refine ⟨mem_chart_source M4 x, ?_⟩
    change proj3 (P (b z)) ∈ T'
    have hgx : g ξ = proj3 (P (b z)) := by
      change proj3 (P (b (ψ.symm (ψ z)))) = proj3 (P (b z))
      rw [ψ.left_inv (mem_chart_source (R 3) z)]
    rwa [← hgx]
  have hr_smooth_U₁ : ∀ y ∈ U₁, ContMDiffAt I (𝓡 3) ∞ r y := by
    intro y hy
    have h1 : ContMDiffAt I 𝓘(ℝ, R 4) ∞ P y := contMDiffAt_extChartAt' (I := I) (x := x) hy.1
    have h2 : ContMDiffAt I 𝓘(ℝ, R 3) ∞ (proj3 ∘ P) y := proj3.contDiff.comp_contMDiffAt h1
    have h3 : ContMDiffAt I 𝓘(ℝ, R 3) ∞ (e.symm ∘ proj3 ∘ P) y :=
      (he_symm_smooth _ hy.2).comp_contMDiffAt h2
    have h4 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ.symm (e.symm (proj3 (P y))) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) hy.2.2.1.2.1
    exact h4.comp y h3
  let W_B : Set B := ψ.source ∩ ψ ⁻¹' S'
  have hWB_open : IsOpen W_B := ψ.continuousOn.isOpen_inter_preimage ψ.open_source hS'_open
  have hzWB : z ∈ W_B := ⟨mem_chart_source (R 3) z, hξS'⟩
  obtain ⟨U₂, hU₂_open, hU₂_pre⟩ := hb.1.isInducing.isOpen_iff.mp hWB_open
  have hxU₂ : x ∈ U₂ := by
    change z ∈ b ⁻¹' U₂
    rwa [hU₂_pre]
  have hr_fix_U₂ : ∀ w, b w ∈ U₂ → r (b w) = w := by
    intro w hw
    have hwWB : w ∈ W_B := hU₂_pre ▸ hw
    have hGw : G (ψ w) = P (b w) := by
      change P (b (ψ.symm (ψ w))) = P (b w)
      rw [ψ.left_inv hwWB.1]
    change ψ.symm (e.symm (proj3 (P (b w)))) = w
    rw [← hGw]
    change ψ.symm (e.symm (e (ψ w))) = w
    rw [e.left_inv hwWB.2.1.1, ψ.left_inv hwWB.1]
  have hr_contOn_U₁ : ContinuousOn r U₁ :=
    fun y hy => (hr_smooth_U₁ y hy).continuousAt.continuousWithinAt
  let U : Set X := (U₁ ∩ r ⁻¹' V) ∩ U₂
  have hU_open : IsOpen U :=
    (hr_contOn_U₁.isOpen_inter_preimage hU₁_open hV_open).inter hU₂_open
  have hrx : r x = z := hr_fix_U₂ z hxU₂
  have hxU : x ∈ U := ⟨⟨hxU₁, by
    change r x ∈ V
    rw [hrx]
    exact ⟨mem_chart_source (R 3) z, Metric.mem_ball_self hδ_pos⟩⟩, hxU₂⟩
  exact ⟨{
    U := U
    r := r
    δ := δ
    hU_open := hU_open
    hbz_mem := hxU
    hδ_pos := hδ_pos
    hball_target := hball_target
    hr_fix := fun w hw => hr_fix_U₂ w hw.2
    hr_smooth := fun y hy => hr_smooth_U₁ y hy.1.1
    hr_ball := fun y hy => hy.1.2
  }⟩

/-! ### Part 2: Single-step chart-convexity gluing operator -/

private structure GluingPatch {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) where
  z₀ : B
  loc : LocalRetraction b z₀
  η : X → ℝ
  hη_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ η
  hη_range : ∀ y, η y ∈ Icc (0 : ℝ) 1
  hη_supp : tsupport η ⊆ loc.U

private structure GluingState {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    (b : B → X) where
  W : Set X
  R : X → B
  hW_open : IsOpen W
  hR_fix : ∀ w, R (b w) = w
  hR_smooth : ∀ y ∈ W, ContMDiffAt I (𝓡 3) ∞ R y

private def initState {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [Nonempty B] (b : B → X) (hb : Injective b) : GluingState b where
  W := ∅
  R := Function.invFun b
  hW_open := isOpen_empty
  hR_fix := fun w => Function.leftInverse_invFun hb w
  hR_smooth := fun _ hy => hy.elim

private def glueStep {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    {b : B → X} (p : GluingPatch b) (st : GluingState b) : GluingState b := by
  classical
  let ψ := chartAt (R 3) p.z₀
  let K : Set X := tsupport p.η
  let O : Set X := interior {y | p.η y = 1}
  let V : Set B := ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p.z₀) p.loc.δ
  let M : Set X := (st.W ∩ st.R ⁻¹' V) ∩ p.loc.U
  let W' : Set X := (st.W \ K) ∪ M ∪ O
  let blend : X → B := fun y =>
    ψ.symm ((1 - p.η y) • ψ (st.R y) + p.η y • ψ (p.loc.r y))
  let R' : X → B := fun y =>
    if y ∈ O then p.loc.r y
    else if y ∈ M then blend y
    else st.R y
  have hO_sub_K : O ⊆ K := fun y hy => by
    have h1 : p.η y = 1 := (interior_subset hy : y ∈ {u | p.η u = 1})
    exact subset_closure (show p.η y ≠ 0 by rw [h1]; exact one_ne_zero)
  have hV_open : IsOpen V := ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
  have hR_contOn : ContinuousOn st.R st.W :=
    fun y hy => (st.hR_smooth y hy).continuousAt.continuousWithinAt
  have hM_open : IsOpen M :=
    (hR_contOn.isOpen_inter_preimage st.hW_open hV_open).inter p.loc.hU_open
  have hW'_open : IsOpen W' :=
    ((st.hW_open.sdiff isClosed_closure).union hM_open).union isOpen_interior
  have hEq_O : EqOn R' p.loc.r O := fun y hy => by simp [R', hy]
  have hEq_M : EqOn R' blend M := by
    intro y hy
    by_cases hyO : y ∈ O
    · have h1 : p.η y = 1 := (interior_subset hyO : y ∈ {u | p.η u = 1})
      have hry_src : p.loc.r y ∈ ψ.source := (p.loc.hr_ball y hy.2).1
      simp only [R', blend, hyO, ↓reduceIte, h1, sub_self, zero_smul, one_smul, zero_add]
      exact (ψ.left_inv hry_src).symm
    · simp [R', hyO, hy]
  have hEq_compl_K : ∀ y, y ∉ K → R' y = st.R y := by
    intro y hyK
    have hyO : y ∉ O := fun h => hyK (hO_sub_K h)
    have h0 : p.η y = 0 := notMem_support.mp fun h => hyK (subset_closure h)
    by_cases hyM : y ∈ M
    · have hRy_src : st.R y ∈ ψ.source := hyM.1.2.1
      simp only [R', blend, hyO, hyM, ↓reduceIte, h0, sub_zero, one_smul, zero_smul, add_zero]
      exact ψ.left_inv hRy_src
    · simp [R', hyO, hyM]
  have hR'_smooth : ∀ y ∈ W', ContMDiffAt I (𝓡 3) ∞ R' y := by
    intro y hy
    rcases hy with (hyWK | hyM) | hyO
    · have heq : R' =ᶠ[𝓝 y] st.R :=
        Filter.eventuallyEq_of_mem ((st.hW_open.sdiff isClosed_closure).mem_nhds hyWK)
          (fun u hu => hEq_compl_K u hu.2)
      exact (st.hR_smooth y hyWK.1).congr_of_eventuallyEq heq
    · have hconv : (1 - p.η y) • ψ (st.R y) + p.η y • ψ (p.loc.r y) ∈ Metric.ball (ψ p.z₀) p.loc.δ := by
        have hη := p.hη_range y
        exact convex_ball (ψ p.z₀) p.loc.δ hyM.1.2.2 (p.loc.hr_ball y hyM.2).2
          (sub_nonneg.mpr hη.2) hη.1 (sub_add_cancel 1 (p.η y))
      have hψR : ContMDiffAt I (𝓡 3) ∞ (ψ ∘ st.R) y :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.z₀) hyM.1.2.1).comp y
          (st.hR_smooth y hyM.1.1)
      have hψr : ContMDiffAt I (𝓡 3) ∞ (ψ ∘ p.loc.r) y :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.z₀)
          (p.loc.hr_ball y hyM.2).1).comp y (p.loc.hr_smooth y hyM.2)
      have hcomb : ContMDiffAt I (𝓡 3) ∞
          (fun u => (1 - p.η u) • ψ (st.R u) + p.η u • ψ (p.loc.r u)) y :=
        ((contMDiffAt_const.sub (p.hη_smooth y)).smul hψR).add ((p.hη_smooth y).smul hψr)
      have hψsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ.symm
          ((1 - p.η y) • ψ (st.R y) + p.η y • ψ (p.loc.r y)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p.z₀)
          (p.loc.hball_target hconv)
      have hblend : ContMDiffAt I (𝓡 3) ∞ blend y := hψsymm.comp y hcomb
      have heq : R' =ᶠ[𝓝 y] blend :=
        Filter.eventuallyEq_of_mem (hM_open.mem_nhds hyM) hEq_M
      exact hblend.congr_of_eventuallyEq heq
    · have hyU : y ∈ p.loc.U := p.hη_supp (hO_sub_K hyO)
      have heq : R' =ᶠ[𝓝 y] p.loc.r :=
        Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hyO) hEq_O
      exact (p.loc.hr_smooth y hyU).congr_of_eventuallyEq heq
  have hR'_fix : ∀ w, R' (b w) = w := by
    intro w
    by_cases hwO : b w ∈ O
    · rw [hEq_O hwO]
      exact p.loc.hr_fix w (p.hη_supp (hO_sub_K hwO))
    · by_cases hwM : b w ∈ M
      · rw [hEq_M hwM]
        have hRw : st.R (b w) = w := st.hR_fix w
        have hrw : p.loc.r (b w) = w := p.loc.hr_fix w hwM.2
        have hw_src : w ∈ ψ.source := by
          have := hwM.1.2.1
          rwa [hRw] at this
        change ψ.symm ((1 - p.η (b w)) • ψ (st.R (b w)) + p.η (b w) • ψ (p.loc.r (b w))) = w
        rw [hRw, hrw, ← add_smul, sub_add_cancel, one_smul, ψ.left_inv hw_src]
      · simp [R', hwO, hwM, st.hR_fix w]
  exact {
    W := W'
    R := R'
    hW_open := hW'_open
    hR_fix := hR'_fix
    hR_smooth := hR'_smooth
  }

private lemma glueStep_cover {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    {b : B → X} (p : GluingPatch b) (st : GluingState b) :
    (st.W ∩ range b) ∪ (interior {y | p.η y = 1} ∩ range b) ⊆ (glueStep p st).W := by
  rintro x (⟨hxW, ⟨w, rfl⟩⟩ | ⟨hxO, -⟩)
  · by_cases hxK : b w ∈ tsupport p.η
    · left; right
      have hxU : b w ∈ p.loc.U := p.hη_supp hxK
      refine ⟨⟨hxW, ?_⟩, hxU⟩
      change st.R (b w) ∈ (chartAt (R 3) p.z₀).source ∧
        chartAt (R 3) p.z₀ (st.R (b w)) ∈ Metric.ball (chartAt (R 3) p.z₀ p.z₀) p.loc.δ
      rw [st.hR_fix w, ← p.loc.hr_fix w hxU]
      exact p.loc.hr_ball (b w) hxU
    · left; left
      exact ⟨hxW, hxK⟩
  · right
    exact hxO

private lemma glueStep_eq_outside {X B : Type}
    [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    {b : B → X} (p : GluingPatch b) (st : GluingState b) {y : X}
    (hy : y ∉ tsupport p.η) :
    (glueStep p st).R y = st.R y := by
  classical
  have hyO : y ∉ interior {u | p.η u = 1} := fun h => by
    have h1 : p.η y = 1 := (interior_subset h : y ∈ {u | p.η u = 1})
    exact hy (subset_closure (show p.η y ≠ 0 by rw [h1]; exact one_ne_zero))
  have h0 : p.η y = 0 := notMem_support.mp fun h => hy (subset_closure h)
  change (if y ∈ interior {u | p.η u = 1} then p.loc.r y
    else if y ∈ (st.W ∩ st.R ⁻¹' ((chartAt (R 3) p.z₀).source ∩
      chartAt (R 3) p.z₀ ⁻¹' Metric.ball (chartAt (R 3) p.z₀ p.z₀) p.loc.δ)) ∩ p.loc.U then
      (chartAt (R 3) p.z₀).symm
        ((1 - p.η y) • chartAt (R 3) p.z₀ (st.R y) + p.η y • chartAt (R 3) p.z₀ (p.loc.r y))
    else st.R y) = st.R y
  rw [if_neg hyO]
  split_ifs with hM
  · rw [h0, sub_zero, one_smul, zero_smul, add_zero]
    exact (chartAt (R 3) p.z₀).left_inv hM.1.2.1
  · rfl

/-! ### Part 3: Countable locally finite gluing and eventual stabilization over noncompact `B` -/

private theorem glue_local_retractions {X B : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace M4 X] [IsManifold I ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
    [ChartedSpace (R 3) B] [IsManifold (𝓡 3) ∞ B]
    [Nonempty B] (b : B → X) (hb : IsBoundaryRealization b) :
    ∃ r : X → B, (∀ z, r (b z) = z) ∧
      ∀ z, ∀ᶠ y in 𝓝 (b z), ContMDiffAt I (𝓡 3) ∞ r y := by
  classical
  have hloc : ∀ z : B, Nonempty (LocalRetraction b z) :=
    exists_local_boundary_retraction b hb
  let loc : ∀ z : B, LocalRetraction b z := fun z => Classical.choice (hloc z)
  let zOf : X → B := Function.invFun b
  let Umap : X → Set X := fun x => (loc (zOf x)).U
  have hUmap : ∀ x ∈ range b, Umap x ∈ 𝓝 x := by
    rintro _ ⟨z, rfl⟩
    have hz : zOf (b z) = z := Function.leftInverse_invFun hb.1.injective z
    change (loc (zOf (b z))).U ∈ 𝓝 (b z)
    rw [hz]
    exact (loc z).hU_open.mem_nhds (loc z).hbz_mem
  have : LocallyCompactSpace M4 := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace M4 X
  obtain ⟨ι, f, hf_sub⟩ :=
    SmoothBumpCovering.exists_isSubordinate I hb.1.isClosed_range hUmap
  let : Encodable ι := f.locallyFinite.encodable fun i => (f i).nonempty_support
  let stepIdx : ℕ → Option ι := fun k =>
    match Encodable.decode (α := ι) k with
    | some i => if Encodable.encode i = k then some i else none
    | none => none
  have stepIdx_encode (i : ι) : stepIdx (Encodable.encode i) = some i := by
    simp [stepIdx, Encodable.encodek]
  have encode_eq_of_stepIdx {k : ℕ} {i : ι} (h : stepIdx k = some i) :
      Encodable.encode i = k := by
    simp only [stepIdx] at h
    cases hdec : Encodable.decode (α := ι) k with
    | none => simp [hdec] at h
    | some j =>
      simp only [hdec] at h
      by_cases heq : Encodable.encode j = k
      · simp only [heq, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ heq
      · simp [heq] at h
  let patch : ι → GluingPatch b := fun i =>
    { z₀ := zOf (f.c i)
      loc := loc (zOf (f.c i))
      η := f i
      hη_smooth := (f i).contMDiff
      hη_range := fun y => (f i).mem_Icc
      hη_supp := hf_sub i }
  let seq : ℕ → GluingState b :=
    Nat.rec (initState b hb.1.injective) fun k st =>
      match stepIdx k with
      | some i => glueStep (patch i) st
      | none => st
  have hseq_succ (k : ℕ) :
      seq (k + 1) = match stepIdx k with
        | some i => glueStep (patch i) (seq k)
        | none => seq k := rfl
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ range b, x ∈ (seq m).W → x ∈ (seq n).W := by
    intro m n hmn x hx hxm
    induction hmn with
    | refl => exact hxm
    | @step k _ ih =>
      rw [hseq_succ]
      cases hst : stepIdx k with
      | none => exact ih
      | some i => exact glueStep_cover (patch i) (seq k) (Or.inl ⟨ih, hx⟩)
  have hseq_stable : ∀ {y : X} {M n : ℕ}, M ≤ n →
      (∀ k ≥ M, ∀ i, stepIdx k = some i → y ∉ tsupport (f i)) →
      (seq n).R y = (seq M).R y := by
    intro y M n hMn havoid
    induction hMn with
    | refl => rfl
    | @step k hMk ih =>
      rw [hseq_succ]
      cases hst : stepIdx k with
      | none => exact ih
      | some i =>
        rw [glueStep_eq_outside (patch i) (seq k) (havoid k hMk i hst)]
        exact ih
  have hfin_tsupp : LocallyFinite (fun i : ι => tsupport (f i)) := f.locallyFinite.closure
  let cutoff : X → ℕ := fun x =>
    (hfin_tsupp.point_finite x).toFinset.sup (fun i => Encodable.encode i + 1)
  let r : X → B := fun x => (seq (cutoff x)).R x
  have hcutoff_avoid (x : X) :
      ∀ k ≥ cutoff x, ∀ i, stepIdx k = some i → x ∉ tsupport (f i) := by
    intro k hk i hst hmem
    have hi : i ∈ (hfin_tsupp.point_finite x).toFinset :=
      (Set.Finite.mem_toFinset _).mpr hmem
    have hle : Encodable.encode i + 1 ≤ cutoff x :=
      Finset.le_sup (f := fun j => Encodable.encode j + 1) hi
    have heq : Encodable.encode i = k := encode_eq_of_stepIdx hst
    omega
  have hr_eq_of_avoid {y : X} {N : ℕ}
      (havoid : ∀ k ≥ N, ∀ i, stepIdx k = some i → y ∉ tsupport (f i)) :
      r y = (seq N).R y := by
    let L := max N (cutoff y)
    have h1 : (seq L).R y = (seq N).R y := hseq_stable (le_max_left _ _) havoid
    have h2 : (seq L).R y = (seq (cutoff y)).R y :=
      hseq_stable (le_max_right _ _) (hcutoff_avoid y)
    exact h2.symm.trans h1
  refine ⟨r, fun z => (seq (cutoff (b z))).hR_fix z, fun z => ?_⟩
  obtain ⟨Nz, hNz_nhds, hNz_fin⟩ := hfin_tsupp (b z)
  let M : ℕ := hNz_fin.toFinset.sup (fun i => Encodable.encode i + 1)
  let i₀ : ι := f.ind (b z) (mem_range_self z)
  let k₀ : ℕ := Encodable.encode i₀
  let N : ℕ := max M (k₀ + 1)
  have hbz_O : b z ∈ interior {y | (f i₀) y = 1} :=
    mem_interior_iff_mem_nhds.mpr (f.eventuallyEq_one (b z) (mem_range_self z))
  have hbz_W_succ : b z ∈ (seq (k₀ + 1)).W := by
    rw [hseq_succ, stepIdx_encode i₀]
    exact glueStep_cover (patch i₀) (seq k₀) (Or.inr ⟨hbz_O, mem_range_self z⟩)
  have hbz_WN : b z ∈ (seq N).W :=
    hseq_mono (le_max_right M (k₀ + 1)) (b z) (mem_range_self z) hbz_W_succ
  let Ω : Set X := interior Nz ∩ (seq N).W
  have hΩ_open : IsOpen Ω := isOpen_interior.inter (seq N).hW_open
  have hbz_Ω : b z ∈ Ω := ⟨mem_interior_iff_mem_nhds.mpr hNz_nhds, hbz_WN⟩
  have hEq_Ω : EqOn r (seq N).R Ω := by
    intro y hy
    refine hr_eq_of_avoid fun k hk i hst hmem => ?_
    have hi : i ∈ hNz_fin.toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨y, hmem, interior_subset hy.1⟩
    have hle : Encodable.encode i + 1 ≤ M :=
      Finset.le_sup (f := fun j => Encodable.encode j + 1) hi
    have heq : Encodable.encode i = k := encode_eq_of_stepIdx hst
    omega
  filter_upwards [hΩ_open.mem_nhds hbz_Ω] with y hy
  have heq : r =ᶠ[𝓝 y] (seq N).R := Filter.eventuallyEq_of_mem (hΩ_open.mem_nhds hy) hEq_Ω
  exact ((seq N).hR_smooth y hy.2).congr_of_eventuallyEq heq

end

end OMA.P_mo_320319_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_320319_R1_H2_R1_H1_R1.H1 :=
  fun _X _B _ _ _ _ _ _ _ _ _ _ _ b hb =>
    OMA.P_mo_320319_R1_H2_R1_H1_R1_H1.glue_local_retractions b hb
