import OMAReductions.R_mo_346293_R1_H2_R1
import Mathlib

-- Step mo-346293.R1.H2.R1.H1: hypothesis H1 of reduction mo-346293.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]     [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],     ∃ C : Set (Opens X), sSup C = ⊤ ∧       ∀ U ∈ C, ∃ x : X, (U : Set X) ⊆ (chartAt (Fin d → ℂ) x).source ∧         ∀ V ∈ C, Convex ℝ (chartAt (Fin d → ℂ) x '' ((U : Set X) ∩ (V : Set X)))

open Finset
open Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace ConvexAtlas
section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half the second derivative of squared distance to f p along the line through x with velocity v. -/
private def curvature (f : E → H) (p x v : E) : ℝ :=
  ⟪f x - f p, fderiv ℝ (fderiv ℝ f) x v v⟫ + ⟪fderiv ℝ f x v, fderiv ℝ f x v⟫

/-- Strict positivity at p on the unit sphere persists on a common neighborhood. -/
private theorem curv_nonneg {f : E → H} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (hi : Function.Injective (fderiv ℝ f p)) :
    ∀ᶠ x in 𝓝 p, ∀ v, 0 ≤ curvature f p x v := by
  have h : ∀ᶠ x in 𝓝 p, ∀ v ∈ sphere (0 : E) 1, 0 < curvature f p x v := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by intro e; simp [e] at hv
    have hp : 0 < curvature f p p v := by
      have hne : fderiv ℝ f p v ≠ 0 := fun e => hv0 (hi (e.trans (map_zero _).symm))
      simpa [curvature] using (real_inner_self_pos.mpr hne)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
    have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) p := h1.fderiv_right (by norm_num)
    have hc : ContinuousAt (fun z : E × E => curvature f p z.1 z.2) (p,v) := by
      have a := hf.continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (p,v)))
      have b := h1.continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (p,v)))
      have c := h2.continuousAt.comp (f := Prod.fst) (continuousAt_fst (p := (p,v)))
      exact ((a.sub continuousAt_const).inner
        ((c.clm_apply continuousAt_snd).clm_apply continuousAt_snd)).add
        ((b.clm_apply continuousAt_snd).inner (b.clm_apply continuousAt_snd))
    exact hc.eventually (lt_mem_nhds hp)
  filter_upwards [h] with x hx v
  by_cases e : v = 0
  · simp [curvature,e]
  have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have hpos := hx (‖v‖⁻¹ • v) (by simpa using hn)
  have he : curvature f p x (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * curvature f p x v := by
    simp only [curvature, map_smul, smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [he] at hpos
  exact nonneg_of_mul_nonneg_right hpos.le (by positivity)

/-- Restrict to segments to obtain local convexity of squared distance in the new coordinates. -/
private theorem small_convex {f : E → H} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (hi : Function.Injective (fderiv ℝ f p)) :
    ∃ s ∈ 𝓝 p, ConvexOn ℝ s (fun x => ⟪f x - f p, f x - f p⟫) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by norm_num)).and
    (curv_nonneg hf hi))
  refine ⟨ball p r, ball_mem_nhds _ hr, convex_ball _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let v := y - x
  let l := fun t : ℝ => x + t • v
  let w := fun t => f (l t) - f p
  let u := fun t => fderiv ℝ f (l t) v
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ ball p r := by
    have heq : l t = (1-t) • x + t • y := by unfold l v; module
    rw [heq]
    exact convex_ball p r hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have dl (t) : HasDerivAt l v t := by
    simpa [l] using (((hasDerivAt_id' t).smul_const v).const_add x)
  have dw (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt w (u t) t := by
    have h := (hr' (hs t ht)).1
    exact (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).sub_const _)
  have du (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt u (fderiv ℝ (fderiv ℝ f) (l t) v v) t := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ f) (l t) := (hr' (hs t ht)).1.fderiv_right (by norm_num)
    simpa only [map_zero, add_zero, u, Function.comp_def] using!
      (((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).clm_apply
        (hasDerivAt_const t v))
  have cv : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => ⟪w t, w t⟫) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => 2 * ⟪w t,u t⟫)
      (f'' := fun t => 2 * curvature f p (l t) v) (convex_Icc _ _) ?_ ?_ ?_ ?_
    · exact fun t ht => ((dw t ht).continuousAt.inner (dw t ht).continuousAt).continuousWithinAt
    · intro t ht
      have h := dw t (interior_subset ht)
      rw [two_mul, show ⟪w t,u t⟫ + ⟪w t,u t⟫ = ⟪w t,u t⟫ + ⟪u t,w t⟫ from congrArg (⟪w t,u t⟫ + ·) (real_inner_comm _ _)]
      exact (h.inner ℝ h).hasDerivWithinAt
    · intro t ht
      exact (((dw t (interior_subset ht)).inner ℝ (du t (interior_subset ht))).const_mul 2).hasDerivWithinAt
    · exact fun t ht => mul_nonneg (by norm_num) ((hr' (hs t (interior_subset ht))).2 v)
  have h := cv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have heq : l b = a • x + b • y := by
    rw [show a = 1-b by linarith]
    unfold l v
    module
  simpa [w, heq, show l 0 = x by simp [l], show l 1 = y by simp [l,v]] using h
end

section
variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X]


/-- Use the Euclidean norm to cut out balls, even though the charts carry the sup norm. -/
private def eu : (Fin d → ℂ) ≃L[ℂ] (EuclideanSpace ℂ (Fin d)) := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm

private theorem change_smooth (i j x : X) (hi : x ∈ (chartAt (Fin d → ℂ) i).source)
    (hj : x ∈ (chartAt (Fin d → ℂ) j).source) :
    ContDiffAt ℝ 2 ((chartAt (Fin d → ℂ) j) ∘ (chartAt (Fin d → ℂ) i).symm) (chartAt (Fin d → ℂ) i x) := by
  let e := (chartAt (Fin d → ℂ) i).symm.trans (chartAt (Fin d → ℂ) j)
  have hp : chartAt (Fin d → ℂ) i x ∈ e.source := by
    refine ⟨(chartAt (Fin d → ℂ) i).map_source hi, ?_⟩
    change (chartAt (Fin d → ℂ) i).symm (chartAt (Fin d → ℂ) i x) ∈ (chartAt (Fin d → ℂ) j).source
    rwa [(chartAt (Fin d → ℂ) i).left_inv hi]
  have hm : e ∈ contDiffGroupoid ∞ (𝓘(ℂ, (Fin d → ℂ))) :=
    HasGroupoid.compatible (chart_mem_atlas _ _) (chart_mem_atlas _ _)
  have hc : ContDiffOn ℂ ∞ e e.source := contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_contDiffGroupoid hm)
  have ht : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  exact ((hc.contDiffAt (e.open_source.mem_nhds hp)).of_le ht).restrict_scalars ℝ

private def nb (i x : X) (r : ℝ) : Set X :=
  (chartAt (Fin d → ℂ) i).source ∩ (eu ∘ (chartAt (Fin d → ℂ) i)) ⁻¹' ball (eu (chartAt (Fin d → ℂ) i x)) r

omit [IsManifold (𝓘(ℂ, (Fin d → ℂ))) ∞ X] in
private theorem nb_small (i x : X) (hi : x ∈ (chartAt (Fin d → ℂ) i).source) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), nb (d := d) i x r ⊆ s := by
  let e := chartAt (Fin d → ℂ) i
  have h : ContinuousAt (e.symm ∘ eu.symm) (eu (e x)) := by
    apply ContinuousAt.comp _ eu.symm.continuous.continuousAt
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact e.symm.continuousAt (e.map_source hi)
  have h' : (e.symm ∘ eu.symm) ⁻¹' s ∈ 𝓝 (eu (e x)) := by
    apply h.preimage_mem_nhds
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, e.left_inv hi] using hs
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp h'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr y hy
  have hy' : e.symm (eu.symm (eu (e y))) ∈ s := hd (ball_subset_ball (le_of_lt hr) hy.2)
  rwa [ContinuousLinearEquiv.symm_apply_apply, e.left_inv hy.1] at hy'

/-- Sufficiently small balls in chart i have convex images in chart j near a common point. -/
private theorem in_chart (i j x : X) (hi : x ∈ (chartAt (Fin d → ℂ) i).source)
    (hj : x ∈ (chartAt (Fin d → ℂ) j).source) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), nb (d := d) i x r ⊆ (chartAt (Fin d → ℂ) j).source ∧
      Convex ℝ (chartAt (Fin d → ℂ) j '' nb (d := d) i x r) := by
  let a := chartAt (Fin d → ℂ) i
  let b := chartAt (Fin d → ℂ) j
  let f : (Fin d → ℂ) → (EuclideanSpace ℂ (Fin d)) := eu ∘ a ∘ b.symm
  let g : (EuclideanSpace ℂ (Fin d)) → (Fin d → ℂ) := b ∘ a.symm ∘ eu.symm
  have h0 : f (b x) = eu (a x) := by simp only [f, Function.comp_apply, b.left_inv hj]
  have hf : ContDiffAt ℝ 2 f (b x) :=
    ((eu.contDiff (n := 2)).contDiffAt.restrict_scalars ℝ).comp _ (change_smooth j i x hj hi)
  have hg : ContDiffAt ℝ 2 g (f (b x)) := by
    rw [h0]
    change ContDiffAt ℝ 2 ((b ∘ a.symm) ∘ eu.symm) (eu (a x))
    apply ContDiffAt.comp _ _ ((eu.symm.contDiff (n := 2)).contDiffAt.restrict_scalars ℝ)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact change_smooth i j x hi hj
  have hba : b.symm ⁻¹' a.source ∈ 𝓝 (b x) := by
    apply (b.symm.continuousAt (b.map_source hj)).preimage_mem_nhds
    rw [b.left_inv hj]
    exact a.open_source.mem_nhds hi
  have htarget := b.open_target.mem_nhds (b.map_source hj)
  have hid : (g ∘ f) =ᶠ[𝓝 (b x)] id := by
    filter_upwards [hba, htarget] with z hz hz'
    simp only [g, f, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      a.left_inv (show b.symm z ∈ a.source from hz), b.right_inv hz', id_eq]
  have hinj : Function.Injective (fderiv ℝ f (b x)) := by
    have he := hid.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hg.differentiableAt (by norm_num)) (hf.differentiableAt (by norm_num)),
        fderiv_id] at he
    intro u v heq
    have h : (fderiv ℝ g (f (b x))).comp (fderiv ℝ f (b x)) u =
        (fderiv ℝ g (f (b x))).comp (fderiv ℝ f (b x)) v := by
      simp only [ContinuousLinearMap.comp_apply, heq]
    rw [he] at h
    exact h
  obtain ⟨s,hs,hcv⟩ := small_convex hf hinj
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem hba htarget))
  let t := ball (b x) δ
  have ht : b.source ∩ b ⁻¹' t ∈ 𝓝 x := inter_mem (b.open_source.mem_nhds hj)
    ((b.continuousAt hj).preimage_mem_nhds (ball_mem_nhds _ hδ))
  filter_upwards [self_mem_nhdsWithin, nb_small i x hi ht] with r hr hsmall
  refine ⟨fun y hy => (hsmall hy).1, ?_⟩
  have hrp : 0 < r := hr
  have eq : b '' nb (d := d) i x r =
      t ∩ {z | z ∈ s ∧ ⟪f z - f (b x), f z - f (b x)⟫ < r ^ 2} := by
    ext z
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq, real_inner_self_eq_norm_sq, h0,
      sq_lt_sq₀ (norm_nonneg _) hrp.le, ← dist_eq_norm]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy1 := hsmall hy
      refine ⟨hy1.2, (hsub hy1.2).1, ?_⟩
      simp only [f, Function.comp_apply, b.left_inv hy1.1]
      exact hy.2
    · rintro ⟨hz,_,hz'⟩
      obtain ⟨_,ha,hb⟩ := hsub hz
      exact ⟨b.symm z, ⟨ha,hz'⟩, b.right_inv hb⟩
  change Convex ℝ (b '' nb (d := d) i x r)
  rw [eq]
  exact (convex_ball _ _).inter (hcv.convex_lt _)

variable [T2Space X] [SecondCountableTopology X]

private theorem cover :
    ∃ C : Set (Opens X), sSup C = ⊤ ∧ ∀ U ∈ C, ∃ i : X,
      (U : Set X) ⊆ (chartAt (Fin d → ℂ) i).source ∧
      ∀ V ∈ C, Convex ℝ (chartAt (Fin d → ℂ) i '' ((U : Set X) ∩ (V : Set X))) := by
  classical
  let := ChartedSpace.locallyCompactSpace (Fin d → ℂ) X
  have shrink (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ (chartAt (Fin d → ℂ) x).source := by
    obtain ⟨W,hW,hx,hs,_⟩ := exists_open_between_and_isCompact_closure isCompact_singleton
      (chartAt (Fin d → ℂ) x).open_source (Set.singleton_subset_iff.mpr (mem_chart_source (Fin d → ℂ) x))
    exact ⟨W,hW,hx (Set.mem_singleton x),hs⟩
  choose W ho hw hs using shrink
  obtain ⟨U,hu,hU,hf,hsub⟩ := precise_refinement W ho
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hw x⟩)
  have hc (i : X) : closure (U i) ⊆ (chartAt (Fin d → ℂ) i).source :=
    (closure_mono (hsub i)).trans (hs i)
  have hi (x : X) : ∃ i, x ∈ U i := Set.mem_iUnion.mp (by rw [hU]; trivial)
  choose I hI using hi
  -- At x avoid the closures of every patch missing x. For the finitely many remaining
  -- charts, make the ball small enough for simultaneous convexity.
  have refineAt (x : X) : ∃ V : Opens X, x ∈ V ∧ (V : Set X) ⊆ U (I x) ∧
      (∀ y ∈ (V : Set X), ∀ i, y ∈ closure (U i) → x ∈ closure (U i)) ∧
      (∀ i, x ∈ closure (U i) → (V : Set X) ⊆ (chartAt (Fin d → ℂ) i).source ∧
        Convex ℝ (chartAt (Fin d → ℂ) i '' (V : Set X))) := by
    let i := I x
    have hix : x ∈ (chartAt (Fin d → ℂ) i).source := hc i (subset_closure (hI x))
    have ht := hf.closure.eventually_subset (fun _ => isClosed_closure) x
    have hsmall := nb_small i x hix (inter_mem ((hu i).mem_nhds (hI x)) ht)
    have hall : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ∈ {j | x ∈ closure (U j)},
        nb (d := d) i x r ⊆ (chartAt (Fin d → ℂ) j).source ∧
        Convex ℝ (chartAt (Fin d → ℂ) j '' nb (d := d) i x r) :=
      (hf.closure.point_finite x).eventually_all.mpr fun j hj =>
        in_chart i j x hix (hc j hj)
    obtain ⟨r,hr,hr',hr''⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and (hsmall.and hall)).exists
    have hop : IsOpen (nb (d := d) i x r) :=
      (eu.continuous.comp_continuousOn (chartAt (Fin d → ℂ) i).continuousOn).isOpen_inter_preimage
        (chartAt (Fin d → ℂ) i).open_source isOpen_ball
    refine ⟨⟨_,hop⟩, ⟨hix, mem_ball_self hr⟩, fun y hy => (hr' hy).1, ?_, hr''⟩
    exact fun y hy j hj => (hr' hy).2 (show j ∈ {k | y ∈ closure (U k)} from hj)
  choose V hv hvU ha hb using refineAt
  refine ⟨Set.range V, ?_, ?_⟩
  · apply top_unique
    intro x _
    exact Opens.mem_sSup.mpr ⟨V x, Set.mem_range_self x, hv x⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨hsx,hcx⟩ := hb x (I x) (subset_closure (hI x))
    refine ⟨I x, hsx, ?_⟩
    rintro _ ⟨y,rfl⟩
    -- If the two balls meet, y belongs to the closure of the parent patch for x.
    by_cases h : ((V x : Set X) ∩ (V y : Set X)).Nonempty
    · obtain ⟨z,hzx,hzy⟩ := h
      obtain ⟨hsy,hcy⟩ := hb y (I x) (ha y z hzy (I x) (subset_closure (hvU x hzx)))
      rw [(chartAt (Fin d → ℂ) (I x)).injOn.image_inter hsx hsy]
      exact hcx.inter hcy
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty]
      exact convex_empty
end
end ConvexAtlas
end

theorem OMA.solution : OMA.R_mo_346293_R1_H2_R1.H1 := by
  intro d X _ _ _ _ _
  exact ConvexAtlas.cover (d := d) (X := X)
