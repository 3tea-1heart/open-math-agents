import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ}
namespace RegularPathCornerChart
theorem advancing_corner_arc (C : RegularPathCornerChart γ t)
    (hl : StrictMono C.leftParameter) (hr : StrictMono C.rightParameter)
    {O : Set M} (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ (P : SmoothCompactArc planeModel M) (a b l r : ℝ),
      P.start = -2 ∧ P.finish = 2 ∧ 0 < b ∧
      C.lower < l ∧ l < t ∧ t < r ∧ r < C.upper ∧
      P.curve P.start = γ.extend l ∧ P.curve P.finish = γ.extend r ∧
      MapsTo P.curve (Icc P.start P.finish) O ∧
      (∀ s ∈ Icc P.start P.finish,
        P.curve s ∈ C.chart.source ∧ C.chart (P.curve s) =
          scaledGraphJoin C.leftGraph C.rightGraph a b s) ∧
      P.curve =ᶠ[𝓝 P.start]
        (fun s => γ.extend (C.leftParameter.symm (a+b*s))) ∧
      P.curve =ᶠ[𝓝 P.finish]
        (fun s => γ.extend (C.rightParameter.symm (a+b*s))) := by
  let V := C.chart.target ∩ C.chart.symm ⁻¹' O
  have hV : IsOpen V := C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hO
  have htS := (C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).1
  have htV : C.chart (γ.extend t) ∈ V :=
    ⟨C.chart.map_source htS,by simpa only [mem_preimage,C.chart.left_inv htS] using htO⟩
  let a := C.leftParameter t
  obtain ⟨b,hb,htraceL,htraceR,hblend⟩ := C.advancing_corner_parameters hl hr hV htV
  obtain ⟨Q,hQs,hQf,hQc,hQL,hQR⟩ := scaled_graph_join_arc C.left_smooth C.right_smooth a hb.ne'
  have hQV : MapsTo Q.curve (Icc Q.start Q.finish) V := by
    intro s hs
    rw [hQc,scaledGraphJoin_eq_blend]
    apply hblend s (by simpa only [hQs,hQf] using hs)
    exact centeredSmoothStep_bounds s
  obtain ⟨P,hPs,hPf,hPc,hcoord⟩ := smooth_arc_chart_transport Q C.chart
    C.chart_smooth C.inverse_smooth (fun s hs => (hQV hs).1)
  have hPs' : P.start = -2 := hPs.trans hQs
  have hPf' : P.finish = 2 := hPf.trans hQf
  obtain ⟨l,hlt,hel⟩ := htraceL
  obtain ⟨r,hrt,her⟩ := htraceR
  have hLn : ∀ᶠ s in 𝓝 P.start,
      a+b*s ∈ C.leftParameter '' Ioo C.lower t := by
    have he : a+b*P.start = a-2*b := by rw [hPs']; ring
    apply (show Continuous (fun s : ℝ => a+b*s) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.leftParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨l,hlt,hel⟩
  have hRn : ∀ᶠ s in 𝓝 P.finish,
      a+b*s ∈ C.rightParameter '' Ioo t C.upper := by
    have he : a+b*P.finish = a+2*b := by rw [hPf']; ring
    apply (show Continuous (fun s : ℝ => a+b*s) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.rightParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨r,hrt,her⟩
  have hPL : P.curve =ᶠ[𝓝 P.start]
      (fun s => γ.extend (C.leftParameter.symm (a+b*s))) := by
    have hQL' : Q.curve =ᶠ[𝓝 P.start] (fun s => ![a+b*s,C.leftGraph (a+b*s)]) := by
      simpa only [hPs] using hQL
    filter_upwards [hQL',hLn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s) = _
    rw [hs]
    exact (C.left_graph_realized (image_mono Ioo_subset_Icc_self hxs)).2
  have hPR : P.curve =ᶠ[𝓝 P.finish]
      (fun s => γ.extend (C.rightParameter.symm (a+b*s))) := by
    have hQR' : Q.curve =ᶠ[𝓝 P.finish] (fun s => ![a+b*s,C.rightGraph (a+b*s)]) := by
      simpa only [hPf] using hQR
    filter_upwards [hQR',hRn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s) = _
    rw [hs]
    exact (C.right_graph_realized (image_mono Ioo_subset_Icc_self hxs)).2
  refine ⟨P,a,b,l,r,hPs',hPf',hb,hlt.1,hlt.2,hrt.1,hrt.2,?_,?_,?_,?_,hPL,hPR⟩
  · have he : a+b*P.start = a-2*b := by rw [hPs']; ring
    rw [hPL.eq_of_nhds,he,← hel,C.leftParameter.symm_apply_apply]
  · have he : a+b*P.finish = a+2*b := by rw [hPf']; ring
    rw [hPR.eq_of_nhds,he,← her,C.rightParameter.symm_apply_apply]
  · intro s hs
    have hsQ : s ∈ Icc Q.start Q.finish := by simpa only [hPs,hPf] using hs
    rw [hPc]
    exact (hQV hsQ).2
  · intro s hs
    have hc := hcoord s (P.interval_subset hs)
    rw [hQc] at hc
    exact hc
end RegularPathCornerChart
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma roundedReturnCurve_opposite_ne_of_ne {f g : ℝ → ℝ} {a b t : ℝ}
    (ht : 0 < t) (hgap : f (a+b*t^2) ≠ g (a+b*t^2)) :
    roundedReturnCurve f g a b (-t) ≠ roundedReturnCurve f g a b t := by
  intro he
  have hy := congrFun he 1
  change (1-centeredSmoothStep (-t))*f (a+b*(-t)^2)+centeredSmoothStep (-t)*g (a+b*(-t)^2) =
    (1-centeredSmoothStep t)*f (a+b*t^2)+centeredSmoothStep t*g (a+b*t^2) at hy
  rw [neg_sq] at hy
  have hn := mul_ne_zero
    (sub_ne_zero.mpr (ne_of_gt (centeredSmoothStep_opposite_lt ht)))
    (sub_ne_zero.mpr hgap.symm)
  apply hn
  nlinarith [hy]
lemma roundedReturnCurve_regular_of_ne {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hb : b ≠ 0) (hgap : f a ≠ g a) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ,Base) (roundedReturnCurve f g a b) t) := by
  by_cases ht : t = 0
  · subst t
    apply plane_curve_regular_of_hasDerivAt
      (roundedReturnCurve_hasDerivAt_zero (hf.differentiable (by simp) a) (hg.differentiable (by simp) a))
      (i := 1)
    exact sub_ne_zero.mpr hgap.symm
  · have hx : HasDerivAt (fun u : ℝ => a+b*u^2) (2*b*t) t :=
      ((((hasDerivAt_id t).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
    have hC := (roundedReturnCurve_smooth hf hg a b).differentiable (by simp) t
    have hc0 := hasDerivAt_pi.mp hC.hasDerivAt 0
    have hcoord : deriv (roundedReturnCurve f g a b) t 0 = 2*b*t := hc0.unique hx
    apply plane_curve_regular_of_hasDerivAt hC.hasDerivAt (i := 0)
    rw [hcoord]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb) ht
lemma roundedReturnCurve_injective_of_ne {f g : ℝ → ℝ} {a b T : ℝ}
    (hb : b ≠ 0) (hgap : ∀ t ∈ Icc (-T) T, f (a+b*t^2) ≠ g (a+b*t^2)) :
    (Icc (-T) T).InjOn (roundedReturnCurve f g a b) := by
  intro s hs t ht he
  have hx := congrFun he 0
  change a+b*s^2 = a+b*t^2 at hx
  have hsq : s^2 = t^2 := by
    apply mul_left_cancel₀ hb
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · exact heq
  rcases lt_trichotomy 0 t with hp | hz | hn
  · exact False.elim (roundedReturnCurve_opposite_ne_of_ne hp (hgap _ ht) (heq ▸ he))
  · simpa only [← hz,neg_zero] using heq
  · have hps : 0 < s := by linarith
    apply False.elim
    apply roundedReturnCurve_opposite_ne_of_ne hps (hgap _ hs)
    have hts : t = -s := by linarith
    simpa only [hts] using he.symm
theorem rounded_return_arc_of_ne {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hb : b ≠ 0)
    (hgap : ∀ t ∈ Icc (-2:ℝ) 2, f (a+b*t^2) ≠ g (a+b*t^2)) :
    ∃ P : SmoothCompactArc 𝓘(ℝ,Base) Base,
      P.start = -2 ∧ P.finish = 2 ∧ P.curve = roundedReturnCurve f g a b ∧
      P.curve =ᶠ[𝓝 P.start] (fun t => ![a+b*t^2,f (a+b*t^2)]) ∧
      P.curve =ᶠ[𝓝 P.finish] (fun t => ![a+b*t^2,g (a+b*t^2)]) := by
  have hgap0 : f a ≠ g a := by simpa using hgap 0 (by norm_num)
  let P : SmoothCompactArc 𝓘(ℝ,Base) Base :=
    ⟨roundedReturnCurve f g a b,-2,2,by norm_num,univ,isOpen_univ,subset_univ _,
      (roundedReturnCurve_smooth hf hg a b).contMDiff.contMDiffOn,
      fun t _ => roundedReturnCurve_regular_of_ne hf hg hb hgap0 t,
      roundedReturnCurve_injective_of_ne hb hgap⟩
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · filter_upwards [eventually_lt_nhds (show (-2:ℝ) < -1 by norm_num)] with t ht
    exact roundedReturnCurve_left ht.le
  · filter_upwards [eventually_gt_nhds (show (1:ℝ) < 2 by norm_num)] with t ht
    exact roundedReturnCurve_right ht.le
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ}
namespace RegularPathCornerChart
theorem returning_corner_arc (C : RegularPathCornerChart γ t)
    (hi : Function.Injective γ)
    (hl : StrictAnti C.leftParameter) (hr : StrictMono C.rightParameter)
    {O : Set M} (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ (P : SmoothCompactArc planeModel M) (a b l r : ℝ),
      P.start = -2 ∧ P.finish = 2 ∧ 0 < b ∧
      C.lower < l ∧ l < t ∧ t < r ∧ r < C.upper ∧
      P.curve P.start = γ.extend l ∧ P.curve P.finish = γ.extend r ∧
      MapsTo P.curve (Icc P.start P.finish) O ∧
      (∀ s ∈ Icc P.start P.finish,
        P.curve s ∈ C.chart.source ∧ C.chart (P.curve s) =
          roundedReturnCurve C.leftGraph C.rightGraph a b s) ∧
      P.curve =ᶠ[𝓝 P.start]
        (fun s => γ.extend (C.leftParameter.symm (a+b*s^2))) ∧
      P.curve =ᶠ[𝓝 P.finish]
        (fun s => γ.extend (C.rightParameter.symm (a+b*s^2))) := by
  let V := C.chart.target ∩ C.chart.symm ⁻¹' O
  have hV : IsOpen V := C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hO
  have htS := (C.left_chart t ⟨C.lower_lt.le,le_rfl⟩).1
  have htV : C.chart (γ.extend t) ∈ V :=
    ⟨C.chart.map_source htS,by simpa only [mem_preimage,C.chart.left_inv htS] using htO⟩
  obtain ⟨a,b,hb,ha,htraces,hblend⟩ := C.returning_corner_parameters hl hr hV htV
  have hx : ∀ s ∈ Icc (-2:ℝ) 2, a+b*s^2 ∈ Icc a (a+4*b) := by
    intro s hs
    have h := roundedReturnCurve_coordinate_bound (f := C.leftGraph) (g := C.rightGraph) (a := a) hb.le hs
    change a ≤ a+b*s^2 ∧ a+b*s^2 ≤ a+b*(2:ℝ)^2 at h
    exact ⟨h.1,by nlinarith [h.2]⟩
  have hgap : ∀ s ∈ Icc (-2:ℝ) 2,
      C.leftGraph (a+b*s^2) ≠ C.rightGraph (a+b*s^2) := by
    intro s hs
    obtain ⟨hL,hR⟩ := htraces _ (hx s hs)
    exact C.graphs_ne_on_overlap hi
      (image_mono Ioo_subset_Ico_self hL) (image_mono Ioo_subset_Ioc_self hR)
  obtain ⟨Q,hQs,hQf,hQc,hQL,hQR⟩ := rounded_return_arc_of_ne C.left_smooth C.right_smooth hb.ne' hgap
  have hQV : MapsTo Q.curve (Icc Q.start Q.finish) V := by
    intro s hs
    rw [hQc,roundedReturnCurve_eq_blend]
    apply hblend _ (hx s (by simpa only [hQs,hQf] using hs))
    exact centeredSmoothStep_bounds s
  obtain ⟨P,hPs,hPf,hPc,hcoord⟩ := smooth_arc_chart_transport Q C.chart
    C.chart_smooth C.inverse_smooth (fun s hs => (hQV hs).1)
  have hPs' : P.start = -2 := hPs.trans hQs
  have hPf' : P.finish = 2 := hPf.trans hQf
  obtain ⟨l,hlt,hel⟩ := (htraces (a+4*b) (right_mem_Icc.mpr (by linarith))).1
  obtain ⟨r,hrt,her⟩ := (htraces (a+4*b) (right_mem_Icc.mpr (by linarith))).2
  have hLn : ∀ᶠ s in 𝓝 P.start,
      a+b*s^2 ∈ C.leftParameter '' Ioo C.lower t := by
    have he : a+b*P.start^2 = a+4*b := by rw [hPs']; ring
    apply (show Continuous (fun s : ℝ => a+b*s^2) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.leftParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨l,hlt,hel⟩
  have hRn : ∀ᶠ s in 𝓝 P.finish,
      a+b*s^2 ∈ C.rightParameter '' Ioo t C.upper := by
    have he : a+b*P.finish^2 = a+4*b := by rw [hPf']; ring
    apply (show Continuous (fun s : ℝ => a+b*s^2) by fun_prop).continuousAt.preimage_mem_nhds
    rw [he]
    exact (C.rightParameter.isOpenMap _ isOpen_Ioo).mem_nhds ⟨r,hrt,her⟩
  have hPL : P.curve =ᶠ[𝓝 P.start]
      (fun s => γ.extend (C.leftParameter.symm (a+b*s^2))) := by
    have hQL' : Q.curve =ᶠ[𝓝 P.start] (fun s => ![a+b*s^2,C.leftGraph (a+b*s^2)]) := by
      simpa only [hPs] using hQL
    filter_upwards [hQL',hLn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s) = _
    rw [hs]
    exact (C.left_graph_realized (image_mono Ioo_subset_Icc_self hxs)).2
  have hPR : P.curve =ᶠ[𝓝 P.finish]
      (fun s => γ.extend (C.rightParameter.symm (a+b*s^2))) := by
    have hQR' : Q.curve =ᶠ[𝓝 P.finish] (fun s => ![a+b*s^2,C.rightGraph (a+b*s^2)]) := by
      simpa only [hPf] using hQR
    filter_upwards [hQR',hRn] with s hs hxs
    rw [hPc]
    change C.chart.symm (Q.curve s) = _
    rw [hs]
    exact (C.right_graph_realized (image_mono Ioo_subset_Icc_self hxs)).2
  refine ⟨P,a,b,l,r,hPs',hPf',hb,hlt.1,hlt.2,hrt.1,hrt.2,?_,?_,?_,?_,hPL,hPR⟩
  · have he : a+b*P.start^2 = a+4*b := by rw [hPs']; ring
    rw [hPL.eq_of_nhds,he,← hel,C.leftParameter.symm_apply_apply]
  · have he : a+b*P.finish^2 = a+4*b := by rw [hPf']; ring
    rw [hPR.eq_of_nhds,he,← her,C.rightParameter.symm_apply_apply]
  · intro s hs
    have hsQ : s ∈ Icc Q.start Q.finish := by simpa only [hPs,hPf] using hs
    rw [hPc]
    exact (hQV hsQ).2
  · intro s hs
    have hc := hcoord s (P.interval_subset hs)
    rw [hQc] at hc
    exact hc
end RegularPathCornerChart
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ}
namespace RegularPathCornerChart
theorem returning_arc_local_separation (C : RegularPathCornerChart γ t)
    (P : SmoothCompactArc planeModel M)
    (hl : StrictAnti C.leftParameter) (hr : StrictMono C.rightParameter)
    {a b l r : ℝ} (hb : 0 < b) (hlt : l < t) (htr : t < r)
    (hPs : P.start = -2) (hPf : P.finish = 2)
    (hleft : C.leftParameter l = a+4*b) (hright : C.rightParameter r = a+4*b)
    (hcoord : ∀ s ∈ Icc P.start P.finish,
      C.chart (P.curve s) 0 = a+b*s^2) :
    ∀ s ∈ Icc P.start P.finish, ∀ u ∈ Ico C.lower l ∪ Ioc r C.upper,
      P.curve s ≠ γ.extend u := by
  intro s hs u hu he
  have hxy : C.chart (γ.extend u) 0 = a+b*s^2 := by rw [← he]; exact hcoord s hs
  have hs' : s ∈ Icc (-2:ℝ) 2 := by simpa only [hPs,hPf] using hs
  have hsq : s^2 ≤ 4 := by nlinarith [sq_nonneg (s+2),sq_nonneg (s-2),mul_nonneg (by linarith [hs'.1] : 0 ≤ s+2) (by linarith [hs'.2] : 0 ≤ 2-s)]
  have hxbound : a+b*s^2 ≤ a+4*b := by nlinarith
  rcases hu with hu | hu
  · have hC := congrFun (C.left_chart u ⟨hu.1,hu.2.le.trans hlt.le⟩).2 0
    change C.chart (γ.extend u) 0 = C.leftParameter u at hC
    have hm := hl hu.2
    rw [hleft,← hC,hxy] at hm
    exact (not_lt_of_ge hxbound) hm
  · have hC := congrFun (C.right_chart u ⟨htr.le.trans hu.1.le,hu.2⟩).2 0
    change C.chart (γ.extend u) 0 = C.rightParameter u at hC
    have hm := hr hu.1
    rw [hright,← hC,hxy] at hm
    exact (not_lt_of_ge hxbound) hm
theorem advancing_arc_local_separation (C : RegularPathCornerChart γ t)
    (P : SmoothCompactArc planeModel M)
    (hl : StrictMono C.leftParameter) (hr : StrictMono C.rightParameter)
    {a b l r : ℝ} (hb : 0 < b) (hlt : l < t) (htr : t < r)
    (hPs : P.start = -2) (hPf : P.finish = 2)
    (hleft : C.leftParameter l = a-2*b) (hright : C.rightParameter r = a+2*b)
    (hcoord : ∀ s ∈ Icc P.start P.finish,
      C.chart (P.curve s) 0 = a+b*s) :
    ∀ s ∈ Icc P.start P.finish, ∀ u ∈ Ico C.lower l ∪ Ioc r C.upper,
      P.curve s ≠ γ.extend u := by
  intro s hs u hu he
  have hxy : C.chart (γ.extend u) 0 = a+b*s := by rw [← he]; exact hcoord s hs
  have hs' : s ∈ Icc (-2:ℝ) 2 := by simpa only [hPs,hPf] using hs
  have hxlo : a-2*b ≤ a+b*s := by nlinarith [hs'.1]
  have hxhi : a+b*s ≤ a+2*b := by nlinarith [hs'.2]
  rcases hu with hu | hu
  · have hC := congrFun (C.left_chart u ⟨hu.1,hu.2.le.trans hlt.le⟩).2 0
    change C.chart (γ.extend u) 0 = C.leftParameter u at hC
    have hm := hl hu.2
    rw [hleft,← hC,hxy] at hm
    exact (not_lt_of_ge hxlo) hm
  · have hC := congrFun (C.right_chart u ⟨htr.le.trans hu.1.le,hu.2⟩).2 0
    change C.chart (γ.extend u) 0 = C.rightParameter u at hC
    have hm := hr hu.1
    rw [hright,← hC,hxy] at hm
    exact (not_lt_of_ge hxhi) hm
end RegularPathCornerChart
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ}
namespace RegularPathCornerChart
public def reflect (C : RegularPathCornerChart γ t) : RegularPathCornerChart γ t := by
  let e : Base ≃L[ℝ] Base := ContinuousLinearEquiv.neg ℝ
  let q := C.chart.trans e.toHomeomorph.toOpenPartialHomeomorph
  let l := C.leftParameter.trans (Homeomorph.neg ℝ)
  let r := C.rightParameter.trans (Homeomorph.neg ℝ)
  have hql : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ q q.source :=
    e.contDiff.contMDiff.comp_contMDiffOn (C.chart_smooth.mono inter_subset_left)
  have hqr : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ q.symm q.target :=
    C.inverse_smooth.comp e.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx.2)
  have hlf : ContDiff ℝ ∞ l := contDiff_neg.comp C.left_parameter_smooth
  have hrf : ContDiff ℝ ∞ r := contDiff_neg.comp C.right_parameter_smooth
  have hli : ContDiff ℝ ∞ l.symm := C.left_inverse_smooth.comp contDiff_neg
  have hri : ContDiff ℝ ∞ r.symm := C.right_inverse_smooth.comp contDiff_neg
  have hlm : StrictMono l ∨ StrictAnti l := by
    rcases C.left_monotone with h | h
    · exact Or.inr (fun _ _ hxy => neg_lt_neg (h hxy))
    · exact Or.inl (fun _ _ hxy => neg_lt_neg (h hxy))
  have hrm : StrictMono r ∨ StrictAnti r := by
    rcases C.right_monotone with h | h
    · exact Or.inr (fun _ _ hxy => neg_lt_neg (h hxy))
    · exact Or.inl (fun _ _ hxy => neg_lt_neg (h hxy))
  refine ⟨q,hql,hqr,(fun x => -C.leftGraph (-x)),(fun x => -C.rightGraph (-x)),
    (C.left_smooth.comp contDiff_neg).neg,(C.right_smooth.comp contDiff_neg).neg,
    l,r,hlf,hrf,hli,hri,hlm,hrm,C.lower,C.upper,C.lower_pos,C.lower_lt,C.lt_upper,C.upper_lt_one,
    ?_,?_,?_⟩
  · intro u hu
    have h := C.left_chart u hu
    refine ⟨⟨h.1,mem_univ _⟩,?_⟩
    change -C.chart (γ.extend u) = ![-C.leftParameter u,-C.leftGraph (- -C.leftParameter u)]
    rw [h.2]
    ext i
    fin_cases i <;> simp
  · intro u hu
    have h := C.right_chart u hu
    refine ⟨⟨h.1,mem_univ _⟩,?_⟩
    change -C.chart (γ.extend u) = ![-C.rightParameter u,-C.rightGraph (- -C.rightParameter u)]
    rw [h.2]
    ext i
    fin_cases i <;> simp
  · change -C.leftParameter t = -C.rightParameter t
    rw [C.parameter_match]
@[simp] lemma reflect_leftParameter_apply (C : RegularPathCornerChart γ t) (u : ℝ) :
    C.reflect.leftParameter u = -C.leftParameter u := rfl
@[simp] lemma reflect_rightParameter_apply (C : RegularPathCornerChart γ t) (u : ℝ) :
    C.reflect.rightParameter u = -C.rightParameter u := rfl
@[simp] lemma reflect_lower (C : RegularPathCornerChart γ t) : C.reflect.lower = C.lower := rfl
@[simp] lemma reflect_upper (C : RegularPathCornerChart γ t) : C.reflect.upper = C.upper := rfl
lemma reflect_left_strictMono (C : RegularPathCornerChart γ t) (h : StrictAnti C.leftParameter) :
    StrictMono C.reflect.leftParameter := fun _ _ hxy => neg_lt_neg (h hxy)
lemma reflect_left_strictAnti (C : RegularPathCornerChart γ t) (h : StrictMono C.leftParameter) :
    StrictAnti C.reflect.leftParameter := fun _ _ hxy => neg_lt_neg (h hxy)
lemma reflect_right_strictMono (C : RegularPathCornerChart γ t) (h : StrictAnti C.rightParameter) :
    StrictMono C.reflect.rightParameter := fun _ _ hxy => neg_lt_neg (h hxy)
lemma reflect_right_strictAnti (C : RegularPathCornerChart γ t) (h : StrictMono C.rightParameter) :
    StrictAnti C.reflect.rightParameter := fun _ _ hxy => neg_lt_neg (h hxy)
end RegularPathCornerChart
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
lemma smooth_homeomorph_inverse_deriv_ne (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (x : ℝ) :
    deriv e.symm x ≠ 0 := by
  have hd := ((he.differentiable (by simp) (e.symm x)).hasDerivAt).comp x
    ((hei.differentiable (by simp) x).hasDerivAt)
  have hd' : HasDerivAt (fun x : ℝ => x)
      (deriv e (e.symm x)*deriv e.symm x) x := by simpa only [Function.comp_def,e.apply_symm_apply] using hd
  have hh := hd'.unique (hasDerivAt_id x)
  intro hz
  rw [hz,mul_zero] at hh
  norm_num at hh
lemma smooth_homeomorph_inverse_deriv_pos (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hm : StrictMono e) (x : ℝ) : 0 < deriv e.symm x := by
  have hmi : StrictMono e.symm := by
    intro x y hxy
    apply hm.lt_iff_lt.mp
    simpa only [e.apply_symm_apply] using hxy
  exact lt_of_le_of_ne hmi.monotone.deriv_nonneg
    (smooth_homeomorph_inverse_deriv_ne e he hei x).symm
lemma smooth_homeomorph_inverse_deriv_neg (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hm : StrictAnti e) (x : ℝ) : deriv e.symm x < 0 := by
  have hmi : StrictAnti e.symm := by
    intro x y hxy
    apply lt_of_not_ge
    intro hyx
    have h := hm.antitone hyx
    simp only [e.apply_symm_apply] at h
    exact (not_le_of_gt hxy) h
  exact lt_of_le_of_ne hmi.antitone.deriv_nonpos
    (smooth_homeomorph_inverse_deriv_ne e he hei x)
lemma returning_left_parameter_deriv_pos (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (hm : StrictAnti e)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < deriv (fun s : ℝ => e.symm (a+b*s^2)) (-2) := by
  have hx : HasDerivAt (fun s : ℝ => a+b*s^2) (2*b*(-2)) (-2) :=
    ((((hasDerivAt_id (-2:ℝ)).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
  have hd := ((hei.differentiable (by simp) (a+b*(-2:ℝ)^2)).hasDerivAt).comp (-2) hx
  have hdv := hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos_of_neg_of_neg (smooth_homeomorph_inverse_deriv_neg e he hei hm _) (by linarith)
lemma returning_right_parameter_deriv_pos (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (hm : StrictMono e)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < deriv (fun s : ℝ => e.symm (a+b*s^2)) 2 := by
  have hx : HasDerivAt (fun s : ℝ => a+b*s^2) (2*b*2) 2 :=
    ((((hasDerivAt_id (2:ℝ)).pow 2).const_mul b).const_add a).congr_deriv (by dsimp only [id_eq]; ring)
  have hd := ((hei.differentiable (by simp) (a+b*(2:ℝ)^2)).hasDerivAt).comp 2 hx
  have hdv := hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos (smooth_homeomorph_inverse_deriv_pos e he hei hm _) (by linarith)
lemma advancing_parameter_deriv_pos (e : ℝ ≃ₜ ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) (hm : StrictMono e)
    (a : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    0 < deriv (fun s : ℝ => e.symm (a+b*s)) t := by
  have hx : HasDerivAt (fun s : ℝ => a+b*s) b t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hd := ((hei.differentiable (by simp) (a+b*t)).hasDerivAt).comp t hx
  have hdv := hd.deriv
  dsimp only [Function.comp_def] at hdv
  rw [hdv]
  exact mul_pos (smooth_homeomorph_inverse_deriv_pos e he hei hm _) hb
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} (γ : Path p q) (t : ℝ) (O : Set M)
public structure LocalCornerBridge where
  arc : SmoothCompactArc planeModel M
  left : ℝ
  right : ℝ
  left_pos : 0 < left
  left_lt : left < t
  lt_right : t < right
  right_lt_one : right < 1
  leftParameter : ℝ → ℝ
  rightParameter : ℝ → ℝ
  left_smooth : ContDiff ℝ ∞ leftParameter
  right_smooth : ContDiff ℝ ∞ rightParameter
  left_value : leftParameter arc.start = left
  right_value : rightParameter arc.finish = right
  left_forward : 0 < deriv leftParameter arc.start
  right_forward : 0 < deriv rightParameter arc.finish
  left_germ : arc.curve =ᶠ[𝓝 arc.start] γ.extend ∘ leftParameter
  right_germ : arc.curve =ᶠ[𝓝 arc.finish] γ.extend ∘ rightParameter
  image_subset : MapsTo arc.curve (Icc arc.start arc.finish) O
variable {γ t O}
namespace RegularPathCornerChart
theorem returning_bridge (C : RegularPathCornerChart γ t) (hi : Function.Injective γ)
    (hl : StrictAnti C.leftParameter) (hr : StrictMono C.rightParameter)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) : Nonempty (LocalCornerBridge γ t O) := by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩ :=
    C.returning_corner_arc hi hl hr hO htO
  have hlx : C.leftParameter l = a+b*P.start^2 := by
    have H := (hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx : C.rightParameter r = a+b*P.finish^2 := by
    have H := (hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L : ℝ → ℝ := fun s => C.leftParameter.symm (a+b*s^2)
  let R : ℝ → ℝ := fun s => C.rightParameter.symm (a+b*s^2)
  have hLs : ContDiff ℝ ∞ L := C.left_inverse_smooth.comp (by fun_prop)
  have hRs : ContDiff ℝ ∞ R := C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩⟩
  · change C.leftParameter.symm (a+b*P.start^2) = l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish^2) = r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · rw [hPs]
    exact returning_left_parameter_deriv_pos C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb
  · rw [hPf]
    exact returning_right_parameter_deriv_pos C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb
theorem advancing_bridge (C : RegularPathCornerChart γ t)
    (hl : StrictMono C.leftParameter) (hr : StrictMono C.rightParameter)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) : Nonempty (LocalCornerBridge γ t O) := by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩ :=
    C.advancing_corner_arc hl hr hO htO
  have hlx : C.leftParameter l = a+b*P.start := by
    have H := (hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx : C.rightParameter r = a+b*P.finish := by
    have H := (hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L : ℝ → ℝ := fun s => C.leftParameter.symm (a+b*s)
  let R : ℝ → ℝ := fun s => C.rightParameter.symm (a+b*s)
  have hLs : ContDiff ℝ ∞ L := C.left_inverse_smooth.comp (by fun_prop)
  have hRs : ContDiff ℝ ∞ R := C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩⟩
  · change C.leftParameter.symm (a+b*P.start) = l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish) = r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · exact advancing_parameter_deriv_pos C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb P.start
  · exact advancing_parameter_deriv_pos C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb P.finish
end RegularPathCornerChart
variable [IsManifold planeModel ∞ M]
theorem local_corner_bridge (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    (ht : t ∈ Ioo (0:ℝ) 1) (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    Nonempty (LocalCornerBridge γ t O) := by
  obtain ⟨C⟩ := regular_path_corner_chart hγ hi ht
  rcases C.left_monotone with hl | hl <;> rcases C.right_monotone with hr | hr
  · exact C.advancing_bridge hl hr hO htO
  · exact C.reflect.returning_bridge hi (C.reflect_left_strictAnti hl)
      (C.reflect_right_strictMono hr) hO htO
  · exact C.returning_bridge hi hl hr hO htO
  · exact C.reflect.advancing_bridge (C.reflect_left_strictMono hl)
      (C.reflect_right_strictMono hr) hO htO
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ} {O : Set M}
namespace RegularPathCornerChart
theorem returning_bridge_local_separation (C : RegularPathCornerChart γ t) (hi : Function.Injective γ)
    (hl : StrictAnti C.leftParameter) (hr : StrictMono C.rightParameter)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ B : LocalCornerBridge γ t O, C.lower < B.left ∧ B.right < C.upper ∧
      ∀ s ∈ Icc B.arc.start B.arc.finish, ∀ u ∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s ≠ γ.extend u := by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩ :=
    C.returning_corner_arc hi hl hr hO htO
  have hlx : C.leftParameter l = a+b*P.start^2 := by
    have H := (hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx : C.rightParameter r = a+b*P.finish^2 := by
    have H := (hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L : ℝ → ℝ := fun s => C.leftParameter.symm (a+b*s^2)
  let R : ℝ → ℝ := fun s => C.rightParameter.symm (a+b*s^2)
  have hLs : ContDiff ℝ ∞ L := C.left_inverse_smooth.comp (by fun_prop)
  have hRs : ContDiff ℝ ∞ R := C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩,hLl,hrU,?_⟩
  · change C.leftParameter.symm (a+b*P.start^2) = l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish^2) = r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · rw [hPs]
    exact returning_left_parameter_deriv_pos C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb
  · rw [hPf]
    exact returning_right_parameter_deriv_pos C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb
  · apply C.returning_arc_local_separation P hl hr hb hlt htr hPs hPf
    · rw [hlx,hPs]
      ring
    · rw [hrx,hPf]
      ring
    · intro s hs
      exact congrFun (hPc s hs).2 0
theorem advancing_bridge_local_separation (C : RegularPathCornerChart γ t)
    (hl : StrictMono C.leftParameter) (hr : StrictMono C.rightParameter)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ B : LocalCornerBridge γ t O, C.lower < B.left ∧ B.right < C.upper ∧
      ∀ s ∈ Icc B.arc.start B.arc.finish, ∀ u ∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s ≠ γ.extend u := by
  obtain ⟨P,a,b,l,r,hPs,hPf,hb,hLl,hlt,htr,hrU,hPleft,hPright,hPO,hPc,hPL,hPR⟩ :=
    C.advancing_corner_arc hl hr hO htO
  have hlx : C.leftParameter l = a+b*P.start := by
    have H := (hPc P.start (left_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPleft,(C.left_chart l ⟨hLl.le,hlt.le⟩).2] at H
    exact congrFun H 0
  have hrx : C.rightParameter r = a+b*P.finish := by
    have H := (hPc P.finish (right_mem_Icc.mpr P.start_lt_finish.le)).2
    rw [hPright,(C.right_chart r ⟨htr.le,hrU.le⟩).2] at H
    exact congrFun H 0
  let L : ℝ → ℝ := fun s => C.leftParameter.symm (a+b*s)
  let R : ℝ → ℝ := fun s => C.rightParameter.symm (a+b*s)
  have hLs : ContDiff ℝ ∞ L := C.left_inverse_smooth.comp (by fun_prop)
  have hRs : ContDiff ℝ ∞ R := C.right_inverse_smooth.comp (by fun_prop)
  refine ⟨⟨P,l,r,C.lower_pos.trans hLl,hlt,htr,hrU.trans C.upper_lt_one,
    L,R,hLs,hRs,?_,?_,?_,?_,hPL,hPR,hPO⟩,hLl,hrU,?_⟩
  · change C.leftParameter.symm (a+b*P.start) = l
    rw [← hlx,C.leftParameter.symm_apply_apply]
  · change C.rightParameter.symm (a+b*P.finish) = r
    rw [← hrx,C.rightParameter.symm_apply_apply]
  · exact advancing_parameter_deriv_pos C.leftParameter C.left_parameter_smooth
      C.left_inverse_smooth hl a hb P.start
  · exact advancing_parameter_deriv_pos C.rightParameter C.right_parameter_smooth
      C.right_inverse_smooth hr a hb P.finish
  · apply C.advancing_arc_local_separation P hl hr hb hlt htr hPs hPf
    · rw [hlx,hPs]
      ring
    · rw [hrx,hPf]
      ring
    · intro s hs
      exact congrFun (hPc s hs).2 0
end RegularPathCornerChart
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ} {U O : Set M}
namespace LocalCornerBridge
public def mono (B : LocalCornerBridge γ t U) (hUO : U ⊆ O) : LocalCornerBridge γ t O where
  arc := B.arc
  left := B.left
  right := B.right
  left_pos := B.left_pos
  left_lt := B.left_lt
  lt_right := B.lt_right
  right_lt_one := B.right_lt_one
  leftParameter := B.leftParameter
  rightParameter := B.rightParameter
  left_smooth := B.left_smooth
  right_smooth := B.right_smooth
  left_value := B.left_value
  right_value := B.right_value
  left_forward := B.left_forward
  right_forward := B.right_forward
  left_germ := B.left_germ
  right_germ := B.right_germ
  image_subset := fun _ hs => hUO (B.image_subset hs)
end LocalCornerBridge
namespace RegularPathCornerChart
theorem bridge_local_separation (C : RegularPathCornerChart γ t) (hi : Function.Injective γ)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ B : LocalCornerBridge γ t O, C.lower < B.left ∧ B.right < C.upper ∧
      ∀ s ∈ Icc B.arc.start B.arc.finish, ∀ u ∈ Ico C.lower B.left ∪ Ioc B.right C.upper,
        B.arc.curve s ≠ γ.extend u := by
  rcases C.left_monotone with hl | hl <;> rcases C.right_monotone with hr | hr
  · exact C.advancing_bridge_local_separation hl hr hO htO
  · exact C.reflect.returning_bridge_local_separation hi (C.reflect_left_strictAnti hl)
      (C.reflect_right_strictMono hr) hO htO
  · exact C.returning_bridge_local_separation hi hl hr hO htO
  · exact C.reflect.advancing_bridge_local_separation (C.reflect_left_strictMono hl)
      (C.reflect_right_strictMono hr) hO htO
end RegularPathCornerChart
variable [IsManifold planeModel ∞ M] [T2Space M]
theorem separated_corner_bridge (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hO : IsOpen O) (htO : γ.extend t ∈ O) :
    ∃ B : LocalCornerBridge γ t O,
      ∀ s ∈ Icc B.arc.start B.arc.finish, ∀ u ∈ Ico (0:ℝ) B.left ∪ Ioc B.right 1,
        B.arc.curve s ≠ γ.extend u := by
  obtain ⟨C⟩ := regular_path_corner_chart hγ hi ht
  obtain ⟨V,hV,htV,hVO,hfar⟩ := embedded_path_corner_neighborhood γ hi C.lower_pos.le
    C.lower_lt C.lt_upper C.upper_lt_one.le hO htO
  obtain ⟨B,hleft,hright,hlocal⟩ := C.bridge_local_separation hi hV htV
  refine ⟨B.mono hVO,?_⟩
  intro s hs u hu he
  rcases hu with hu | hu
  · by_cases hl : C.lower ≤ u
    · exact hlocal s hs u (Or.inl ⟨hl,hu.2⟩) he
    · exact hfar u (Or.inl ⟨hu.1,(lt_of_not_ge hl).le⟩) (he ▸ B.image_subset hs)
  · by_cases hr : u ≤ C.upper
    · exact hlocal s hs u (Or.inr ⟨hu.1,hr⟩) he
    · exact hfar u (Or.inr ⟨(lt_of_not_ge hr).le,hu.2⟩) (he ▸ B.image_subset hs)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ} {O : Set M}
namespace LocalCornerBridge
public def leftPoint (B : LocalCornerBridge γ t O) : I :=
  ⟨B.left,B.left_pos.le,(B.left_lt.trans B.lt_right |>.trans B.right_lt_one).le⟩
public def rightPoint (B : LocalCornerBridge γ t O) : I :=
  ⟨B.right,(B.left_pos.trans B.left_lt |>.trans B.lt_right).le,B.right_lt_one.le⟩
lemma source_eq (B : LocalCornerBridge γ t O) : B.arc.curve B.arc.start = γ B.leftPoint := by
  have he := B.left_germ.eq_of_nhds
  dsimp only [Function.comp_apply] at he
  rw [B.left_value] at he
  exact he.trans (Path.extend_extends' γ B.leftPoint)
lemma target_eq (B : LocalCornerBridge γ t O) : B.arc.curve B.arc.finish = γ B.rightPoint := by
  have he := B.right_germ.eq_of_nhds
  dsimp only [Function.comp_apply] at he
  rw [B.right_value] at he
  exact he.trans (Path.extend_extends' γ B.rightPoint)
public def path (B : LocalCornerBridge γ t O) : Path (γ B.leftPoint) (γ B.rightPoint) :=
  B.arc.path.cast B.source_eq.symm B.target_eq.symm
lemma path_injective (B : LocalCornerBridge γ t O) : Function.Injective B.path :=
  B.arc.path_injective
lemma path_range (B : LocalCornerBridge γ t O) :
    range B.path = B.arc.curve '' Icc B.arc.start B.arc.finish := B.arc.path_range
public def initialPath (B : LocalCornerBridge γ t O) : Path p (γ B.leftPoint) :=
  (γ.subpath 0 B.leftPoint).cast γ.source.symm rfl
public def finalPath (B : LocalCornerBridge γ t O) : Path (γ B.rightPoint) q :=
  (γ.subpath B.rightPoint 1).cast rfl γ.target.symm
public def replacement (B : LocalCornerBridge γ t O) : Path p q :=
  (B.initialPath.trans B.path).trans B.finalPath
lemma initialPath_range (B : LocalCornerBridge γ t O) :
    range B.initialPath = γ.extend '' Icc (0:ℝ) B.left := by
  change range (γ.subpath 0 B.leftPoint) = _
  rw [Path.range_subpath,uIcc_of_le (show (0:I) ≤ B.leftPoint from bot_le)]
  apply Subset.antisymm
  · rintro x ⟨u,hu,rfl⟩
    have hu' : (u:ℝ) ∈ Icc (0:ℝ) B.left := ⟨hu.1,hu.2⟩
    exact ⟨u,hu',Path.extend_extends' γ u⟩
  · rintro x ⟨u,hu,rfl⟩
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans B.leftPoint.property.2⟩
    exact ⟨⟨u,huI⟩,⟨hu.1,hu.2⟩,Path.extend_apply γ huI |>.symm⟩
lemma finalPath_range (B : LocalCornerBridge γ t O) :
    range B.finalPath = γ.extend '' Icc B.right (1:ℝ) := by
  change range (γ.subpath B.rightPoint 1) = _
  rw [Path.range_subpath,uIcc_of_le (show B.rightPoint ≤ (1:I) from le_top)]
  apply Subset.antisymm
  · rintro x ⟨u,hu,rfl⟩
    have hu' : (u:ℝ) ∈ Icc B.right (1:ℝ) := ⟨hu.1,hu.2⟩
    exact ⟨u,hu',Path.extend_extends' γ u⟩
  · rintro x ⟨u,hu,rfl⟩
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨B.rightPoint.property.1.trans hu.1,hu.2⟩
    exact ⟨⟨u,huI⟩,⟨hu.1,hu.2⟩,Path.extend_apply γ huI |>.symm⟩
lemma replacement_range (B : LocalCornerBridge γ t O) :
    range B.replacement = (γ.extend '' Icc (0:ℝ) B.left ∪
      B.arc.curve '' Icc B.arc.start B.arc.finish) ∪ γ.extend '' Icc B.right (1:ℝ) := by
  change range ((B.initialPath.trans B.path).trans B.finalPath) = _
  rw [Path.trans_range,Path.trans_range,B.initialPath_range,B.path_range,B.finalPath_range]
lemma replacement_finite_regular (B : LocalCornerBridge γ t O)
    (hγ : FiniteRegularPath planeModel γ) : FiniteRegularPath planeModel B.replacement := by
  exact (((hγ.subpath 0 B.leftPoint).cast γ.source.symm rfl).trans
    ((FiniteRegularPath.arc B.arc).cast B.source_eq.symm B.target_eq.symm)).trans
      ((hγ.subpath B.rightPoint 1).cast rfl γ.target.symm)
end LocalCornerBridge
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {t : ℝ} {O : Set M}
namespace LocalCornerBridge
theorem replacement_injective (B : LocalCornerBridge γ t O) (hi : Function.Injective γ)
    (hsep : ∀ s ∈ Icc B.arc.start B.arc.finish, ∀ u ∈ Ico (0:ℝ) B.left ∪ Ioc B.right 1,
      B.arc.curve s ≠ γ.extend u) : Function.Injective B.replacement := by
  have hpi : Function.Injective B.initialPath :=
    injective_subpath γ hi (by intro he; have := congrArg (fun x : I => (x:ℝ)) he; exact B.left_pos.ne' this.symm)
  have hsi : Function.Injective B.finalPath :=
    injective_subpath γ hi (by intro he; have := congrArg (fun x : I => (x:ℝ)) he; exact B.right_lt_one.ne this)
  have hleft : range B.initialPath ∩ range B.path ⊆ {γ B.leftPoint} := by
    rintro z ⟨hz,hz'⟩
    rw [B.initialPath_range] at hz
    rw [B.path_range] at hz'
    obtain ⟨u,hu,rfl⟩ := hz
    obtain ⟨s,hs,he⟩ := hz'
    have hu' : u = B.left := by
      apply le_antisymm hu.2
      apply le_of_not_gt
      intro hult
      exact hsep s hs u (Or.inl ⟨hu.1,hult⟩) he
    subst u
    exact mem_singleton_iff.mpr (Path.extend_apply γ B.leftPoint.property)
  have hjoin : Function.Injective (B.initialPath.trans B.path) :=
    path_trans_injective_of_range B.initialPath B.path hpi B.path_injective hleft
  have hright : range (B.initialPath.trans B.path) ∩ range B.finalPath ⊆ {γ B.rightPoint} := by
    rintro z ⟨hz,hz'⟩
    rw [Path.trans_range,B.initialPath_range,B.path_range] at hz
    rw [B.finalPath_range] at hz'
    obtain ⟨u,hu,rfl⟩ := hz'
    rcases hz with hz | hz
    · obtain ⟨v,hv,hve⟩ := hz
      have hv01 : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans B.leftPoint.property.2⟩
      have hu01 : u ∈ Icc (0:ℝ) 1 := ⟨B.rightPoint.property.1.trans hu.1,hu.2⟩
      have h := embeddedPath_extend_injOn γ hi hv01 hu01 hve
      have hlr := B.left_lt.trans B.lt_right
      exfalso
      linarith [hv.2,hu.1]
    · obtain ⟨s,hs,he⟩ := hz
      have hu' : u = B.right := by
        apply le_antisymm _ hu.1
        apply le_of_not_gt
        intro hru
        exact hsep s hs u (Or.inr ⟨hru,hu.2⟩) he
      subst u
      exact mem_singleton_iff.mpr (Path.extend_apply γ B.rightPoint.property)
  exact path_trans_injective_of_range (B.initialPath.trans B.path) B.finalPath hjoin hsi hright
end LocalCornerBridge
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} (γ : Path p q) {T : ι → ℝ} {O : Set M}
public def resolvedPrefixImage (B : ∀ i, LocalCornerBridge γ (T i) O) (J : Set ι) (a : ℝ) : Set M :=
  γ.extend '' Icc 0 a ∪ ⋃ i ∈ J, (B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish
variable {γ}
lemma resolvedPrefixImage_mono (B : ∀ i, LocalCornerBridge γ (T i) O)
    {J K : Set ι} (hJK : J ⊆ K) {a b : ℝ} (hab : a ≤ b) :
    resolvedPrefixImage γ B J a ⊆ resolvedPrefixImage γ B K b := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl (image_mono (Icc_subset_Icc_right hab) hx)
  · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hJK hi,hx⟩)
lemma resolvedPrefixImage_avoids_future (B : ∀ i, LocalCornerBridge γ (T i) O)
    (hi : Function.Injective γ) {J : Set ι} {a : ℝ} (ha : a ≤ 1)
    (hJ : ∀ i ∈ J, (B i).right ≤ a)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u) :
    ∀ x ∈ resolvedPrefixImage γ B J a, ∀ u ∈ Ioc a 1, x ≠ γ.extend u := by
  intro x hx u hu he
  rcases hx with hx | hx
  · obtain ⟨v,hv,hvx⟩ := hx
    have h := embeddedPath_extend_injOn γ hi ⟨hv.1,hv.2.trans ha⟩
      ⟨hv.1.trans (hv.2.trans hu.1.le),hu.2⟩ (hvx.trans he)
    exact (not_le_of_gt hu.1) (h ▸ hv.2)
  · obtain ⟨i,hiJ,s,hs,hsx⟩ := mem_iUnion₂.mp hx
    exact hsep i s hs u (Or.inr ⟨(hJ i hiJ).trans_lt hu.1,hu.2⟩) (hsx.trans he)
lemma resolvedPrefixImage_avoids_bridge (B : ∀ i, LocalCornerBridge γ (T i) O)
    {J : Set ι} {k : ι} (hk : k ∉ J)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (hdis : Pairwise (fun i j => Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish))) :
    ∀ x ∈ resolvedPrefixImage γ B J (B k).left,
      ∀ t ∈ Ioc (B k).arc.start (B k).arc.finish, x ≠ (B k).arc.curve t := by
  intro x hx t ht he
  rcases hx with hx | hx
  · obtain ⟨u,hu,hux⟩ := hx
    by_cases hul : u < (B k).left
    · exact hsep k t ⟨ht.1.le,ht.2⟩ u (Or.inl ⟨hu.1,hul⟩) (hux.trans he).symm
    · have hul' : u = (B k).left := le_antisymm hu.2 (le_of_not_gt hul)
      subst u
      have hstart : (B k).arc.curve (B k).arc.start = γ.extend (B k).left :=
        (B k).left_germ.eq_of_nhds.trans (by rw [Function.comp_apply,(B k).left_value])
      have het : (B k).arc.start = t := (B k).arc.injective
        (left_mem_Icc.mpr (B k).arc.start_lt_finish.le) ⟨ht.1.le,ht.2⟩
        (hstart.trans (hux.trans he))
      exact ht.1.ne het
  · obtain ⟨i,hiJ,s,hs,hsx⟩ := mem_iUnion₂.mp hx
    have hik : i ≠ k := fun he => hk (he ▸ hiJ)
    have hxI : x ∈ (B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish := ⟨s,hs,hsx⟩
    have hxK : x ∈ (B k).arc.curve '' Icc (B k).arc.start (B k).arc.finish :=
      ⟨t,⟨ht.1.le,ht.2⟩,he.symm⟩
    exact disjoint_left.mp (hdis hik) hxI hxK
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
 theorem join_shared_parameter_arcs (f : ℝ → M) (P Q : SmoothCompactArc planeModel M)
    (p q : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hdp : 0 < deriv p P.finish) (hdq : 0 < deriv q Q.start)
    (hpq : p P.finish = q Q.start)
    (hP : P.curve =ᶠ[𝓝 P.finish] f ∘ p)
    (hQ : Q.curve =ᶠ[𝓝 Q.start] f ∘ q)
    (hcross : ∀ s ∈ Icc P.start P.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.curve s ≠ Q.curve t) :
    ∃ (R : SmoothCompactArc planeModel M) (e : ℝ ≃ₜ ℝ),
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ StrictMono e ∧
      R.start = P.start ∧ R.finish = e.symm Q.finish ∧
      R.curve '' Icc R.start R.finish = P.curve '' Icc P.start P.finish ∪ Q.curve '' Icc Q.start Q.finish ∧
      R.curve R.start = P.curve P.start ∧ R.curve R.finish = Q.curve Q.finish ∧
      R.curve =ᶠ[𝓝 R.start] P.curve ∧ R.curve =ᶠ[𝓝 R.finish] Q.curve ∘ e := by
  obtain ⟨E,hEs,hEi,hEm,hEq⟩ := increasing_smooth_germ_diffeomorphism hq Q.start hdq
  let k : ℝ → ℝ := E.symm ∘ p
  have hks : ContDiff ℝ ∞ k := hEi.comp hp
  have hkvalue : k P.finish = Q.start := by
    change E.symm (p P.finish) = Q.start
    rw [hpq,← hEq.eq_of_nhds,E.symm_apply_apply]
  have hkpos : 0 < deriv k P.finish := by
    have hd := ((hEi.differentiable (by simp) (p P.finish)).hasDerivAt).comp P.finish
      ((hp.differentiable (by simp) P.finish).hasDerivAt)
    rw [hd.deriv]
    exact mul_pos (smooth_homeomorph_inverse_deriv_pos E hEs hEi hEm _) hdp
  have hkt : Tendsto k (𝓝 P.finish) (𝓝 Q.start) := by
    rw [← hkvalue]
    exact hks.continuous.continuousAt
  have hmatch : P.curve =ᶠ[𝓝 P.finish] Q.curve ∘ k := by
    filter_upwards [hP,hQ.comp_tendsto hkt,hEq.comp_tendsto hkt] with x hx hqx heqx
    dsimp only [Function.comp_apply] at heqx
    have heqp : q (k x) = p x := by
      rw [← heqx]
      exact E.apply_symm_apply (p x)
    change P.curve x = Q.curve (k x)
    dsimp only [Function.comp_apply] at hx hqx
    rw [hx,hqx,heqp]
  obtain ⟨R,e,hes,hei,hem,hea,hRs,hRf,hRc,hRi⟩ :=
    P.join Q isOpen_univ hks.contDiffOn (mem_univ _) hkpos hkvalue hmatch hcross
  have hcut : P.finish < R.finish := by
    rw [hRf]
    apply hem.lt_iff_lt.mp
    rw [e.apply_symm_apply,hea]
    exact Q.start_lt_finish
  have hleft : R.curve =ᶠ[𝓝 R.start] P.curve := by
    rw [hRc]
    exact joinedCurve_germ_left P.finish P.curve (Q.curve ∘ e) (hRs ▸ P.start_lt_finish)
  have hright : R.curve =ᶠ[𝓝 R.finish] Q.curve ∘ e := by
    rw [hRc]
    exact joinedCurve_germ_right P.finish P.curve (Q.curve ∘ e) hcut
  refine ⟨R,e,hes,hei,hem,hRs,hRf,hRi,?_,?_,hleft,hright⟩
  · exact hleft.eq_of_nhds.trans (congrArg P.curve hRs)
  · have heR : e R.finish = Q.finish := by rw [hRf,e.apply_symm_apply]
    exact hright.eq_of_nhds.trans (congrArg Q.curve heR)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
public structure SmoothArcTail (f : ℝ → M) (a : ℝ) where
  arc : SmoothCompactArc planeModel M
  parameter : ℝ → ℝ
  smooth : ContDiff ℝ ∞ parameter
  forward : 0 < deriv parameter arc.finish
  value : parameter arc.finish = a
  germ : arc.curve =ᶠ[𝓝 arc.finish] f ∘ parameter
namespace SmoothArcTail
variable {f : ℝ → M} {a b : ℝ}
theorem append (P : SmoothArcTail f a) (Q : SmoothCompactArc planeModel M)
    (l r : ℝ → ℝ) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hld : 0 < deriv l Q.start) (hrd : 0 < deriv r Q.finish)
    (hlv : l Q.start = a) (hrv : r Q.finish = b)
    (hlg : Q.curve =ᶠ[𝓝 Q.start] f ∘ l)
    (hrg : Q.curve =ᶠ[𝓝 Q.finish] f ∘ r)
    (hcross : ∀ s ∈ Icc P.arc.start P.arc.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.arc.curve s ≠ Q.curve t) :
    ∃ R : SmoothArcTail f b,
      R.arc.curve '' Icc R.arc.start R.arc.finish =
        P.arc.curve '' Icc P.arc.start P.arc.finish ∪ Q.curve '' Icc Q.start Q.finish ∧
      R.arc.curve R.arc.start = P.arc.curve P.arc.start ∧
      R.arc.curve =ᶠ[𝓝 R.arc.start] P.arc.curve := by
  obtain ⟨A,e,hes,hei,hem,hAs,hAf,hAi,hAleft,hAright,hAL,hAR⟩ :=
    join_shared_parameter_arcs f P.arc Q P.parameter l P.smooth hl P.forward hld
      (P.value.trans hlv.symm) P.germ hlg hcross
  have hev : e A.finish = Q.finish := by rw [hAf,e.apply_symm_apply]
  have het : Tendsto e (𝓝 A.finish) (𝓝 Q.finish) := by
    rw [← hev]
    exact e.continuous.continuousAt
  have hrval : (r ∘ e) A.finish = b := by
    dsimp only [Function.comp_apply]
    rw [hev,hrv]
  have hrgerm : A.curve =ᶠ[𝓝 A.finish] f ∘ (r ∘ e) :=
    hAR.trans (hrg.comp_tendsto het)
  have hre : 0 < deriv (r ∘ e) A.finish := by
    have hd := ((hr.differentiable (by simp) (e A.finish)).hasDerivAt).comp A.finish
      ((hes.differentiable (by simp) A.finish).hasDerivAt)
    rw [hd.deriv,hev]
    apply mul_pos hrd
    exact smooth_homeomorph_inverse_deriv_pos e.symm hei hes
      (by intro x y hxy; apply hem.lt_iff_lt.mp; simpa only [e.apply_symm_apply] using hxy) _
  let R : SmoothArcTail f b := ⟨A,r ∘ e,hr.comp hes,hre,hrval,hrgerm⟩
  exact ⟨R,hAi,hAleft,hAL⟩
end SmoothArcTail
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {T : ι → ℝ} {O : Set M}
 theorem append_resolved_bridge (B : ∀ i, LocalCornerBridge γ (T i) O)
    {J : Set ι} {k : ι} (hk : k ∉ J)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (hdis : Pairwise (fun i j => Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (P : SmoothArcTail γ.extend (B k).left)
    (hP : P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ resolvedPrefixImage γ B J (B k).left) :
    ∃ R : SmoothArcTail γ.extend (B k).right,
      R.arc.curve '' Icc R.arc.start R.arc.finish ⊆ resolvedPrefixImage γ B (insert k J) (B k).right ∧
      R.arc.curve R.arc.start = P.arc.curve P.arc.start := by
  have hcross : ∀ s ∈ Icc P.arc.start P.arc.finish,
      ∀ t ∈ Ioc (B k).arc.start (B k).arc.finish, P.arc.curve s ≠ (B k).arc.curve t := by
    intro s hs t ht
    exact resolvedPrefixImage_avoids_bridge B hk hsep hdis _
      (hP (mem_image_of_mem P.arc.curve hs)) t ht
  obtain ⟨R,hRi,hRs,_⟩ := P.append (B k).arc (B k).leftParameter (B k).rightParameter
    (B k).left_smooth (B k).right_smooth (B k).left_forward (B k).right_forward
    (B k).left_value (B k).right_value (B k).left_germ (B k).right_germ hcross
  refine ⟨R,?_,hRs⟩
  rw [hRi]
  apply union_subset
  · exact hP.trans (resolvedPrefixImage_mono B (subset_insert k J) ((B k).left_lt.trans (B k).lt_right).le)
  · intro x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨k,mem_insert k J,hx⟩)
theorem append_resolved_segment (B : ∀ i, LocalCornerBridge γ (T i) O)
    (hi : Function.Injective γ) {J : Set ι} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hJ : ∀ i ∈ J, (B i).right ≤ a)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (P : SmoothArcTail γ.extend a)
    (hP : P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ resolvedPrefixImage γ B J a)
    (Q : SmoothCompactArc planeModel M) (hQs : Q.start = a) (hQf : Q.finish = b)
    (hQc : Q.curve = γ.extend) :
    ∃ R : SmoothArcTail γ.extend b,
      R.arc.curve '' Icc R.arc.start R.arc.finish ⊆ resolvedPrefixImage γ B J b ∧
      R.arc.curve R.arc.start = P.arc.curve P.arc.start := by
  have hcross : ∀ s ∈ Icc P.arc.start P.arc.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.arc.curve s ≠ Q.curve t := by
    intro s hs t ht
    rw [hQs,hQf] at ht
    rw [hQc]
    exact resolvedPrefixImage_avoids_future B hi (hab.le.trans hb) hJ hsep _
      (hP (mem_image_of_mem P.arc.curve hs)) t ⟨ht.1,ht.2.trans hb⟩
  have hgL : Q.curve =ᶠ[𝓝 Q.start] γ.extend ∘ id := by rw [hQc]; rfl
  have hgR : Q.curve =ᶠ[𝓝 Q.finish] γ.extend ∘ id := by rw [hQc]; rfl
  obtain ⟨R,hRi,hRs,_⟩ := P.append Q id id contDiff_id contDiff_id
    (by simp) (by simp) hQs hQf hgL hgR hcross
  refine ⟨R,?_,hRs⟩
  rw [hRi]
  apply union_subset
  · exact hP.trans (resolvedPrefixImage_mono B (Subset.refl _) hab.le)
  · intro x hx
    rw [hQc,hQs,hQf] at hx
    exact Or.inl (image_mono (Icc_subset_Icc ha le_rfl) hx)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {x y : M} {γ : Path x y}
namespace RegularPathCover
theorem first_interval (P : RegularPathCover (J := J) γ) :
    ∃ (i : P.Index) (r : ℝ), 0 < r ∧ Icc 0 r ⊆ P.region i := by
  let _ := P.finite
  have hR : ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ i, u ∈ P.region i := by
    filter_upwards [(eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨hut.le,hu.le⟩⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hR.frequently
  have h0i : (0:ℝ) ∈ P.region i := (P.closed i).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨r,hri,hr⟩ := (hi.and_eventually self_mem_nhdsWithin).exists
  exact ⟨i,r,hr,(P.convex i).ordConnected.out h0i hri⟩
theorem last_interval (P : RegularPathCover (J := J) γ) :
    ∃ (i : P.Index) (l : ℝ), l < 1 ∧ Icc l 1 ⊆ P.region i := by
  let _ := P.finite
  have hL : ∀ᶠ u in 𝓝[<] (1:ℝ), ∃ i, u ∈ P.region i := by
    filter_upwards [(eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hut
    exact P.cover ⟨u,⟨hu.le,hut.le⟩⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hL.frequently
  have h1i : (1:ℝ) ∈ P.region i := (P.closed i).mem_of_frequently_of_tendsto hi
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨l,hli,hl⟩ := (hi.and_eventually self_mem_nhdsWithin).exists
  exact ⟨i,l,hl,(P.convex i).ordConnected.out hli h1i⟩
theorem first_regular_piece (P : RegularPathCover (J := J) γ)
    (hi : Function.Injective γ) :
    ∃ (A : SmoothCompactArc J M) (a b r : ℝ), 0 < r ∧ a ≠ 0 ∧
      ∀ u ∈ Icc 0 r, a*u+b ∈ A.domain ∧ γ.extend u = A.curve (a*u+b) := by
  obtain ⟨i,r,hr,hsub⟩ := P.first_interval
  refine ⟨P.arc i,P.slope i,P.offset i,r,hr,P.nonzero_slope_on_interval hi i hr hsub,?_⟩
  intro u hu
  have humem := hsub hu
  have hu01 := P.subset i humem
  refine ⟨(P.arc i).interval_subset (P.parameter i u humem),?_⟩
  rw [Path.extend_apply γ hu01]
  exact P.agree i ⟨u,hu01⟩ humem
theorem last_regular_piece (P : RegularPathCover (J := J) γ)
    (hi : Function.Injective γ) :
    ∃ (A : SmoothCompactArc J M) (a b l : ℝ), l < 1 ∧ a ≠ 0 ∧
      ∀ u ∈ Icc l 1, a*u+b ∈ A.domain ∧ γ.extend u = A.curve (a*u+b) := by
  obtain ⟨i,l,hl,hsub⟩ := P.last_interval
  refine ⟨P.arc i,P.slope i,P.offset i,l,hl,P.nonzero_slope_on_interval hi i hl hsub,?_⟩
  intro u hu
  have humem := hsub hu
  have hu01 := P.subset i humem
  refine ⟨(P.arc i).interval_subset (P.parameter i u humem),?_⟩
  rw [Path.extend_apply γ hu01]
  exact P.agree i ⟨u,hu01⟩ humem
end RegularPathCover
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q}
lemma affine_arc_smooth_regular (A : SmoothCompactArc planeModel M) {a b : ℝ} (ha : a ≠ 0) :
    ContMDiffOn 𝓘(ℝ) planeModel ∞ (fun u : ℝ => A.curve (a*u+b))
      ((fun u : ℝ => a*u+b) ⁻¹' A.domain) ∧
      ∀ u, a*u+b ∈ A.domain → Function.Injective
        (mfderiv 𝓘(ℝ) planeModel (fun v : ℝ => A.curve (a*v+b)) u) := by
  have hparam : ContDiff ℝ ∞ (fun u : ℝ => a*u+b) := by fun_prop
  refine ⟨A.smooth.comp hparam.contMDiff.contMDiffOn (fun _ hu => hu),?_⟩
  intro u hu
  change Function.Injective (mfderiv 𝓘(ℝ) planeModel (A.curve ∘ fun v : ℝ => a*v+b) u)
  rw [mfderiv_comp u ((A.smooth.contMDiffAt (A.domain_open.mem_nhds hu)).mdifferentiableAt (by simp))
    (hparam.contMDiff.mdifferentiable (by simp) u)]
  exact (A.regular _ hu).comp (affine_parameter_regular ha u)
theorem first_regular_arc (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (P : SmoothCompactArc planeModel M) (r : ℝ),
      0 < r ∧ r < η ∧ P.start = 0 ∧ P.finish = r ∧
      (∀ u ∈ Icc 0 r, P.curve u = γ.extend u) ∧ P.curve P.start = p ∧
      P.curve =ᶠ[𝓝 P.finish] γ.extend := by
  obtain ⟨A,a,b,r₀,hr₀,ha,hpiece⟩ := hγ.cover.some.first_regular_piece hi
  let r := min (r₀/2) (η/2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hη)
  have hrr₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hrη : r < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  let U := (fun u : ℝ => a*u+b) ⁻¹' A.domain
  have hU : IsOpen U := A.domain_open.preimage (by fun_prop)
  have hmatch : ∀ u ∈ Icc 0 r, A.curve (a*u+b) = γ.extend u :=
    fun u hu => (hpiece u ⟨hu.1,hu.2.trans hrr₀.le⟩).2.symm
  have hsub : Icc 0 r ⊆ U := fun u hu => (hpiece u ⟨hu.1,hu.2.trans hrr₀.le⟩).1
  have hd := affine_arc_smooth_regular A (b := b) ha
  have hinj : InjOn (fun u : ℝ => A.curve (a*u+b)) (Icc 0 r) := by
    intro u hu v hv he
    apply embeddedPath_extend_injOn γ hi ⟨hu.1,hu.2.trans (hrη.le.trans hη1)⟩
      ⟨hv.1,hv.2.trans (hrη.le.trans hη1)⟩
    rwa [← hmatch u hu,← hmatch v hv]
  let P : SmoothCompactArc planeModel M :=
    ⟨fun u => A.curve (a*u+b),0,r,hr,U,hU,hsub,hd.1,fun u hu => hd.2 u hu,hinj⟩
  refine ⟨P,r,hr,hrη,rfl,rfl,hmatch,?_,?_⟩
  · change A.curve (a*0+b) = p
    rw [hmatch 0 ⟨le_rfl,hr.le⟩]
    exact γ.extend_zero
  · filter_upwards [Ioo_mem_nhds hr hrr₀] with u hu
    exact (hpiece u ⟨hu.1.le,hu.2.le⟩).2.symm
theorem last_regular_arc (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (P : SmoothCompactArc planeModel M) (l : ℝ),
      1-η < l ∧ l < 1 ∧ P.start = l ∧ P.finish = 1 ∧
      (∀ u ∈ Icc l 1, P.curve u = γ.extend u) ∧ P.curve P.finish = q ∧
      P.curve =ᶠ[𝓝 P.start] γ.extend := by
  obtain ⟨A,a,b,l₀,hl₀,ha,hpiece⟩ := hγ.cover.some.last_regular_piece hi
  let d := min ((1-l₀)/2) (η/2)
  let l := 1-d
  have hdpos : 0 < d := lt_min (half_pos (sub_pos.mpr hl₀)) (half_pos hη)
  have hdl : d < 1-l₀ := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hl₀))
  have hdη : d < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hll₀ : l₀ < l := by dsimp only [l]; linarith
  have hl1 : l < 1 := by dsimp only [l]; linarith
  have hηl : 1-η < l := by dsimp only [l]; linarith
  have hl0 : 0 < l := lt_of_le_of_lt (sub_nonneg.mpr hη1) hηl
  let U := (fun u : ℝ => a*u+b) ⁻¹' A.domain
  have hU : IsOpen U := A.domain_open.preimage (by fun_prop)
  have hmatch : ∀ u ∈ Icc l 1, A.curve (a*u+b) = γ.extend u :=
    fun u hu => (hpiece u ⟨hll₀.le.trans hu.1,hu.2⟩).2.symm
  have hsub : Icc l 1 ⊆ U := fun u hu => (hpiece u ⟨hll₀.le.trans hu.1,hu.2⟩).1
  have hdata := affine_arc_smooth_regular A (b := b) ha
  have hinj : InjOn (fun u : ℝ => A.curve (a*u+b)) (Icc l 1) := by
    intro u hu v hv he
    apply embeddedPath_extend_injOn γ hi ⟨hl0.le.trans hu.1,hu.2⟩ ⟨hl0.le.trans hv.1,hv.2⟩
    rwa [← hmatch u hu,← hmatch v hv]
  let P : SmoothCompactArc planeModel M :=
    ⟨fun u => A.curve (a*u+b),l,1,hl1,U,hU,hsub,hdata.1,fun u hu => hdata.2 u hu,hinj⟩
  refine ⟨P,l,hηl,hl1,rfl,rfl,hmatch,?_,?_⟩
  · change A.curve (a*1+b) = q
    rw [hmatch 1 ⟨hl1.le,le_rfl⟩]
    exact γ.extend_one
  · filter_upwards [Ioo_mem_nhds hll₀ hl1] with u hu
    exact (hpiece u ⟨hu.1.le,hu.2.le⟩).2.symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {T : ι → ℝ} {O : Set M}
theorem finish_smooth_tail (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    (B : ∀ i, LocalCornerBridge γ (T i) O) {J : Set ι} {a A : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hAa : A < a) (hA : 0 ≤ A)
    (hJ : ∀ i ∈ J, (B i).right ≤ a)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (hreg : ∀ t ∈ Ioo A 1, ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t))
    (P : SmoothArcTail γ.extend a)
    (hPi : P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ resolvedPrefixImage γ B J a) :
    ∃ R : SmoothCompactArc planeModel M,
      R.curve R.start = P.arc.curve P.arc.start ∧ R.curve R.finish = q ∧
      R.curve '' Icc R.start R.finish ⊆ resolvedPrefixImage γ B J 1 := by
  obtain ⟨Q,l,hal,hl1,hQs,hQf,hQmatch,hQend,hQgerm⟩ :=
    last_regular_arc hγ hi (sub_pos.mpr ha1) (by linarith)
  have hal' : a < l := by linarith
  obtain ⟨S,hSs,hSf,hSc⟩ := original_regular_segment hi isOpen_Ioo
    (fun _ ht => ⟨hA.trans_lt ht.1,ht.2⟩) hreg hal'
    (fun u hu => ⟨hAa.trans_le hu.1,hu.2.trans_lt hl1⟩)
  obtain ⟨P',hP'i,hP's⟩ := append_resolved_segment B hi ha.le hal' hl1.le hJ hsep P hPi S hSs hSf hSc
  have hJ' : ∀ i ∈ J, (B i).right ≤ l := fun i hiJ => (hJ i hiJ).trans hal'.le
  have hcross : ∀ s ∈ Icc P'.arc.start P'.arc.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P'.arc.curve s ≠ Q.curve t := by
    intro s hs t ht
    have ht' : t ∈ Ioc l 1 := by simpa only [hQs,hQf] using ht
    rw [hQmatch t ⟨ht'.1.le,ht'.2⟩]
    exact resolvedPrefixImage_avoids_future B hi hl1.le hJ' hsep _
      (hP'i (mem_image_of_mem P'.arc.curve hs)) t ht'
  have hidg : Q.curve =ᶠ[𝓝 Q.start] γ.extend ∘ id := hQgerm
  obtain ⟨R,e,hes,hei,hem,hRs,hRf,hRi,hRstart,hRend,_,_⟩ :=
    join_shared_parameter_arcs γ.extend P'.arc Q P'.parameter id P'.smooth contDiff_id
      P'.forward (by simp) (P'.value.trans hQs.symm) P'.germ hidg hcross
  refine ⟨R,hRstart.trans hP's,hRend.trans hQend,?_⟩
  rw [hRi]
  apply union_subset
  · exact hP'i.trans (resolvedPrefixImage_mono B (Subset.refl _) hl1.le)
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := hx
    have hu' : u ∈ Icc l 1 := by simpa only [hQs,hQf] using hu
    rw [hQmatch u hu']
    exact Or.inl ⟨u,⟨ha.le.trans (hal'.le.trans hu'.1),hu'.2⟩,rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q}
theorem initial_smooth_tail (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (r : ℝ) (P : SmoothArcTail γ.extend r), 0 < r ∧ r < η ∧
      P.arc.curve P.arc.start = p ∧
      P.arc.curve '' Icc P.arc.start P.arc.finish = γ.extend '' Icc 0 r := by
  obtain ⟨A,r,hr,hrη,hAs,hAf,hmatch,hsource,hgerm⟩ := first_regular_arc hγ hi hη hη1
  have hf : 0 < deriv (id : ℝ → ℝ) A.finish := by simp
  let P : SmoothArcTail γ.extend r := ⟨A,id,contDiff_id,hf,hAf,hgerm⟩
  refine ⟨r,P,hr,hrη,hsource,?_⟩
  change A.curve '' Icc A.start A.finish = _
  rw [hAs,hAf]
  exact Set.EqOn.image_eq (fun u hu => hmatch u hu)
theorem initial_smooth_tail_until (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) {d D : ℝ} (hd : 0 < d) (hdD : d < D) (hD : D ≤ 1)
    (hreg : ∀ t ∈ Ioo (0:ℝ) D, ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t)) :
    ∃ P : SmoothArcTail γ.extend d, P.arc.curve P.arc.start = p ∧
      P.arc.curve '' Icc P.arc.start P.arc.finish = γ.extend '' Icc 0 d := by
  obtain ⟨r,P,hr,hrd,hPsource,hPimage⟩ := initial_smooth_tail hγ hi hd (hdD.le.trans hD)
  obtain ⟨Q,hQs,hQf,hQc⟩ := original_regular_segment hi isOpen_Ioo
    (fun _ ht => ⟨ht.1,ht.2.trans_le hD⟩) hreg hrd
    (fun u hu => ⟨hr.trans_le hu.1,hu.2.trans_lt hdD⟩)
  have hcross : ∀ s ∈ Icc P.arc.start P.arc.finish, ∀ t ∈ Ioc Q.start Q.finish,
      P.arc.curve s ≠ Q.curve t := by
    intro s hs t ht he
    obtain ⟨u,hu,huP⟩ := hPimage.subset (mem_image_of_mem P.arc.curve hs)
    rw [hQs,hQf] at ht
    rw [hQc] at he
    have hue : u = t := embeddedPath_extend_injOn γ hi
      ⟨hu.1,hu.2.trans (hrd.le.trans (hdD.le.trans hD))⟩
      ⟨hr.le.trans ht.1.le,ht.2.trans (hdD.le.trans hD)⟩ (huP.trans he)
    exact (not_le_of_gt ht.1) (hue ▸ hu.2)
  have hleft : Q.curve =ᶠ[𝓝 Q.start] γ.extend ∘ id := by rw [hQc]; rfl
  have hright : Q.curve =ᶠ[𝓝 Q.finish] γ.extend ∘ id := by rw [hQc]; rfl
  obtain ⟨R,hRimage,hRsource,_⟩ := P.append Q id id contDiff_id contDiff_id
    (by simp) (by simp) hQs hQf hleft hright hcross
  refine ⟨R,hRsource.trans hPsource,?_⟩
  rw [hRimage,hPimage,hQc,hQs,hQf,← image_union,Icc_union_Icc_eq_Icc hr.le hrd.le]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
theorem finite_disjoint_open_neighborhoods (p : ι → X) (hi : Function.Injective p)
    (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (hpO : ∀ i, p i ∈ O i) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ p i ∈ U i ∧ U i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  classical
  have hpair : ∀ i j : ι, ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ p i ∈ U ∧ p j ∈ V ∧ (i ≠ j → Disjoint U V) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun h => False.elim (h hij)⟩
    · obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩ := t2_separation (fun he => hij (hi he))
      exact ⟨U,V,hU,hV,hpU,hpV,fun _ => hUV⟩
  choose U V hU hV hpU hpV hUV using hpair
  let W : ι → Set X := fun i => O i ∩ (⋂ j, U i j) ∩ (⋂ j, V j i)
  have hW : ∀ i, IsOpen (W i) ∧ p i ∈ W i ∧ W i ⊆ O i := by
    intro i
    refine ⟨((hO i).inter (isOpen_iInter_of_finite (hU i))).inter
      (isOpen_iInter_of_finite (fun j => hV j i)),?_,?_⟩
    · exact ⟨⟨hpO i,mem_iInter.mpr (hpU i)⟩,mem_iInter.mpr (fun j => hpV j i)⟩
    · exact fun _ hx => hx.1.1
  refine ⟨W,hW,?_⟩
  intro i j hij
  apply (hUV i j hij).mono
  · intro x hx
    exact mem_iInter.mp hx.1.2 j
  · intro x hx
    exact mem_iInter.mp hx.2 i
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [Finite ι]
variable {p q : M} {γ : Path p q}
theorem finite_corner_bridges (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) (T : ι → ℝ) (hT : Function.Injective T)
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (haT : ∀ i, a i < T i)
    (hTb : ∀ i, T i < b i) (hb : ∀ i, b i ≤ 1)
    {O : Set M} (hO : IsOpen O) (hTO : ∀ i, γ.extend (T i) ∈ O) :
    ∃ B : ∀ i, LocalCornerBridge γ (T i) O,
      (∀ i, a i < (B i).left ∧ (B i).right < b i) ∧
      (∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
        ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
          (B i).arc.curve s ≠ γ.extend u) ∧
      Pairwise (fun i j => Disjoint
        ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
        ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)) := by
  classical
  have hTi : ∀ i, T i ∈ Ioo (0:ℝ) 1 := fun i =>
    ⟨lt_of_le_of_lt (ha i) (haT i),lt_of_lt_of_le (hTb i) (hb i)⟩
  choose U hU hTU hUO hUavoid using fun i =>
    embedded_path_corner_neighborhood γ hi (ha i) (haT i) (hTb i) (hb i) hO (hTO i)
  have hp : Function.Injective (fun i => γ.extend (T i)) := by
    intro i j hij
    exact hT (embeddedPath_extend_injOn γ hi ⟨(hTi i).1.le,(hTi i).2.le⟩
      ⟨(hTi j).1.le,(hTi j).2.le⟩ hij)
  obtain ⟨V,hV,hVdis⟩ := finite_disjoint_open_neighborhoods (fun i => γ.extend (T i)) hp U hU hTU
  choose B hBsep using fun i => separated_corner_bridge hγ hi (hTi i) (hV i).1 (hV i).2.1
  let B' : ∀ i, LocalCornerBridge γ (T i) O := fun i => (B i).mono ((hV i).2.2.trans (hUO i))
  have hbounds : ∀ i, a i < (B i).left ∧ (B i).right < b i := by
    intro i
    constructor
    · apply lt_of_not_ge
      intro hle
      apply hUavoid i (B i).left (Or.inl ⟨(B i).left_pos.le,hle⟩)
      have hm := (hV i).2.2 ((B i).image_subset
        (left_mem_Icc.mpr (B i).arc.start_lt_finish.le))
      have he := (B i).source_eq
      rw [he] at hm
      have he' : γ.extend (B i).left = γ (B i).leftPoint := Path.extend_extends' γ (B i).leftPoint
      rwa [he']
    · apply lt_of_not_ge
      intro hle
      apply hUavoid i (B i).right (Or.inr ⟨hle,(B i).right_lt_one.le⟩)
      have hm := (hV i).2.2 ((B i).image_subset
        (right_mem_Icc.mpr (B i).arc.start_lt_finish.le))
      have he := (B i).target_eq
      rw [he] at hm
      have he' : γ.extend (B i).right = γ (B i).rightPoint := Path.extend_extends' γ (B i).rightPoint
      rwa [he']
  refine ⟨B',hbounds,hBsep,?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro x ⟨s,hs,hxs⟩ ⟨u,hu,hxu⟩
  have hxVi : x ∈ V i := by
    rw [← hxs]
    exact (B i).image_subset hs
  have hxVj : x ∈ V j := by
    rw [← hxu]
    exact (B j).image_subset hu
  exact disjoint_left.mp (hVdis hij) hxVi hxVj
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {ι : Type*} [Finite ι]
theorem finite_corner_windows (T : ι → ℝ) (hi : Function.Injective T)
    (hT : ∀ i, T i ∈ Ioo (0:ℝ) 1) :
    ∃ a b : ι → ℝ, (∀ i, 0 < a i ∧ a i < T i ∧ T i < b i ∧ b i < 1) ∧
      Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      ∀ i j, T i < T j → b i < a j := by
  obtain ⟨U,hU,hdis⟩ := finite_disjoint_open_neighborhoods T hi
    (fun _ => Ioo (0:ℝ) 1) (fun _ => isOpen_Ioo) hT
  have hchoice : ∀ i, ∃ a b : ℝ, 0 < a ∧ a < T i ∧ T i < b ∧ b < 1 ∧ Icc a b ⊆ U i := by
    intro i
    obtain ⟨l,r,⟨hlt,htr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hU i).1.mem_nhds (hU i).2.1)
    obtain ⟨a,hla,hat⟩ := exists_between hlt
    obtain ⟨b,htb,hbr⟩ := exists_between htr
    have hs : Icc a b ⊆ U i := fun _ hx => hsub ⟨hla.trans_le hx.1,hx.2.trans_lt hbr⟩
    have hab : a ≤ b := (hat.trans htb).le
    exact ⟨a,b,((hU i).2.2 (hs (left_mem_Icc.mpr hab))).1,hat,htb,
      ((hU i).2.2 (hs (right_mem_Icc.mpr hab))).2,hs⟩
  choose a b ha haT hTb hb hsub using hchoice
  have hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) :=
    fun i j hij => (hdis hij).mono (hsub i) (hsub j)
  refine ⟨a,b,fun i => ⟨ha i,haT i,hTb i,hb i⟩,hd,?_⟩
  intro i j hij
  have hne : i ≠ j := fun he => (ne_of_lt hij) (congrArg T he)
  by_contra hn
  have hji : a j ≤ b i := le_of_not_gt hn
  by_cases haij : a i ≤ a j
  · exact disjoint_left.mp (hd hne) ⟨haij,hji⟩ ⟨le_rfl,(haT j).le.trans (hTb j).le⟩
  · have haj : a j ≤ a i := (lt_of_not_ge haij).le
    have hai : a i ≤ b i := (haT i).le.trans (hTb i).le
    have hbaj : a i ≤ b j := ((haT i).trans hij |>.trans (hTb j)).le
    exact disjoint_left.mp (hd hne) ⟨le_rfl,hai⟩ ⟨haj,hbaj⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {p q : M} {γ : Path p q}
theorem ordered_corner_bridges_interior (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Ioo (0:ℝ) 1, γ.extend t ∈ O) :
    ∃ (n : ℕ) (T : Fin n → ℝ), StrictMono T ∧
      (∀ i, T i ∈ Ioo (0:ℝ) 1) ∧
      ∃ B : ∀ i, LocalCornerBridge γ (T i) O,
        (∀ i j, i < j → (B i).right < (B j).left) ∧
        (∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
          ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
            (B i).arc.curve s ≠ γ.extend u) ∧
        Pairwise (fun i j => Disjoint
          ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
          ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)) ∧
        ∀ t ∈ Ioo (0:ℝ) 1, t ∉ range T →
          ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
          Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
  classical
  obtain ⟨S,hS,hregular⟩ := hγ.smooth_outside_finite hi
  let F : Finset ℝ := hS.toFinset.filter (fun t => t ∈ Ioo (0:ℝ) 1)
  let T : Fin F.card → ℝ := F.orderEmbOfFin rfl
  have hTm : StrictMono T := (F.orderEmbOfFin rfl).strictMono
  have hTi : ∀ i, T i ∈ Ioo (0:ℝ) 1 := by
    intro i
    exact (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl i)).2
  obtain ⟨a,b,hab,_,horder⟩ := finite_corner_windows T hTm.injective hTi
  have hTO : ∀ i, γ.extend (T i) ∈ O := fun i => hγO _ (hTi i)
  obtain ⟨B,hB,hsep,hdis⟩ := finite_corner_bridges hγ hi T hTm.injective a b
    (fun i => (hab i).1.le) (fun i => (hab i).2.1) (fun i => (hab i).2.2.1)
    (fun i => (hab i).2.2.2.le) hO hTO
  refine ⟨F.card,T,hTm,hTi,B,?_,hsep,hdis,?_⟩
  · intro i j hij
    exact (hB i).2.trans ((horder i j (hTm hij)).trans (hB j).1)
  · intro t ht hn
    apply hregular t ht
    intro hts
    have htF : t ∈ F := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hts,ht⟩
    apply hn
    have hr : range T = (F : Set ℝ) := F.range_orderEmbOfFin rfl
    rw [hr]
    exact htF
theorem ordered_corner_bridges (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) {O : Set M} (hO : IsOpen O)
    (hγO : range γ ⊆ O) :
    ∃ (n : ℕ) (T : Fin n → ℝ), StrictMono T ∧
      (∀ i, T i ∈ Ioo (0:ℝ) 1) ∧
      ∃ B : ∀ i, LocalCornerBridge γ (T i) O,
        (∀ i j, i < j → (B i).right < (B j).left) ∧
        (∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
          ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
            (B i).arc.curve s ≠ γ.extend u) ∧
        Pairwise (fun i j => Disjoint
          ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
          ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)) ∧
        ∀ t ∈ Ioo (0:ℝ) 1, t ∉ range T →
          ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
          Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
  apply ordered_corner_bridges_interior hγ hi hO
  intro t ht
  rw [Path.extend_apply γ ⟨ht.1.le,ht.2.le⟩]
  exact hγO (mem_range_self _)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.FiniteOrderSmoothing
lemma not_mem_range_before_first {n : ℕ} (T : Fin (n+1) → ℝ) (hT : StrictMono T)
    {t : ℝ} (ht : t < T 0) : t ∉ range T := by
  rintro ⟨k,rfl⟩
  exact (not_lt_of_ge (hT.monotone (show (0:Fin (n+1)) ≤ k from bot_le))) ht
lemma not_mem_range_between_successive {n : ℕ} (T : Fin n → ℝ) (hT : StrictMono T)
    {i j : Fin n} (hij : j.val = i.val+1) {t : ℝ} (hi : T i < t) (hj : t < T j) :
    t ∉ range T := by
  rintro ⟨k,rfl⟩
  have hik := hT.lt_iff_lt.mp hi
  have hkj := hT.lt_iff_lt.mp hj
  change i.val < k.val at hik
  change k.val < j.val at hkj
  omega
lemma not_mem_range_after_last {n : ℕ} (T : Fin (n+1) → ℝ) (hT : StrictMono T)
    {t : ℝ} (ht : T (Fin.last n) < t) : t ∉ range T := by
  rintro ⟨k,rfl⟩
  have hk : k ≤ Fin.last n := k.le_last
  exact (not_lt_of_ge (hT.monotone hk)) ht
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {n : ℕ} {O : Set M}
theorem smooth_ordered_prefix (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) (T : Fin (n+1) → ℝ) (hT : StrictMono T)
    (hTi : ∀ i, T i ∈ Ioo (0:ℝ) 1)
    (B : ∀ i, LocalCornerBridge γ (T i) O)
    (horder : ∀ i j, i < j → (B i).right < (B j).left)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (hdis : Pairwise (fun i j => Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (hreg : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ range T →
      ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t)) :
    ∀ j : Fin (n+1), ∃ P : SmoothArcTail γ.extend (B j).right,
      P.arc.curve P.arc.start = p ∧
      P.arc.curve '' Icc P.arc.start P.arc.finish ⊆
        resolvedPrefixImage γ B {i | i ≤ j} (B j).right := by
  intro j
  induction j using Fin.induction with
  | zero =>
    have hpre : ∀ t ∈ Ioo (0:ℝ) (T 0),
        ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
        Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
      intro t ht
      exact hreg t ⟨ht.1,ht.2.trans (hTi 0).2⟩ (not_mem_range_before_first T hT ht.2)
    obtain ⟨P,hPs,hPi⟩ := initial_smooth_tail_until hγ hi (B 0).left_pos (B 0).left_lt (hTi 0).2.le hpre
    have hp : P.arc.curve '' Icc P.arc.start P.arc.finish ⊆
        resolvedPrefixImage γ B ∅ (B 0).left := by
      intro x hx
      exact Or.inl (hPi ▸ hx)
    obtain ⟨R,hRi,hRs⟩ := append_resolved_bridge B (notMem_empty 0) hsep hdis P hp
    have hJ : insert (0 : Fin (n+1)) (∅ : Set (Fin (n+1))) = {i | i ≤ 0} := by
      ext i
      simp
    refine ⟨R,hRs.trans hPs,?_⟩
    simpa only [hJ] using hRi
  | succ i ih =>
    obtain ⟨P,hPs,hPi⟩ := ih
    have hik : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hgap := horder i.castSucc i.succ hik
    have hbetween : ∀ t ∈ Ioo (T i.castSucc) (T i.succ),
        ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
        Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
      intro t ht
      exact hreg t ⟨(hTi i.castSucc).1.trans ht.1,ht.2.trans (hTi i.succ).2⟩
        (not_mem_range_between_successive T hT (by rfl) ht.1 ht.2)
    obtain ⟨Q,hQs,hQf,hQc⟩ := original_regular_segment hi isOpen_Ioo
      (fun _ ht => ⟨(hTi i.castSucc).1.trans ht.1,ht.2.trans (hTi i.succ).2⟩)
      hbetween hgap (fun u hu =>
        ⟨(B i.castSucc).lt_right.trans_le hu.1,hu.2.trans_lt (B i.succ).left_lt⟩)
    have hJ : ∀ k ∈ {k : Fin (n+1) | k ≤ i.castSucc}, (B k).right ≤ (B i.castSucc).right := by
      intro k hk
      change k ≤ i.castSucc at hk
      rcases lt_or_eq_of_le hk with hk | rfl
      · exact (horder k i.castSucc hk).le.trans ((B i.castSucc).left_lt.trans (B i.castSucc).lt_right).le
      · exact le_rfl
    obtain ⟨P',hP'i,hP's⟩ := append_resolved_segment B hi (B i.castSucc).rightPoint.property.1
      hgap (B i.succ).leftPoint.property.2 hJ hsep P hPi Q hQs hQf hQc
    have hk : i.succ ∉ {k : Fin (n+1) | k ≤ i.castSucc} := by
      change ¬ i.succ ≤ i.castSucc
      exact not_le_of_gt Fin.castSucc_lt_succ
    obtain ⟨R,hRi,hRs⟩ := append_resolved_bridge B hk hsep hdis P' hP'i
    have hJ' : insert i.succ {k : Fin (n+1) | k ≤ i.castSucc} = {k | k ≤ i.succ} := by
      ext k
      simp only [mem_insert_iff,mem_ofPred_eq,Fin.le_castSucc_iff]
      exact le_iff_eq_or_lt.symm
    refine ⟨R,hRs.trans (hP's.trans hPs),?_⟩
    simpa only [hJ'] using hRi
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q} {n : ℕ} {O : Set M}
theorem smooth_ordered_arc (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) (T : Fin (n+1) → ℝ) (hT : StrictMono T)
    (hTi : ∀ i, T i ∈ Ioo (0:ℝ) 1)
    (B : ∀ i, LocalCornerBridge γ (T i) O)
    (horder : ∀ i j, i < j → (B i).right < (B j).left)
    (hsep : ∀ i, ∀ s ∈ Icc (B i).arc.start (B i).arc.finish,
      ∀ u ∈ Ico (0:ℝ) (B i).left ∪ Ioc (B i).right 1,
        (B i).arc.curve s ≠ γ.extend u)
    (hdis : Pairwise (fun i j => Disjoint
      ((B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish)
      ((B j).arc.curve '' Icc (B j).arc.start (B j).arc.finish)))
    (hreg : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ range T →
      ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t)) :
    ∃ R : SmoothCompactArc planeModel M,
      R.curve R.start = p ∧ R.curve R.finish = q ∧
      R.curve '' Icc R.start R.finish ⊆ range γ ∪
        ⋃ i, (B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish := by
  obtain ⟨P,hPs,hPi⟩ := smooth_ordered_prefix hγ hi T hT hTi B horder hsep hdis hreg (Fin.last n)
  have hJ : ∀ i ∈ {i : Fin (n+1) | i ≤ Fin.last n},
      (B i).right ≤ (B (Fin.last n)).right := by
    intro i hiJ
    change i ≤ Fin.last n at hiJ
    rcases lt_or_eq_of_le hiJ with hiJ | rfl
    · exact (horder i (Fin.last n) hiJ).le.trans
        ((B (Fin.last n)).left_lt.trans (B (Fin.last n)).lt_right).le
    · exact le_rfl
  have hafter : ∀ t ∈ Ioo (T (Fin.last n)) 1,
      ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
    intro t ht
    exact hreg t ⟨(hTi (Fin.last n)).1.trans ht.1,ht.2⟩
      (not_mem_range_after_last T hT ht.1)
  obtain ⟨R,hRs,hRf,hRi⟩ := finish_smooth_tail hγ hi B
    ((B (Fin.last n)).left_pos.trans (B (Fin.last n)).left_lt |>.trans (B (Fin.last n)).lt_right)
    (B (Fin.last n)).right_lt_one (B (Fin.last n)).lt_right (hTi (Fin.last n)).1.le
    hJ hsep hafter P hPi
  refine ⟨R,hRs.trans hPs,hRf,?_⟩
  intro x hx
  rcases hRi hx with hx | hx
  · obtain ⟨u,hu,rfl⟩ := hx
    exact Or.inl ⟨⟨u,hu⟩,(Path.extend_apply γ hu).symm⟩
  · obtain ⟨i,_,hx⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion.mpr ⟨i,hx⟩)
theorem smooth_regular_path (hγ : FiniteRegularPath planeModel γ) (hi : Function.Injective γ)
    (hreg : ∀ t ∈ Ioo (0:ℝ) 1,
      ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t)) :
    ∃ R : SmoothCompactArc planeModel M,
      R.curve R.start = p ∧ R.curve R.finish = q ∧ R.curve '' Icc R.start R.finish ⊆ range γ := by
  let T : Fin 0 → ℝ := Fin.elim0
  let B : ∀ i : Fin 0, LocalCornerBridge γ (T i) (univ : Set M) := fun i => Fin.elim0 i
  obtain ⟨P,hPs,hPi⟩ := initial_smooth_tail_until hγ hi (d := 1/2) (D := 3/4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hreg t ⟨ht.1,by linarith [ht.2]⟩)
  have hPimage : P.arc.curve '' Icc P.arc.start P.arc.finish ⊆ resolvedPrefixImage γ B ∅ (1/2) := by
    intro x hx
    exact Or.inl (hPi ▸ hx)
  obtain ⟨R,hRs,hRf,hRi⟩ := finish_smooth_tail hγ hi B (a := 1/2) (A := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) hreg P hPimage
  refine ⟨R,hRs.trans hPs,hRf,?_⟩
  intro x hx
  rcases hRi hx with hx | hx
  · obtain ⟨u,hu,rfl⟩ := hx
    exact ⟨⟨u,hu⟩,(Path.extend_apply γ hu).symm⟩
  · obtain ⟨i,_,_⟩ := mem_iUnion₂.mp hx
    exact Fin.elim0 i
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {p q : M} {γ : Path p q}
theorem smooth_finite_regular_path (hγ : FiniteRegularPath planeModel γ)
    (hi : Function.Injective γ) {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Ioo (0:ℝ) 1, γ.extend t ∈ O) :
    ∃ (P : SmoothCompactArc planeModel M) (K : Set M),
      IsCompact K ∧ K ⊆ O ∧ P.curve P.start = p ∧ P.curve P.finish = q ∧
      P.curve '' Icc P.start P.finish ⊆ range γ ∪ K := by
  obtain ⟨n,T,hT,hTi,B,horder,hsep,hdis,hreg⟩ := ordered_corner_bridges_interior hγ hi hO hγO
  cases n with
  | zero =>
    have hreg' : ∀ t ∈ Ioo (0:ℝ) 1,
        ContMDiffAt 𝓘(ℝ) planeModel ∞ γ.extend t ∧
        Function.Injective (mfderiv 𝓘(ℝ) planeModel γ.extend t) := by
      intro t ht
      apply hreg t ht
      rintro ⟨i,_⟩
      exact Fin.elim0 i
    obtain ⟨P,hPs,hPf,hPi⟩ := smooth_regular_path hγ hi hreg'
    exact ⟨P,∅,isCompact_empty,empty_subset _,hPs,hPf,fun x hx => Or.inl (hPi hx)⟩
  | succ n =>
    obtain ⟨P,hPs,hPf,hPi⟩ := smooth_ordered_arc hγ hi T hT hTi B horder hsep hdis hreg
    let K := ⋃ i, (B i).arc.curve '' Icc (B i).arc.start (B i).arc.finish
    have hK : IsCompact K := isCompact_iUnion (fun i =>
      isCompact_Icc.image_of_continuousOn ((B i).arc.smooth.continuousOn.mono (B i).arc.interval_subset))
    have hKO : K ⊆ O := by
      intro x hx
      obtain ⟨i,s,hs,rfl⟩ := mem_iUnion.mp hx
      exact (B i).image_subset hs
    exact ⟨P,K,hK,hKO,hPs,hPf,hPi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {p q : M} {γ : Path p q}
theorem smoothed_arc_interior {O : Set M}
    (hγO : ∀ t : unitInterval, 0 < (t:ℝ) → (t:ℝ) < 1 → γ t ∈ O)
    (P : SmoothCompactArc planeModel M) {K : Set M} (hKO : K ⊆ O)
    (hPs : P.curve P.start = p) (hPf : P.curve P.finish = q)
    (hPi : P.curve '' Icc P.start P.finish ⊆ range γ ∪ K) :
    ∀ t ∈ Ioo P.start P.finish, P.curve t ∈ O := by
  intro t ht
  rcases hPi ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩ with h | h
  · obtain ⟨u,hu⟩ := h
    have hu0 : u ≠ 0 := by
      intro he
      have heq : P.curve t = P.curve P.start := by rw [← hu,he,Path.source,hPs]
      exact (ne_of_gt ht.1) (P.injective ⟨ht.1.le,ht.2.le⟩
        (left_mem_Icc.mpr P.start_lt_finish.le) heq)
    have hu1 : u ≠ 1 := by
      intro he
      have heq : P.curve t = P.curve P.finish := by rw [← hu,he,Path.target,hPf]
      exact (ne_of_lt ht.2) (P.injective ⟨ht.1.le,ht.2.le⟩
        (right_mem_Icc.mpr P.start_lt_finish.le) heq)
    rw [← hu]
    exact hγO u (lt_of_le_of_ne u.property.1 (fun he => hu0 (Subtype.ext he.symm)))
      (lt_of_le_of_ne u.property.2 (fun he => hu1 (Subtype.ext he)))
  · exact hKO h
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
theorem surface_regular_locus_open {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    IsOpen {p | Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,F,hU,hpU,hUs,hF,heF⟩ := surface_chart_representative hf p
  let V : Set Base := {z | Function.Injective (fderiv ℝ F z)}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_injective.preimage
    (hF.continuous_fderiv (by simp))
  have hpV : chart p p ∈ V :=
    (chart_germ_immersion_iff p (hUs hpU) hF
      (heF.eventuallyEq_of_mem (hU.mem_nhds hpU))).mp hp
  have hW : IsOpen (U ∩ (chart p) ⁻¹' V) :=
    ((chart p).continuousOn.mono hUs).isOpen_inter_preimage hU hV
  apply Filter.mem_of_superset (hW.mem_nhds ⟨hpU,hpV⟩)
  rintro x ⟨hxU,hxV⟩
  exact (chart_germ_immersion_iff p (hUs hxU) hF
    (heF.eventuallyEq_of_mem (hU.mem_nhds hxU))).mpr hxV
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
lemma regular_curve_local_injective {γ : ℝ → M} {U : Set ℝ}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ) planeModel ∞ γ U)
    {t : ℝ} (ht : t ∈ U)
    (hreg : Function.Injective (mfderiv 𝓘(ℝ) planeModel γ t)) :
    ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ V ⊆ U ∧ V.InjOn γ := by
  obtain ⟨c,V,hV,htV,hVU,_,_,hcoord⟩ := surface_curve_coordinates hU hγ ht hreg
  refine ⟨V,hV,htV,hVU,?_⟩
  intro x hx y hy he
  have hc : (![0,x] : Base) = ![0,y] :=
    (hcoord x hx).2.symm.trans ((congrArg c he).trans (hcoord y hy).2)
  have h1 := congrFun hc 1
  simpa only [Matrix.cons_val_one,Matrix.cons_val_zero] using h1
theorem regular_curve_finite_pieces {γ : ℝ → M} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ) planeModel ∞ γ U)
    (hreg : ∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ) planeModel γ t))
    (hab : a ≤ b) (hsub : Icc a b ⊆ U) :
    ∃ (τ : ℕ → ℝ) (N : ℕ), τ 0 = a ∧ Monotone τ ∧
      (∀ n, a ≤ τ n ∧ τ n ≤ b) ∧ (∀ n ≥ N, τ n = b) ∧
      ∀ n, τ n < τ (n+1) → ∃ P : SmoothCompactArc planeModel M,
        P.curve = γ ∧ P.start = τ n ∧ P.finish = τ (n+1) := by
  have hl (t : Icc a b) := regular_curve_local_injective hU hγ
    (hsub t.property) (hreg t (hsub t.property))
  choose V hV htV hVU hVi using hl
  let C : Icc a b → Set (Icc a b) := fun t => Subtype.val ⁻¹' V t
  have hC : ∀ t, IsOpen (C t) := fun t => (hV t).preimage continuous_subtype_val
  have hcover : univ ⊆ ⋃ t, C t := by
    intro t _
    exact mem_iUnion.mpr ⟨t,htV t⟩
  obtain ⟨τ,hzero,hmono,⟨N,hend⟩,hpieces⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hC hcover
  refine ⟨fun n => (τ n).val,N,hzero,fun _ _ h => hmono h,
    fun n => (τ n).property,hend,?_⟩
  intro n hn
  obtain ⟨t,ht⟩ := hpieces n
  have hinterval : Icc (τ n).val (τ (n+1)).val ⊆ V t := by
    intro s hs
    have hsab : s ∈ Icc a b :=
      ⟨(τ n).property.1.trans hs.1,hs.2.trans (τ (n+1)).property.2⟩
    exact ht (show (⟨s,hsab⟩ : Icc a b) ∈ Icc (τ n) (τ (n+1)) from hs)
  let P : SmoothCompactArc planeModel M :=
    ⟨γ,τ n,τ (n+1),hn,V t,hV t,hinterval,hγ.mono (hVU t),
      fun s hs => hreg s (hVU t hs),(hVi t).mono hinterval⟩
  exact ⟨P,rfl,rfl,rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
theorem regular_curve_loop_removal {γ : ℝ → M} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ) planeModel ∞ γ U)
    (hreg : ∀ t ∈ U, Function.Injective (mfderiv 𝓘(ℝ) planeModel γ t))
    (hab : a < b) (hsub : Icc a b ⊆ U)
    (hstart : ∀ t ∈ Ioc a b, γ t ≠ γ a) :
    ∃ P : Path (γ a) (γ b), FiniteRegularPath planeModel P ∧
      Function.Injective P ∧ range P ⊆ γ '' Icc a b := by
  obtain ⟨τ,N,hzero,hmono,hbounds,hend,hpieces⟩ :=
    regular_curve_finite_pieces hU hγ hreg hab.le hsub
  have hstep (n : ℕ) : τ n = a ∨
      ∃ P : Path (γ a) (γ (τ n)), FiniteRegularPath planeModel P ∧
        Function.Injective P ∧ range P ⊆ γ '' Icc a (τ n) := by
    induction n with
    | zero => exact Or.inl hzero
    | succ n ih =>
      by_cases heq : τ (n+1) = a
      · exact Or.inl heq
      right
      by_cases hn : τ n = τ (n+1)
      · rcases ih with ha | ⟨P,hPp,hPi,hPr⟩
        · exact False.elim (heq (hn.symm.trans ha))
        · let Q : Path (γ a) (γ (τ (n+1))) := P.cast rfl (congrArg γ hn.symm)
          refine ⟨Q,hPp.cast _ _,hPi,?_⟩
          change range P ⊆ _
          rw [← hn]
          exact hPr
      have hlt : τ n < τ (n+1) := lt_of_le_of_ne (hmono (Nat.le_succ n)) hn
      obtain ⟨R,hRc,hRs,hRf⟩ := hpieces n hlt
      have hleft : γ (τ n) = R.curve R.start := by rw [hRc,hRs]
      have hright : γ (τ (n+1)) = R.curve R.finish := by rw [hRc,hRf]
      let δ : Path (γ (τ n)) (γ (τ (n+1))) := R.path.cast hleft hright
      have hδp : FiniteRegularPath planeModel δ := (FiniteRegularPath.arc R).cast hleft hright
      have hδi : Function.Injective δ := R.path_injective
      have hδr : range δ = γ '' Icc (τ n) (τ (n+1)) := by
        change range R.path = _
        rw [R.path_range,hRc,hRs,hRf]
      by_cases ha : τ n = a
      · let Q : Path (γ a) (γ (τ (n+1))) := δ.cast (congrArg γ ha.symm) rfl
        refine ⟨Q,hδp.cast _ _,hδi,?_⟩
        change range δ ⊆ _
        rw [hδr,ha]
      · obtain ⟨P,hPp,hPi,hPr⟩ := ih.resolve_left ha
        have hna : a < τ n := lt_of_le_of_ne (hbounds n).1 (Ne.symm ha)
        have hn1a : a < τ (n+1) := hna.trans hlt
        have havoid : γ a ∉ range δ := by
          rw [hδr]
          rintro ⟨t,ht,het⟩
          exact hstart t ⟨hna.trans_le ht.1,ht.2.trans (hbounds (n+1)).2⟩ het
        obtain ⟨Q,hQp,hQi,hQr⟩ := finite_regular_path_join hPp hδp hPi hδi
          (hstart _ ⟨hn1a,(hbounds (n+1)).2⟩).symm havoid
        refine ⟨Q,hQp,hQi,hQr.trans ?_⟩
        apply union_subset
        · exact hPr.trans (image_mono (Icc_subset_Icc_right (hmono (Nat.le_succ n))))
        · rw [hδr]
          exact image_mono (Icc_subset_Icc_left (hbounds n).1)
  rcases hstep N with hNa | ⟨P,hPp,hPi,hPr⟩
  · exact False.elim (hab.ne (hNa.symm.trans (hend N le_rfl)))
  · let Q : Path (γ a) (γ b) := P.cast rfl (congrArg γ (hend N le_rfl).symm)
    refine ⟨Q,hPp.cast _ _,hPi,?_⟩
    change range P ⊆ _
    rw [← hend N le_rfl]
    exact hPr
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma equal_image_curve_derivatives {f : M → ProjectionTarget 3} {A B : ℝ → M} {t : ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hA : ContMDiffAt 𝓘(ℝ) planeModel ∞ A t)
    (hB : ContMDiffAt 𝓘(ℝ) planeModel ∞ B t)
    (heq : f ∘ A =ᶠ[𝓝 t] f ∘ B) :
    (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (A t)).comp
        (mfderiv 𝓘(ℝ) planeModel A t) =
      (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (B t)).comp
        (mfderiv 𝓘(ℝ) planeModel B t) := by
  have he := heq.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,ProjectionTarget 3))
  rw [mfderiv_comp t (hf.mdifferentiable (by simp)).mdifferentiableAt
    (hA.mdifferentiableAt (by simp)),
    mfderiv_comp t (hf.mdifferentiable (by simp)).mdifferentiableAt
    (hB.mdifferentiableAt (by simp))] at he
  exact he
lemma paired_injective_of_equal_images
    {W : Type*} {E : Type*} {F : Type*} {G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : W →L[ℝ] E) (B : W →L[ℝ] F) (P : E →L[ℝ] G) (Q : F →L[ℝ] G)
    (hpair : Function.Injective (A.prod B))
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (heq : P.comp A = Q.comp B) : Function.Injective A ∧ Function.Injective B := by
  constructor
  · intro u v huv
    apply hpair
    apply Prod.ext huv
    change B u = B v
    apply hQ
    have hh := congrArg P huv
    change (P.comp A) u = (P.comp A) v at hh
    simpa only [heq,ContinuousLinearMap.comp_apply] using hh
  · intro u v huv
    apply hpair
    apply Prod.ext _ huv
    change A u = A v
    apply hP
    have hh := congrArg Q huv
    change (Q.comp B) u = (Q.comp B) v at hh
    simpa only [← heq,ContinuousLinearMap.comp_apply] using hh
theorem regular_double_curve_velocities {f : M → ProjectionTarget 3}
    {A B : ℝ → M} {t : ℝ}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hA : ContMDiffAt 𝓘(ℝ) planeModel ∞ A t)
    (hB : ContMDiffAt 𝓘(ℝ) planeModel ∞ B t)
    (heq : f ∘ A =ᶠ[𝓝 t] f ∘ B)
    (hpair : Function.Injective
      ((mfderiv 𝓘(ℝ) planeModel A t).prod (mfderiv 𝓘(ℝ) planeModel B t)))
    (hAf : Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (A t)))
    (hBf : Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (B t))) :
    Function.Injective (mfderiv 𝓘(ℝ) planeModel A t) ∧
      Function.Injective (mfderiv 𝓘(ℝ) planeModel B t) :=
by
  have hrel := equal_image_curve_derivatives hf hA hB heq
  constructor
  · intro u v huv
    apply hpair
    apply Prod.ext huv
    change mfderiv 𝓘(ℝ) planeModel B t u = mfderiv 𝓘(ℝ) planeModel B t v
    apply hBf
    have hh := congrArg (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (A t)) huv
    change ((mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (A t)).comp
      (mfderiv 𝓘(ℝ) planeModel A t)) u =
      ((mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (A t)).comp
      (mfderiv 𝓘(ℝ) planeModel A t)) v at hh
    rw [hrel] at hh
    exact hh
  · intro u v huv
    apply hpair
    apply Prod.ext _ huv
    change mfderiv 𝓘(ℝ) planeModel A t u = mfderiv 𝓘(ℝ) planeModel A t v
    apply hAf
    have hh := congrArg (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (B t)) huv
    change ((mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (B t)).comp
      (mfderiv 𝓘(ℝ) planeModel B t)) u =
      ((mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (B t)).comp
      (mfderiv 𝓘(ℝ) planeModel B t)) v at hh
    rw [← hrel] at hh
    exact hh
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem regular_paired_arc_projection
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {Γ : I → M × M} (hzero : Γ 0 = (p,p)) (hone : Γ 1 = (q,q))
    (heq : ∀ u, f (Γ u).1 = f (Γ u).2)
    (hgood : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 →
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).1) ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).2))
    (S : SmoothCompactArc (planeModel.prod planeModel) (M × M))
    (hSi : S.curve '' Icc S.start S.finish = range Γ)
    (hS0 : S.curve S.start = (p,p)) (hS1 : S.curve S.finish = (q,q))
    (hr0 : Function.Injective (mfderiv 𝓘(ℝ) planeModel (fun t => (S.curve t).1) S.start))
    (hr1 : Function.Injective (mfderiv 𝓘(ℝ) planeModel (fun t => (S.curve t).1) S.finish)) :
    ∀ t ∈ Icc S.start S.finish,
      Function.Injective (mfderiv 𝓘(ℝ) planeModel (fun u => (S.curve u).1) t) := by
  intro t ht
  by_cases hts : t = S.start
  · subst t
    exact hr0
  by_cases htf : t = S.finish
  · subst t
    exact hr1
  have hto : t ∈ Ioo S.start S.finish :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm hts),lt_of_le_of_ne ht.2 htf⟩
  obtain ⟨u,hu⟩ := hSi.subset ⟨t,ht,rfl⟩
  have hu0 : u ≠ 0 := by
    intro he
    have hh : S.curve t = S.curve S.start := by rw [← hu,he,hzero,hS0]
    exact hts (S.injective ht (left_mem_Icc.mpr S.start_lt_finish.le) hh)
  have hu1 : u ≠ 1 := by
    intro he
    have hh : S.curve t = S.curve S.finish := by rw [← hu,he,hone,hS1]
    exact htf (S.injective ht (right_mem_Icc.mpr S.start_lt_finish.le) hh)
  have hureg := hgood u (lt_of_le_of_ne u.property.1 (fun he => hu0 (Subtype.ext he.symm)))
    (lt_of_le_of_ne u.property.2 (fun he => hu1 (Subtype.ext he)))
  have hSt := S.smooth.contMDiffAt (S.domain_open.mem_nhds (S.interval_subset ht))
  have hA := contMDiffAt_fst.comp t hSt
  have hB := contMDiffAt_snd.comp t hSt
  have he : (fun r => f (S.curve r).1) =ᶠ[𝓝 t] (fun r => f (S.curve r).2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hto] with r hr
    obtain ⟨v,hv⟩ := hSi.subset ⟨r,⟨hr.1.le,hr.2.le⟩,rfl⟩
    rw [← hv]
    exact heq v
  exact (regular_double_curve_velocities hf hA hB he (compact_pair_arc_regular S (S.interval_subset ht))
    (by dsimp only [Function.comp_apply]; rw [← hu]; exact hureg.1)
    (by dsimp only [Function.comp_apply]; rw [← hu]; exact hureg.2)).1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem crosscap_source_embedded_path
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (cp : SurfaceCrosscapCoordinates f p) (cq : SurfaceCrosscapCoordinates f q)
    {Γ : I → M × M} (hΓ : Continuous Γ) (hi : Function.Injective Γ)
    (hzero : Γ 0 = (p,p)) (hone : Γ 1 = (q,q))
    (heq : ∀ u, f (Γ u).1 = f (Γ u).2)
    (hgood : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 → (Γ u).1 ≠ (Γ u).2 ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).1) ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).2))
    (hsing : ∀ x, f x = f p → x = p) :
    ∃ P : Path p q, FiniteRegularPath planeModel P ∧ Function.Injective P ∧
      range P ⊆ Prod.fst '' range Γ := by
  obtain ⟨S,hSi,hS0,hS1,hr0,hr1⟩ := smooth_crosscap_connecting_arc_endpoint_regular hf hreg
    cp cq hΓ hi hzero hone heq (fun u h0 h1 => (hgood u h0 h1).1)
  let γ : ℝ → M := fun t => (S.curve t).1
  have hγ : ContMDiffOn 𝓘(ℝ) planeModel ∞ γ S.domain := contMDiff_fst.comp_contMDiffOn S.smooth
  let U : Set ℝ := {t | t ∈ S.domain ∧ Function.Injective (mfderiv 𝓘(ℝ) planeModel γ t)}
  have hU : IsOpen U := curve_regular_locus_open S.domain_open hγ
  have hclosed : Icc S.start S.finish ⊆ U := by
    intro t ht
    exact ⟨S.interval_subset ht,regular_paired_arc_projection hf hzero hone heq
      (fun u h0 h1 => (hgood u h0 h1).2) S hSi hS0 hS1 hr0 hr1 t ht⟩
  have hγ0 : γ S.start = p := congrArg Prod.fst hS0
  have hγ1 : γ S.finish = q := congrArg Prod.fst hS1
  have havoid : ∀ t ∈ Ioc S.start S.finish, γ t ≠ γ S.start := by
    intro t ht he
    obtain ⟨u,hu⟩ := hSi.subset ⟨t,⟨ht.1.le,ht.2⟩,rfl⟩
    have hup : (Γ u).1 = p := (congrArg Prod.fst hu).trans (he.trans hγ0)
    have hu0 := ordered_arc_source_start_unique hi hzero hone heq
      (fun u h0 h1 => (hgood u h0 h1).1) hsing u hup
    have heS : S.curve t = S.curve S.start := by rw [← hu,hu0,hzero,hS0]
    exact (ne_of_gt ht.1) (S.injective ⟨ht.1.le,ht.2⟩
      (left_mem_Icc.mpr S.start_lt_finish.le) heS)
  obtain ⟨P,hPp,hPi,hPr⟩ := regular_curve_loop_removal hU (hγ.mono (fun _ ht => ht.1))
    (fun _ ht => ht.2) S.start_lt_finish hclosed havoid
  let Q : Path p q := P.cast hγ0.symm hγ1.symm
  refine ⟨Q,hPp.cast _ _,hPi,hPr.trans ?_⟩
  rintro x ⟨t,ht,rfl⟩
  exact ⟨S.curve t,hSi.subset ⟨t,ht,rfl⟩,rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem crosscap_source_embedded_path_regular
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (cp : SurfaceCrosscapCoordinates f p) (cq : SurfaceCrosscapCoordinates f q)
    {Γ : I → M × M} (hΓ : Continuous Γ) (hi : Function.Injective Γ)
    (hzero : Γ 0 = (p,p)) (hone : Γ 1 = (q,q))
    (heq : ∀ u, f (Γ u).1 = f (Γ u).2)
    (hgood : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 → (Γ u).1 ≠ (Γ u).2 ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).1) ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).2))
    (hsing : ∀ x, f x = f p → x = p) :
    ∃ P : Path p q, FiniteRegularPath planeModel P ∧ Function.Injective P ∧
      range P ⊆ Prod.fst '' range Γ ∧
      ∀ t : I, 0 < (t:ℝ) → (t:ℝ) < 1 →
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (P t)) := by
  obtain ⟨P,hPp,hPi,hPr⟩ := crosscap_source_embedded_path hf hreg cp cq hΓ hi hzero hone heq hgood hsing
  refine ⟨P,hPp,hPi,hPr,?_⟩
  intro t ht0 ht1
  obtain ⟨z,⟨u,hu⟩,hz⟩ := hPr (mem_range_self t)
  have hpnt : (Γ u).1 = P t := by rw [hu]; exact hz
  have hu0 : u ≠ 0 := by
    intro he
    have htzero : t = 0 := hPi (by rw [Path.source,← hpnt,he,hzero])
    have hval := congrArg (fun s : I => (s:ℝ)) htzero
    change (t:ℝ) = 0 at hval
    linarith
  have hu1 : u ≠ 1 := by
    intro he
    have htone : t = 1 := hPi (by rw [Path.target,← hpnt,he,hone])
    have hval := congrArg (fun s : I => (s:ℝ)) htone
    change (t:ℝ) = 1 at hval
    linarith
  have hu0' : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (fun he => hu0 (Subtype.ext he.symm))
  have hu1' : (u:ℝ) < 1 := lt_of_le_of_ne u.property.2 (fun he => hu1 (Subtype.ext he))
  rw [← hpnt]
  exact (hgood u hu0' hu1').2.1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem smooth_crosscap_source_arc
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (cp : SurfaceCrosscapCoordinates f p) (cq : SurfaceCrosscapCoordinates f q)
    {Γ : I → M × M} (hΓ : Continuous Γ) (hi : Function.Injective Γ)
    (hzero : Γ 0 = (p,p)) (hone : Γ 1 = (q,q))
    (heq : ∀ u, f (Γ u).1 = f (Γ u).2)
    (hgood : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 → (Γ u).1 ≠ (Γ u).2 ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).1) ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).2))
    (hsing : ∀ x, f x = f p → x = p) :
    ∃ (P : SmoothCompactArc planeModel M) (K : Set M),
      IsCompact K ∧ K ⊆ {x | Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)} ∧
      P.curve P.start = p ∧ P.curve P.finish = q ∧
      P.curve '' Icc P.start P.finish ⊆ Prod.fst '' range Γ ∪ K ∧
      ∀ t ∈ Ioo P.start P.finish,
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (P.curve t)) := by
  obtain ⟨γ,hγ,hiγ,himage,hregular⟩ := crosscap_source_embedded_path_regular hf hreg
    cp cq hΓ hi hzero hone heq hgood hsing
  let O := {x | Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)}
  have hO : IsOpen O := surface_regular_locus_open hf
  have hγO : ∀ t ∈ Ioo (0:ℝ) 1, γ.extend t ∈ O := by
    intro t ht
    let u : I := ⟨t,ht.1.le,ht.2.le⟩
    have he : γ.extend t = γ u := Path.extend_extends' γ u
    rw [he]
    exact hregular u ht.1 ht.2
  obtain ⟨P,K,hK,hKO,hPs,hPf,hPi⟩ := smooth_finite_regular_path hγ hiγ hO hγO
  refine ⟨P,K,hK,hKO,hPs,hPf,?_,?_⟩
  · intro x hx
    rcases hPi hx with h | h
    · exact Or.inl (himage h)
    · exact Or.inr h
  · exact smoothed_arc_interior hregular P hKO hPs hPf hPi
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold unitInterval
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem smooth_crosscap_source_geometry
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (cp : SurfaceCrosscapCoordinates f p) (cq : SurfaceCrosscapCoordinates f q)
    (hp : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p))
    (hq : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f q))
    {Γ : I → M × M} (hΓ : Continuous Γ) (hi : Function.Injective Γ)
    (hzero : Γ 0 = (p,p)) (hone : Γ 1 = (q,q))
    (heq : ∀ u, f (Γ u).1 = f (Γ u).2)
    (hgood : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 → (Γ u).1 ≠ (Γ u).2 ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).1) ∧
      Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (Γ u).2))
    (hsingp : ∀ x, f x = f p → x = p) (hsingq : ∀ x, f x = f q → x = q) :
    ∃ (P : SmoothCompactArc planeModel M) (V W : Set M),
      IsOpen V ∧ p ∈ V ∧ IsOpen W ∧ q ∈ W ∧
      P.curve P.start = p ∧ P.curve P.finish = q ∧
      (∀ t ∈ Ioo P.start P.finish,
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (P.curve t))) ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ V →
        P.curve t ∈ cp.source.source ∧ cp.source (P.curve t) 0 = 0) ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ W →
        P.curve t ∈ cq.source.source ∧ cq.source (P.curve t) 0 = 0) := by
  obtain ⟨P,K,hK,hKO,hPs,hPf,hPi,hPr⟩ := smooth_crosscap_source_arc hf hreg cp cq
    hΓ hi hzero hone heq hgood hsingp
  have hne := fun u h0 h1 => (hgood u h0 h1).1
  obtain ⟨V,hV,hpV,hVp⟩ := crosscap_source_endpoint_neighborhood cp hΓ hi hzero hone
    heq hne hsingp hK (fun hk => hp (hKO hk))
  let Δ := Γ ∘ unitInterval.symm
  have hΔ : Continuous Δ := hΓ.comp continuous_symm
  have hΔi : Function.Injective Δ := hi.comp symm_bijective.injective
  have hΔ0 : Δ 0 = (q,q) := by simpa [Δ] using hone
  have hΔ1 : Δ 1 = (p,p) := by simpa [Δ] using hzero
  have hΔe : ∀ u, f (Δ u).1 = f (Δ u).2 := fun u => heq (unitInterval.symm u)
  have hΔn : ∀ u : I, 0 < (u:ℝ) → (u:ℝ) < 1 → (Δ u).1 ≠ (Δ u).2 := by
    intro u h0 h1
    apply hne
    · change 0 < 1-(u:ℝ); linarith
    · change 1-(u:ℝ) < 1; linarith
  have hrange : range Δ = range Γ := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨unitInterval.symm u,rfl⟩
    · rintro ⟨u,rfl⟩
      refine ⟨unitInterval.symm u,?_⟩
      simp [Δ]
  obtain ⟨W,hW,hqW,hWq⟩ := crosscap_source_endpoint_neighborhood cq hΔ hΔi hΔ0 hΔ1
    hΔe hΔn hsingq hK (fun hk => hq (hKO hk))
  refine ⟨P,V,W,hV,hpV,hW,hqW,hPs,hPf,hPr,?_,?_⟩
  · intro t ht htv
    exact hVp _ htv (hPi ⟨t,ht,rfl⟩)
  · intro t ht htw
    apply hWq _ htw
    rw [hrange]
    exact hPi ⟨t,ht,rfl⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
theorem smooth_crosscap_axis_tangent (c : SurfaceCrosscapCoordinates f p)
    (P : SmoothCompactArc planeModel M) {t : ℝ} (ht : t ∈ Icc P.start P.finish)
    (hPt : P.curve t = p) {V : Set M} (hV : IsOpen V) (hpV : p ∈ V)
    (haxis : ∀ u ∈ Icc P.start P.finish, P.curve u ∈ V →
      P.curve u ∈ c.source.source ∧ c.source (P.curve u) 0 = 0) :
    deriv (c.source ∘ P.curve) t 0 = 0 ∧
      deriv (c.source ∘ P.curve) t 1 ≠ 0 ∧ deriv (f ∘ P.curve) t = 0 := by
  have hPtS : P.curve t ∈ c.source.source := hPt ▸ c.source_mem
  have hPc := P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht))
  have hcc := c.source_smooth.contMDiffAt (c.source.open_source.mem_nhds hPtS)
  let g : ℝ → Base := c.source ∘ P.curve
  have hgc : ContDiffAt ℝ ∞ g t := (hcc.comp t hPc).contDiffAt
  have hgd := hgc.differentiableAt (by simp)
  have hg0 : g t = 0 := by change c.source (P.curve t) = 0; rw [hPt,c.source_center]
  have hgi : Function.Injective (fderiv ℝ g t) := by
    have hd : c.source.MDifferentiable planeModel 𝓘(ℝ,Base) :=
      ⟨c.source_smooth.mdifferentiableOn (by simp),c.source_inverse_smooth.mdifferentiableOn (by simp)⟩
    rw [← mfderiv_eq_fderiv,mfderiv_comp t (hcc.mdifferentiableAt (by simp))
      (hPc.mdifferentiableAt (by simp))]
    exact (hd.mfderiv_injective hPtS).comp (P.regular t (P.interval_subset ht))
  have hnear : ∀ᶠ u in 𝓝 t, P.curve u ∈ V := hPc.continuousAt.eventually (hV.mem_nhds (hPt ▸ hpV))
  have he : (fun u => g u 0) =ᶠ[𝓝[Icc P.start P.finish] t] fun _ => (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with u hu huV
    exact (haxis u hu huV).2
  have hd0 : HasDerivAt (fun u => g u 0) (deriv g t 0) t :=
    (ContinuousLinearMap.proj (0:Fin 2) : Base →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hgd.hasDerivAt
  have hz : deriv g t 0 = 0 := hd0.deriv.symm.trans
    (deriv_zero_of_interval_germ P.start_lt_finish ht hd0.differentiableAt he)
  have hn : deriv g t 1 ≠ 0 := by
    intro hn
    have hgz : deriv g t = 0 := by
      ext i
      fin_cases i
      · exact hz
      · exact hn
    have h01 : fderiv ℝ g t 1 = fderiv ℝ g t 0 := by
      rw [fderiv_apply_one_eq_deriv,hgz,map_zero]
    have h := hgi h01
    norm_num at h
  have hstd : HasDerivAt (standardCrosscap ∘ g) 0 t := by
    have hh := (standardCrosscap_hasFDerivAt (g t)).comp_hasDerivAt t hgd.hasDerivAt
    have hval : standardCrosscapDerivative (g t) (deriv g t) = 0 := by
      rw [hg0]
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [standardCrosscapDerivative]
      · simpa [standardCrosscapDerivative] using hz
    exact hval ▸ hh
  have htarget := (c.target_smooth.differentiable (by simp) (standardCrosscap (g t))).hasFDerivAt.comp_hasDerivAt t hstd
  have hmatch : f ∘ P.curve =ᶠ[𝓝 t] c.target ∘ (standardCrosscap ∘ g) := by
    filter_upwards [hPc.continuousAt.eventually (c.source.open_source.mem_nhds hPtS)] with u hu
    exact c.model_eq (P.curve u) hu
  refine ⟨hz,hn,?_⟩
  rw [hmatch.deriv_eq,htarget.deriv,map_zero]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
theorem crosscap_axis_start_germ (c : SurfaceCrosscapCoordinates f p)
    (P : SmoothCompactArc planeModel M) (hPs : P.curve P.start = p)
    {V : Set M} (hV : IsOpen V) (hpV : p ∈ V)
    (haxis : ∀ u ∈ Icc P.start P.finish, P.curve u ∈ V →
      P.curve u ∈ c.source.source ∧ c.source (P.curve u) 0 = 0) :
    ∃ (R : SmoothCompactArc planeModel M) (e : ℝ ≃ₜ ℝ),
      R.start = P.start ∧ R.finish = P.finish ∧
      EqOn R.curve P.curve (Icc P.start P.finish) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e P.start = 0 ∧
      R.curve =ᶠ[𝓝 P.start] c.axisCurve ∘ e ∧
      R.curve =ᶠ[𝓝 P.finish] P.curve := by
  let g : ℝ → Base := c.source ∘ P.curve
  let h : ℝ → ℝ := fun t => g t 1
  let U := P.domain ∩ P.curve ⁻¹' c.source.source
  have hU : IsOpen U := P.smooth.continuousOn.isOpen_inter_preimage
    P.domain_open c.source.open_source
  have hsP := P.interval_subset (left_mem_Icc.mpr P.start_lt_finish.le)
  have hsU : P.start ∈ U := ⟨hsP,hPs ▸ c.source_mem⟩
  have hg : ContDiffOn ℝ ∞ g U := (c.source_smooth.comp
    (P.smooth.mono inter_subset_left) (fun _ ht => ht.2)).contDiffOn
  have hh : ContDiffOn ℝ ∞ h U := (contDiff_apply ℝ ℝ (1:Fin 2)).comp_contDiffOn hg
  have hgd := (hg.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)
  have hd1 : HasDerivAt h (deriv g P.start 1) P.start :=
    (ContinuousLinearMap.proj (1:Fin 2) : Base →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt P.start hgd.hasDerivAt
  have hn : deriv h P.start ≠ 0 := by
    rw [hd1.deriv]
    exact (smooth_crosscap_axis_tangent c P (left_mem_Icc.mpr P.start_lt_finish.le)
      hPs hV hpV haxis).2.1
  obtain ⟨e,hes,hei,_,he⟩ := nonzero_local_germ_diffeomorphism hU hh hsU hn
  have he0 : e P.start = 0 := by
    rw [he.eq_of_nhds]
    change c.source (P.curve P.start) 1 = 0
    rw [hPs,c.source_center]
    rfl
  obtain ⟨A,hA,h0A,hAs,hAr,_,_⟩ := c.axis_curve
  let G : ℝ → M := c.axisCurve ∘ e
  let B := e ⁻¹' A
  have hB : IsOpen B := hA.preimage e.continuous
  have hsB : P.start ∈ B := by change e P.start ∈ A; rwa [he0]
  have hGs : ContMDiffOn 𝓘(ℝ) planeModel ∞ G B :=
    hAs.comp hes.contMDiff.contMDiffOn (fun _ ht => ht)
  have hGr : ∀ t ∈ B, Function.Injective (mfderiv 𝓘(ℝ) planeModel G t) := by
    intro t ht
    exact regular_curve_reparameterization e hes hei
      (hAs.contMDiffAt (hA.mem_nhds ht)) (hAr _ ht)
  obtain ⟨W,hEq,hW,hsW⟩ := eventually_nhds_iff.mp he
  let D := P.domain ∩ P.curve ⁻¹' V
  have hD : IsOpen D := P.smooth.continuousOn.isOpen_inter_preimage P.domain_open hV
  have hsD : P.start ∈ D := ⟨hsP,by change P.curve P.start ∈ V; rwa [hPs]⟩
  let O := (B ∩ W) ∩ D
  have hO : IsOpen O := (hB.inter hW).inter hD
  have hsO : P.start ∈ O := ⟨⟨hsB,hsW⟩,hsD⟩
  have hGP : EqOn G P.curve (O ∩ Icc P.start P.finish) := by
    intro t ht
    change c.axisCurve (e t) = P.curve t
    rw [hEq t ht.1.1.2]
    exact c.axisCurve_coordinate (haxis t ht.2 ht.1.2.2).1 (haxis t ht.2 ht.1.2.2).2
  obtain ⟨R,hRs,hRf,hRP,hRG,hRPf⟩ := P.replace_start_germ hO hsO
    (hGs.mono (fun _ ht => ht.1.1)) (fun t ht => hGr t ht.1.1) hGP
  exact ⟨R,e,hRs,hRf,hRP,hes,hei,he0,hRG,hRPf⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {q : M}
theorem crosscap_axis_finish_germ (c : SurfaceCrosscapCoordinates f q)
    (P : SmoothCompactArc planeModel M) (hPf : P.curve P.finish = q)
    {V : Set M} (hV : IsOpen V) (hqV : q ∈ V)
    (haxis : ∀ u ∈ Icc P.start P.finish, P.curve u ∈ V →
      P.curve u ∈ c.source.source ∧ c.source (P.curve u) 0 = 0) :
    ∃ (R : SmoothCompactArc planeModel M) (e : ℝ ≃ₜ ℝ),
      R.start = P.start ∧ R.finish = P.finish ∧
      EqOn R.curve P.curve (Icc P.start P.finish) ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ e P.finish = 0 ∧
      R.curve =ᶠ[𝓝 P.finish] c.axisCurve ∘ e ∧
      R.curve =ᶠ[𝓝 P.start] P.curve := by
  obtain ⟨S,hSs,hSf,_,hSc,_⟩ := P.reverse_arc
  have hSstart : S.curve S.start = q := by rw [hSc,hSs]; simpa using hPf
  have hSaxis : ∀ u ∈ Icc S.start S.finish, S.curve u ∈ V →
      S.curve u ∈ c.source.source ∧ c.source (S.curve u) 0 = 0 := by
    intro u hu hUV
    rw [hSs,hSf] at hu
    rw [hSc] at hUV ⊢
    exact haxis (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩ hUV
  obtain ⟨T,e,hTs,hTf,hTS,hes,hei,he0,hTe,hTSf⟩ :=
    crosscap_axis_start_germ c S hSstart hV hqV hSaxis
  obtain ⟨R,hRs,hRf,_,hRc,_⟩ := T.reverse_arc
  let E := (Homeomorph.neg ℝ).trans e
  have hEs : ContDiff ℝ ∞ E := hes.comp contDiff_neg
  have hEi : ContDiff ℝ ∞ E.symm := contDiff_neg.comp hei
  have hEs0 : E P.finish = 0 := by
    change e (-P.finish) = 0
    rwa [hSs] at he0
  have hRS : R.start = P.start := by rw [hRs,hTf,hSf,neg_neg]
  have hRF : R.finish = P.finish := by rw [hRf,hTs,hSs,neg_neg]
  have hRP : EqOn R.curve P.curve (Icc P.start P.finish) := by
    intro u hu
    have hneg : -u ∈ Icc S.start S.finish := by rw [hSs,hSf]; constructor <;> linarith [hu.1,hu.2]
    rw [hRc]
    dsimp only
    rw [hTS hneg,hSc]
    simp only [neg_neg]
  have hnFinish : Tendsto (fun u : ℝ => -u) (𝓝 P.finish) (𝓝 S.start) := by
    rw [hSs]
    exact continuous_neg.continuousAt
  have hnStart : Tendsto (fun u : ℝ => -u) (𝓝 P.start) (𝓝 S.finish) := by
    rw [hSf]
    exact continuous_neg.continuousAt
  have hRgerm : R.curve =ᶠ[𝓝 P.finish] c.axisCurve ∘ E := by
    filter_upwards [hnFinish.eventually hTe] with u hu
    rw [hRc]
    exact hu
  have hRold : R.curve =ᶠ[𝓝 P.start] P.curve := by
    filter_upwards [hnStart.eventually hTSf] with u hu
    rw [hRc]
    dsimp only
    rw [hu,hSc]
    simp only [neg_neg]
  exact ⟨R,E,hRS,hRF,hRP,hEs,hEi,hEs0,hRgerm,hRold⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p q : M}
theorem crosscap_axis_endpoint_germs (cp : SurfaceCrosscapCoordinates f p)
    (cq : SurfaceCrosscapCoordinates f q) (P : SmoothCompactArc planeModel M)
    (hPs : P.curve P.start = p) (hPf : P.curve P.finish = q)
    {V W : Set M} (hV : IsOpen V) (hpV : p ∈ V) (hW : IsOpen W) (hqW : q ∈ W)
    (hleft : ∀ u ∈ Icc P.start P.finish, P.curve u ∈ V →
      P.curve u ∈ cp.source.source ∧ cp.source (P.curve u) 0 = 0)
    (hright : ∀ u ∈ Icc P.start P.finish, P.curve u ∈ W →
      P.curve u ∈ cq.source.source ∧ cq.source (P.curve u) 0 = 0) :
    ∃ (R : SmoothCompactArc planeModel M) (e₀ e₁ : ℝ ≃ₜ ℝ),
      R.start = P.start ∧ R.finish = P.finish ∧
      EqOn R.curve P.curve (Icc P.start P.finish) ∧
      ContDiff ℝ ∞ e₀ ∧ ContDiff ℝ ∞ e₀.symm ∧ e₀ P.start = 0 ∧
      ContDiff ℝ ∞ e₁ ∧ ContDiff ℝ ∞ e₁.symm ∧ e₁ P.finish = 0 ∧
      R.curve =ᶠ[𝓝 P.start] cp.axisCurve ∘ e₀ ∧
      R.curve =ᶠ[𝓝 P.finish] cq.axisCurve ∘ e₁ := by
  obtain ⟨Q,e₀,hQs,hQf,hQP,h₀s,h₀i,h₀0,hQe,_⟩ := crosscap_axis_start_germ cp P hPs hV hpV hleft
  have hQq : Q.curve Q.finish = q := by
    rw [hQf,hQP (right_mem_Icc.mpr P.start_lt_finish.le),hPf]
  have hQright : ∀ u ∈ Icc Q.start Q.finish, Q.curve u ∈ W →
      Q.curve u ∈ cq.source.source ∧ cq.source (Q.curve u) 0 = 0 := by
    intro u hu huW
    rw [hQs,hQf] at hu
    rw [hQP hu] at huW ⊢
    exact hright u hu huW
  obtain ⟨R,e₁,hRs,hRf,hRQ,h₁s,h₁i,h₁0,hRe,hRold⟩ := crosscap_axis_finish_germ cq Q hQq hW hqW hQright
  have hRP : EqOn R.curve P.curve (Icc P.start P.finish) := by
    intro u hu
    have huQ : u ∈ Icc Q.start Q.finish := by rwa [hQs,hQf]
    exact (hRQ huQ).trans (hQP hu)
  refine ⟨R,e₀,e₁,hRs.trans hQs,hRf.trans hQf,hRP,h₀s,h₀i,h₀0,h₁s,h₁i,?_,?_,?_⟩
  · rwa [hQf] at h₁0
  · rw [hQs] at hRold
    exact hRold.trans hQe
  · rwa [hQf] at hRe
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Topology unitInterval
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M] [T2Space M]
theorem prepared_smooth_crosscap_arc {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hfin : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (hsimple : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∀ q, f q = f p → q = p)
    (hrep : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
        p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
        f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
        surfaceDirection φ b (chart q p,t) = 0 ∧
        Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)))
    (p : M) (hp : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)) :
    ∃ (q : M) (cp : SurfaceCrosscapCoordinates f p) (cq : SurfaceCrosscapCoordinates f q)
      (P : SmoothCompactArc planeModel M) (V W : Set M),
      q ≠ p ∧ ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f q) ∧
      IsOpen V ∧ p ∈ V ∧ IsOpen W ∧ q ∈ W ∧
      P.curve P.start = p ∧ P.curve P.finish = q ∧
      (∀ t ∈ Ioo P.start P.finish,
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (P.curve t))) ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ V →
        P.curve t ∈ cp.source.source ∧ cp.source (P.curve t) 0 = 0) ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ W →
        P.curve t ∈ cq.source.source ∧ cq.source (P.curve t) 0 = 0) := by
  obtain ⟨q,hqp,hq,Γ,hΓ,heq,hgood⟩ := simple_prepared_crosscap_ordered_arc hf hfin hreg hsimple hrep p hp
  have hcoords (x : M) (hx : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) :
      Nonempty (SurfaceCrosscapCoordinates f x) := by
    obtain ⟨c,φ,b,t,hxc,hφ,he,hz,hR⟩ := hrep x hx
    obtain ⟨C,T,hxC,hCx,h0T,hT0,hCS,hCI,hTS,hTI,hmodel⟩ :=
      surface_crosscap_normal_form f x c hxc hφ he b t hz hR
    exact ⟨⟨C,T,hxC,hCx,h0T,hT0,hCS,hCI,hTS,hTI,
      fun y hy => (hmodel y hy).1,fun y hy => (hmodel y hy).2⟩⟩
  let cp := (hcoords p hp).some
  let cq := (hcoords q hq).some
  obtain ⟨P,V,W,h⟩ := smooth_crosscap_source_geometry hf hreg cp cq hp hq Γ.continuous
    hΓ.injective Γ.source Γ.target heq hgood (hsimple p hp) (hsimple q hq)
  exact ⟨q,cp,cq,P,V,W,hqp,hq,h⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M]
public structure CrosscapConnectingArc (f : M → ProjectionTarget 3) (p q : M) where
  left : SurfaceCrosscapCoordinates f p
  right : SurfaceCrosscapCoordinates f q
  arc : SmoothCompactArc planeModel M
  source : arc.curve arc.start = p
  target : arc.curve arc.finish = q
  regular : ∀ t ∈ Ioo arc.start arc.finish,
    Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (arc.curve t))
  leftParameter : ℝ ≃ₜ ℝ
  rightParameter : ℝ ≃ₜ ℝ
  left_smooth : ContDiff ℝ ∞ leftParameter
  left_inverse_smooth : ContDiff ℝ ∞ leftParameter.symm
  right_smooth : ContDiff ℝ ∞ rightParameter
  right_inverse_smooth : ContDiff ℝ ∞ rightParameter.symm
  left_zero : leftParameter arc.start = 0
  right_zero : rightParameter arc.finish = 0
  left_germ : arc.curve =ᶠ[𝓝 arc.start] left.axisCurve ∘ leftParameter
  right_germ : arc.curve =ᶠ[𝓝 arc.finish] right.axisCurve ∘ rightParameter
theorem exists_crosscap_connecting_arc [CompactSpace M] {f : M → ProjectionTarget 3}
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (hfin : {p | ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)}.Finite)
    (hreg : ∀ x y, x ≠ y → f x = f y → Function.Surjective (surfacePairDerivative f x y))
    (hsimple : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∀ q, f q = f p → q = p)
    (hrep : ∀ p, ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p) →
      ∃ (q : M) (φ : Base → ProjectionTarget 3) (b : Bool) (t : ℝ),
        p ∈ (chart q).source ∧ ContDiff ℝ ∞ φ ∧
        f =ᶠ[𝓝 p] (centeredSurfaceTaylor φ (chart q p)) ∘ chart q ∧
        surfaceDirection φ b (chart q p,t) = 0 ∧
        Function.Bijective (fderiv ℝ (surfaceDirection φ b) (chart q p,t)))
    (p : M) (hp : ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p)) :
    ∃ q : M, q ≠ p ∧ ¬ Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f q) ∧
      Nonempty (CrosscapConnectingArc f p q) := by
  obtain ⟨q,cp,cq,P,V,W,hqp,hq,hV,hpV,hW,hqW,hPs,hPf,hPr,hleft,hright⟩ :=
    prepared_smooth_crosscap_arc hf hfin hreg hsimple hrep p hp
  obtain ⟨R,e₀,e₁,hRs,hRf,hRP,h₀s,h₀i,h₀0,h₁s,h₁i,h₁0,hleft',hright'⟩ :=
    crosscap_axis_endpoint_germs cp cq P hPs hPf hV hpV hW hqW hleft hright
  refine ⟨q,hqp,hq,⟨⟨cp,cq,R,?_,?_,?_,e₀,e₁,h₀s,h₀i,h₁s,h₁i,?_,?_,?_,?_⟩⟩⟩
  · rw [hRs,hRP (left_mem_Icc.mpr P.start_lt_finish.le),hPs]
  · rw [hRf,hRP (right_mem_Icc.mpr P.start_lt_finish.le),hPf]
  · intro t ht
    rw [hRs,hRf] at ht
    rw [hRP ⟨ht.1.le,ht.2.le⟩]
    exact hPr t ht
  · rwa [hRs]
  · rwa [hRf]
  · rwa [hRs]
  · rwa [hRf]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
theorem source_arc_chart (P : SmoothCompactArc planeModel M) :
    ∃ (c : OpenPartialHomeomorph M Base) (δ : ℝ), 0 < δ ∧
      ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ c.source ∧ c (P.curve t) = ![0,t]) ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (P.start-δ) (P.finish+δ), (![x,t] : Base) ∈ c.target) := by
  let : Nonempty M := ⟨P.curve P.start⟩
  obtain ⟨F,hF,hFP⟩ := smooth_arc_parameter_extension P
  obtain ⟨c,hc⟩ := compact_arc_time_chart P hF hFP
  have haxis : ∀ t ∈ Icc P.start P.finish,
      P.curve t ∈ c.coord.source ∧ c.coord (P.curve t) = ![0,t] := by
    intro t ht
    change t ∈ {s : ℝ | P.curve s ∈ c.coord.source ∧ c.coord (P.curve s) = ![0,s]}
    exact mem_of_mem_nhdsWithin ht (hc t ht)
  obtain ⟨δ,hδ,hrect⟩ := compact_axis_rectangle P.start_lt_finish.le c.coord.open_target (by
    intro t ht
    rw [← (haxis t ht).2]
    exact c.coord.map_source (haxis t ht).1)
  exact ⟨c.coord,δ,hδ,c.smooth,c.inverse_smooth,haxis,hrect⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem source_map_representative (P : SmoothCompactArc planeModel M)
    {f : M → V} (hf : ContMDiff planeModel 𝓘(ℝ,V) ∞ f) :
    ∃ (c : OpenPartialHomeomorph M Base) (δ : ℝ) (φ : Base → V) (U : Set Base),
      0 < δ ∧ ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target ∧
      ContDiff ℝ ∞ φ ∧ IsOpen U ∧ U ⊆ c.target ∧ EqOn φ (f ∘ c.symm) U ∧
      (∀ t ∈ Icc P.start P.finish, P.curve t ∈ c.source ∧ c (P.curve t) = ![0,t]) ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (P.start-δ) (P.finish+δ), (![x,t] : Base) ∈ U) := by
  obtain ⟨c,δ,hδ,hcs,hci,haxis,hrect⟩ := source_arc_chart P
  let T : ℝ × ℝ → Base := fun z => ![z.1,z.2]
  have hT : Continuous T := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let K := T '' (Icc (-δ) δ ×ˢ Icc (P.start-δ) (P.finish+δ))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hT
  have hKt : K ⊆ c.target := by
    rintro x ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact hrect s hs t ht
  have hlocal : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    (hf.comp_contMDiffOn hci).contDiffOn
  obtain ⟨U,hU,hKU,hUt,φ,hφ,hEq⟩ :=
    CollarVelocity.compact_smooth_extension hK c.open_target hKt hlocal
  refine ⟨c,δ,φ,U,hδ,hcs,hci,hφ,hU,hUt,hEq,haxis,?_⟩
  intro x hx t ht
  exact hKU ⟨(x,t),⟨hx,ht⟩,rfl⟩
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem coordinate_representative_immersion_iff (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target)
    {f : M → V} (hf : ContMDiff planeModel 𝓘(ℝ,V) ∞ f)
    {φ : Base → V} {U : Set Base} (hU : IsOpen U) (hUt : U ⊆ c.target)
    (hEq : EqOn φ (f ∘ c.symm) U) {x : Base} (hx : x ∈ U) :
    Function.Injective (fderiv ℝ φ x) ↔
      Function.Injective (mfderiv planeModel 𝓘(ℝ,V) f (c.symm x)) := by
  have hcD : c.symm.MDifferentiable 𝓘(ℝ,Base) planeModel :=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hbij := hcD.mfderiv_bijective (hUt hx)
  rw [(hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,← mfderiv_eq_fderiv,
    mfderiv_comp x (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt (hUt hx))]
  change Function.Injective ((mfderiv planeModel 𝓘(ℝ,V) f (c.symm x)) ∘
    (mfderiv 𝓘(ℝ,Base) planeModel c.symm x)) ↔ _
  constructor
  · intro h v w hvw
    obtain ⟨v',rfl⟩ := hbij.2 v
    obtain ⟨w',rfl⟩ := hbij.2 w
    exact congrArg (mfderiv 𝓘(ℝ,Base) planeModel c.symm x) (h hvw)
  · intro h
    exact h.comp hbij.1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma coordinate_axis_derivative (P : SmoothCompactArc planeModel M)
    (c : OpenPartialHomeomorph M Base) {f : M → V}
    (hf : ContMDiff planeModel 𝓘(ℝ,V) ∞ f) {φ : Base → V}
    (hφ : ContDiff ℝ ∞ φ) {U : Set Base} (hEq : EqOn φ (f ∘ c.symm) U)
    (haxis : ∀ t ∈ Icc P.start P.finish,
      P.curve t ∈ c.source ∧ c (P.curve t) = ![0,t])
    (hUaxis : ∀ t ∈ Icc P.start P.finish, (![0,t] : Base) ∈ U)
    {t : ℝ} (ht : t ∈ Icc P.start P.finish) :
    fderiv ℝ φ (![0,t] : Base) (![0,1] : Base) = deriv (f ∘ P.curve) t := by
  have heq : EqOn (φ ∘ crosscapAxis) (f ∘ P.curve) (Icc P.start P.finish) := by
    intro s hs
    rw [Function.comp_apply,crosscapAxis_apply,hEq (hUaxis s hs)]
    change f (c.symm (![0,s] : Base)) = f (P.curve s)
    rw [← (haxis s hs).2,c.left_inv (haxis s hs).1]
  have hD := ((hφ.differentiable (by simp) (crosscapAxis t)).hasFDerivAt).comp_hasDerivAt t
    crosscapAxis.hasFDerivAt.hasDerivAt
  have hD' := hD.hasDerivWithinAt.congr_of_mem (fun s hs => (heq hs).symm) ht
  have hfD := ((hf.contMDiffAt.comp t
    (P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht)))).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hd := ((uniqueDiffOn_Icc P.start_lt_finish) t ht).eq_deriv (Icc P.start P.finish)
    hfD.hasDerivWithinAt hD'
  simpa only [crosscapAxis_apply] using hd.symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f : M → ProjectionTarget 3} {p : M}
lemma crosscap_axis_image_velocity (c : SurfaceCrosscapCoordinates f p)
    {γ : ℝ → M} {a : ℝ} (e : ℝ → ℝ) (he : ContDiff ℝ ∞ e) (he0 : e a = 0)
    (hγ : γ =ᶠ[𝓝 a] c.axisCurve ∘ e) : deriv (f ∘ γ) a = 0 := by
  have heD := (he.differentiable (by simp) a).hasDerivAt
  have haD := crosscapAxis.hasFDerivAt.comp_hasDerivAt a heD
  have hstd := (standardCrosscap_hasFDerivAt (crosscapAxis (e a))).comp_hasDerivAt a haD
  have hz : standardCrosscapDerivative (crosscapAxis (e a))
      (crosscapAxis (deriv e a)) = 0 := by
    rw [he0,map_zero]
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [standardCrosscapDerivative,crosscapAxis_apply]
    · simp [standardCrosscapDerivative,crosscapAxis_apply]
  rw [hz] at hstd
  have htar := (c.target_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hstd
  have h0 : (0:Base) ∈ c.source.target := by
    rw [← c.source_center]
    exact c.source.map_source c.source_mem
  have hnear : ∀ᶠ t in 𝓝 a, crosscapAxis (e t) ∈ c.source.target := by
    apply (c.source.open_target.preimage (crosscapAxis.continuous.comp he.continuous)).mem_nhds
    change crosscapAxis (e a) ∈ c.source.target
    rw [he0,map_zero]
    exact h0
  have hEq : f ∘ γ =ᶠ[𝓝 a] c.target ∘ (standardCrosscap ∘ (crosscapAxis ∘ e)) := by
    filter_upwards [hγ,hnear] with t ht htS
    have hm := c.model_eq (c.source.symm (crosscapAxis (e t))) (c.source.map_target htS)
    rw [c.source.right_inv htS] at hm
    simpa only [Function.comp_apply,ht,SurfaceCrosscapCoordinates.axisCurve] using hm
  rw [hEq.deriv_eq]
  exact htar.deriv.trans (map_zero _)
lemma CrosscapConnectingArc.endpoint_image_velocity [T2Space M]
    {q : M} (A : CrosscapConnectingArc f p q) :
    deriv (f ∘ A.arc.curve) A.arc.start = 0 ∧
      deriv (f ∘ A.arc.curve) A.arc.finish = 0 :=
  ⟨crosscap_axis_image_velocity A.left A.leftParameter A.left_smooth A.left_zero A.left_germ,
    crosscap_axis_image_velocity A.right A.rightParameter A.right_smooth A.right_zero A.right_germ⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f : M → ProjectionTarget 3} {p : M}
lemma SurfaceCrosscapCoordinates.derivative_ne_zero (c : SurfaceCrosscapCoordinates f p)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f p ≠ 0 := by
  intro hzero
  have h0 : (0:Base) ∈ c.source.target := by
    rw [← c.source_center]
    exact c.source.map_source c.source_mem
  have hinv : c.source.symm 0 = p := by
    rw [← c.source_center,c.source.left_inv c.source_mem]
  have hstd0 : standardCrosscap (0:Base) = 0 := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [standardCrosscap]
    · simp [standardCrosscap]
  have heq : f ∘ c.source.symm =ᶠ[𝓝 (0:Base)] c.target ∘ standardCrosscap := by
    filter_upwards [c.source.open_target.mem_nhds h0] with x hx
    have h := c.model_eq (c.source.symm x) (c.source.map_target hx)
    rwa [c.source.right_inv hx] at h
  have hcomp0 : fderiv ℝ (f ∘ c.source.symm) 0 = 0 := by
    rw [← mfderiv_eq_fderiv,mfderiv_comp 0 (hf.mdifferentiable (by simp) _)
      ((c.source_inverse_smooth.contMDiffAt (c.source.open_target.mem_nhds h0)).mdifferentiableAt (by simp)),
      ]
    have hz : mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f (c.source.symm 0) = 0 :=
      hinv.symm ▸ hzero
    rw [hz]
    exact ContinuousLinearMap.zero_comp _
  have htD : c.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,ProjectionTarget 3) :=
    ⟨c.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      c.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htI : Function.Injective (fderiv ℝ c.target 0) := by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_injective c.target_mem
  have hv := congrArg (fun L : Base →L[ℝ] ProjectionTarget 3 => L (![1,0] : Base))
    (heq.fderiv_eq.symm.trans hcomp0)
  rw [fderiv_comp 0 (c.target_smooth.differentiable (by simp) _)
    (standardCrosscap_hasFDerivAt 0).differentiableAt,
    (standardCrosscap_hasFDerivAt 0).fderiv,hstd0] at hv
  have hval : standardCrosscapDerivative 0 (![1,0] : Base) = (0,1) := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [standardCrosscapDerivative]
    · simp [standardCrosscapDerivative]
  change fderiv ℝ c.target 0 (standardCrosscapDerivative 0 (![1,0] : Base)) = 0 at hv
  rw [hval] at hv
  have hh := htI (hv.trans (map_zero _).symm)
  have hs := congrArg Prod.snd hh
  norm_num at hs
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma horizontal_ne_zero_of_vertical_zero (L : Base →L[ℝ] V)
    (hL : L ≠ 0) (hv : L (![0,1] : Base) = 0) : L (![1,0] : Base) ≠ 0 := by
  intro hh
  apply hL
  ext x
  have hx : x = (x 0) • (![1,0] : Base) + (x 1) • (![0,1] : Base) := by
    ext i
    fin_cases i <;> simp
  rw [hx,map_add,map_smul,map_smul,hh,hv]
  simp
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma coordinate_representative_derivative_ne_zero (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target)
    {f : M → V} (hf : ContMDiff planeModel 𝓘(ℝ,V) ∞ f)
    {φ : Base → V} {U : Set Base} (hU : IsOpen U) (hUt : U ⊆ c.target)
    (hEq : EqOn φ (f ∘ c.symm) U) {x : Base} (hx : x ∈ U)
    (hn : mfderiv planeModel 𝓘(ℝ,V) f (c.symm x) ≠ 0) : fderiv ℝ φ x ≠ 0 := by
  intro hz
  apply hn
  have hcD : c.symm.MDifferentiable 𝓘(ℝ,Base) planeModel :=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hsur := (hcD.mfderiv_bijective (hUt hx)).2
  rw [(hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,← mfderiv_eq_fderiv,
    mfderiv_comp x (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt (hUt hx))] at hz
  ext v
  obtain ⟨w,rfl⟩ := hsur v
  exact congrArg (fun L => L w) hz
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f : M → ProjectionTarget 3} {p q : M}
public structure CrosscapCoordinateStrip (A : CrosscapConnectingArc f p q) where
  chart : OpenPartialHomeomorph M Base
  width : ℝ
  width_pos : 0 < width
  chart_smooth : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ chart.symm chart.target
  model : Base → ProjectionTarget 3
  model_smooth : ContDiff ℝ ∞ model
  domain : Set Base
  domain_open : IsOpen domain
  domain_target : domain ⊆ chart.target
  model_eq : EqOn model (f ∘ chart.symm) domain
  axis : ∀ t ∈ Icc A.arc.start A.arc.finish,
    A.arc.curve t ∈ chart.source ∧ chart (A.arc.curve t) = ![0,t]
  rectangle : ∀ x ∈ Icc (-width) width,
    ∀ t ∈ Icc (A.arc.start-width) (A.arc.finish+width), (![x,t] : Base) ∈ domain
  transverse : ∀ t ∈ Icc A.arc.start A.arc.finish,
    fderiv ℝ model (![0,t] : Base) (![1,0] : Base) ≠ 0
  interior_regular : ∀ t ∈ Ioo A.arc.start A.arc.finish,
    Function.Injective (fderiv ℝ model (![0,t] : Base))
  left_vertical : fderiv ℝ model (![0,A.arc.start] : Base) (![0,1] : Base) = 0
  right_vertical : fderiv ℝ model (![0,A.arc.finish] : Base) (![0,1] : Base) = 0
theorem exists_crosscap_coordinate_strip
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    (A : CrosscapConnectingArc f p q) : Nonempty (CrosscapCoordinateStrip A) := by
  obtain ⟨c,δ,φ,U,hδ,hcs,hci,hφ,hU,hUt,hEq,haxis,hrect⟩ := source_map_representative A.arc hf
  have hUaxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U := by
    intro t ht
    apply hrect 0 ⟨by linarith,by linarith⟩ t
    constructor <;> linarith [ht.1,ht.2]
  have hrecover : ∀ t ∈ Icc A.arc.start A.arc.finish, c.symm (![0,t] : Base) = A.arc.curve t := by
    intro t ht
    rw [← (haxis t ht).2,c.left_inv (haxis t ht).1]
  have hleft : fderiv ℝ φ (![0,A.arc.start] : Base) (![0,1] : Base) = 0 :=
    (coordinate_axis_derivative A.arc c hf hφ hEq haxis hUaxis
      (left_mem_Icc.mpr A.arc.start_lt_finish.le)).trans A.endpoint_image_velocity.1
  have hright : fderiv ℝ φ (![0,A.arc.finish] : Base) (![0,1] : Base) = 0 :=
    (coordinate_axis_derivative A.arc c hf hφ hEq haxis hUaxis
      (right_mem_Icc.mpr A.arc.start_lt_finish.le)).trans A.endpoint_image_velocity.2
  have hregular : ∀ t ∈ Ioo A.arc.start A.arc.finish,
      Function.Injective (fderiv ℝ φ (![0,t] : Base)) := by
    intro t ht
    apply (coordinate_representative_immersion_iff c hcs hci hf hU hUt hEq (hUaxis t ⟨ht.1.le,ht.2.le⟩)).mpr
    rw [hrecover t ⟨ht.1.le,ht.2.le⟩]
    exact A.regular t ht
  refine ⟨⟨c,δ,hδ,hcs,hci,φ,hφ,U,hU,hUt,hEq,haxis,hrect,?_,hregular,hleft,hright⟩⟩
  intro t ht
  by_cases hl : t = A.arc.start
  · subst t
    apply horizontal_ne_zero_of_vertical_zero _ ?_ hleft
    apply coordinate_representative_derivative_ne_zero c hcs hci hf hU hUt hEq (hUaxis _ ht)
    rw [hrecover _ ht,A.source]
    exact A.left.derivative_ne_zero hf
  · by_cases hr : t = A.arc.finish
    · subst t
      apply horizontal_ne_zero_of_vertical_zero _ ?_ hright
      apply coordinate_representative_derivative_ne_zero c hcs hci hf hU hUt hEq (hUaxis _ ht)
      rw [hrecover _ ht,A.target]
      exact A.right.derivative_ne_zero hf
    · have hreg := hregular t ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),lt_of_le_of_ne ht.2 hr⟩
      intro hz
      have hh := hreg (hz.trans (map_zero _).symm)
      have h0 := congrFun hh 0
      norm_num at h0
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
public def CrosscapCoordinateStrip.transverseVector (S : CrosscapCoordinateStrip A) (t : ℝ) : Fin 3 → ℝ :=
  EuclideanSpace.equiv (Fin 3) ℝ (fderiv ℝ S.model (crosscapAxis t) (![1,0] : Base))
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma CrosscapCoordinateStrip.transverseVector_smooth (S : CrosscapCoordinateStrip A) :
    ContDiff ℝ ∞ S.transverseVector := by
  have hD := S.model_smooth.fderiv_right (m := ∞) (by simp)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.comp
    ((hD.comp crosscapAxis.contDiff).clm_apply contDiff_const)
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma CrosscapCoordinateStrip.transverseVector_ne_zero (S : CrosscapCoordinateStrip A)
    {t : ℝ} (ht : t ∈ Icc A.arc.start A.arc.finish) : S.transverseVector t ≠ 0 := by
  intro hz
  apply S.transverse t ht
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  simpa only [CrosscapCoordinateStrip.transverseVector,map_zero,crosscapAxis_apply] using hz
lemma curveNormalLinear_smooth {v : ℝ → Fin 3 → ℝ} (hv : ContDiff ℝ ∞ v) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun t => curveNormalLinear (v t) a) := by
  have hcross : ContDiff ℝ ∞ (fun t => v t ⨯₃ a) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  exact ((contDiff_const.smulRight hv).add contDiff_const).add (contDiff_const.smulRight hcross)
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CrosscapCoordinateStrip.exists_frame (S : CrosscapCoordinateStrip A) :
    ∃ (a : Fin 3 → ℝ) (J : Set ℝ), IsOpen J ∧ Icc A.arc.start A.arc.finish ⊆ J ∧
      ContDiff ℝ ∞ (fun t => curveNormalLinear (S.transverseVector t) a) ∧
      ∀ t ∈ J, Function.Bijective (curveNormalLinear (S.transverseVector t) a) := by
  obtain ⟨a,ha⟩ := exists_curve_transverse_vector S.transverseVector S.transverseVector_smooth
  let J := {t | S.transverseVector t ≠ 0}
  have hJ : IsOpen J := isOpen_ne.preimage S.transverseVector_smooth.continuous
  refine ⟨a,J,hJ,fun t ht => S.transverseVector_ne_zero ht,
    curveNormalLinear_smooth S.transverseVector_smooth a,?_⟩
  intro t ht
  exact curveNormalLinear_bijective ht (ha t)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma curveNormalLinear_invertible {v a : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : ∀ r : ℝ, r • v ≠ a) : (curveNormalLinear v a).IsInvertible := by
  have hb := curveNormalLinear_bijective hv ha
  exact ⟨ContinuousLinearEquiv.ofBijective (curveNormalLinear v a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),rfl⟩
lemma curveNormalLinear_inverse_velocity {v a : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : ∀ r : ℝ, r • v ≠ a) :
    (curveNormalLinear v a).inverse v = ((0 : Base),1) := by
  apply ((curveNormalLinear_invertible hv ha).inverse_apply_eq).mpr
  simp [curveNormalLinear_apply]
lemma curveNormalLinear_inverse_smooth {v : ℝ → Fin 3 → ℝ}
    (hv : ContDiff ℝ ∞ v) {a : Fin 3 → ℝ} {J : Set ℝ}
    (hn : ∀ t ∈ J, v t ≠ 0) (ha : ∀ t r : ℝ, r • v t ≠ a) :
    ContDiffOn ℝ ∞ (fun t => (curveNormalLinear (v t) a).inverse) J := by
  intro t ht
  exact ((curveNormalLinear_invertible (hn t ht) (ha t)).contDiffAt_map_inverse.comp t
    (curveNormalLinear_smooth hv a).contDiffAt).contDiffWithinAt
lemma normal_coordinates_injective_iff (L : Base →L[ℝ] (Base × ℝ))
    (hL : L (![1,0] : Base) = ((0:Base),1)) :
    Function.Injective L ↔ (L (![0,1] : Base)).1 ≠ 0 := by
  have hsplit : ∀ x : Base, L x = (x 0) • L (![1,0] : Base) + (x 1) • L (![0,1] : Base) := by
    intro x
    have hx : x = (x 0) • (![1,0] : Base) + (x 1) • (![0,1] : Base) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx]
    rw [map_add,map_smul,map_smul]
  constructor
  · intro h hz
    have hEq : L (![0,1] : Base) = L (((L (![0,1] : Base)).2) • (![1,0] : Base)) := by
      rw [map_smul,hL]
      apply Prod.ext
      · simpa using hz
      · simp
    have h0 := congrFun (h hEq) 1
    norm_num at h0
  · intro hn x y hxy
    have hd : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    rw [hsplit,hL] at hd
    have hfst := congrArg Prod.fst hd
    have h1 : (x-y) 1 = 0 := by
      have hm : (x-y) 1 • (L (![0,1] : Base)).1 = 0 := by simpa using hfst
      exact (smul_eq_zero.mp hm).resolve_right hn
    have hsnd := congrArg Prod.snd hd
    have h0 : (x-y) 0 = 0 := by simpa [h1] using hsnd
    apply sub_eq_zero.mp
    ext i
    fin_cases i
    · exact h0
    · exact h1
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def coordinateDifferential (φ : Base → ProjectionTarget 3) (x : Base) : Base →L[ℝ] (Fin 3 → ℝ) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp (fderiv ℝ φ x)
public def transverseDerivative (φ : Base → ProjectionTarget 3) (x : Base) : Fin 3 → ℝ :=
  coordinateDifferential φ x (![1,0] : Base)
public def normalDefect (φ : Base → ProjectionTarget 3) (a : Fin 3 → ℝ) (x : Base) : Base :=
  ((curveNormalLinear (transverseDerivative φ x) a).inverse
    (coordinateDifferential φ x (![0,1] : Base))).1
lemma coordinateDifferential_smooth {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (coordinateDifferential φ) :=
  contDiff_const.clm_comp (hφ.fderiv_right (m := ∞) (by simp))
lemma transverseDerivative_smooth {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (transverseDerivative φ) :=
  (coordinateDifferential_smooth hφ).clm_apply contDiff_const
lemma normalDefect_smooth {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ)
    {a : Fin 3 → ℝ} {U : Set Base}
    (hu : ∀ x ∈ U, transverseDerivative φ x ≠ 0)
    (ha : ∀ x ∈ U, ∀ r : ℝ, r • transverseDerivative φ x ≠ a) :
    ContDiffOn ℝ ∞ (normalDefect φ a) U := by
  have hu' := transverseDerivative_smooth hφ
  have hcross : ContDiff ℝ ∞ (fun x => transverseDerivative φ x ⨯₃ a) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe : ContDiff ℝ ∞ (fun x => curveNormalLinear (transverseDerivative φ x) a) :=
    ((contDiff_const.smulRight hu').add contDiff_const).add (contDiff_const.smulRight hcross)
  intro x hx
  have hI := (curveNormalLinear_invertible (hu x hx) (ha x hx)).contDiffAt_map_inverse.comp x hframe.contDiffAt
  exact (hI.clm_apply ((coordinateDifferential_smooth hφ).clm_apply contDiff_const).contDiffAt).fst.contDiffWithinAt
lemma normalDefect_immersion_iff (φ : Base → ProjectionTarget 3) (a : Fin 3 → ℝ) (x : Base)
    (hu : transverseDerivative φ x ≠ 0)
    (ha : ∀ r : ℝ, r • transverseDerivative φ x ≠ a) :
    Function.Injective (fderiv ℝ φ x) ↔ normalDefect φ a x ≠ 0 := by
  let L := (curveNormalLinear (transverseDerivative φ x) a).inverse.comp (coordinateDifferential φ x)
  have hframe := curveNormalLinear_invertible hu ha
  have hI : Function.Injective (curveNormalLinear (transverseDerivative φ x) a).inverse := by
    intro v w hvw
    have hh := congrArg (curveNormalLinear (transverseDerivative φ x) a) hvw
    simpa only [hframe.self_apply_inverse] using hh
  have hL : L (![1,0] : Base) = ((0:Base),1) := curveNormalLinear_inverse_velocity hu ha
  have hequiv : Function.Injective (fderiv ℝ φ x) ↔ Function.Injective L := by
    constructor
    · intro h v w hEq
      apply h
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      apply hI
      exact hEq
    · intro h v w hEq
      apply h
      change (curveNormalLinear (transverseDerivative φ x) a).inverse
        (EuclideanSpace.equiv (Fin 3) ℝ (fderiv ℝ φ x v)) = _
      rw [hEq]
      rfl
  exact hequiv.trans (normal_coordinates_injective_iff L hL)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def crosscapFrameHomotopy (s : ℝ) (x : Base) : Base →L[ℝ] (Base × ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight ((![s*x 1,0],1) : Base × ℝ) +
    (ContinuousLinearMap.proj 1).smulRight ((![x 0,2*x 1],0) : Base × ℝ)
lemma crosscapFrameHomotopy_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × Base => crosscapFrameHomotopy z.1 z.2) := by
  have hA : ContDiff ℝ ∞ (fun z : ℝ × Base => (![z.1*z.2 1,0] : Base)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun z : ℝ × Base => z.1*z.2 1)
      exact contDiff_fst.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)
    · exact contDiff_const
  have hB : ContDiff ℝ ∞ (fun z : ℝ × Base => (![z.2 0,2*z.2 1] : Base)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun z : ℝ × Base => z.2 0)
      exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd
    · change ContDiff ℝ ∞ (fun z : ℝ × Base => 2*z.2 1)
      exact contDiff_const.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)
  exact (contDiff_const.smulRight (hA.prodMk contDiff_const)).add
    (contDiff_const.smulRight (hB.prodMk contDiff_const))
lemma crosscapFrameHomotopy_one (x : Base) :
    crosscapFrameHomotopy 1 x = fderiv ℝ standardCrosscap x := by
  rw [(standardCrosscap_hasFDerivAt x).fderiv]
  ext v : 1
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [crosscapFrameHomotopy,standardCrosscapDerivative] <;> ring
  · simp [crosscapFrameHomotopy,standardCrosscapDerivative]
lemma crosscapFrameHomotopy_zero (x v : Base) :
    crosscapFrameHomotopy 0 x v = (v 1 • (![x 0,2*x 1] : Base),v 0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [crosscapFrameHomotopy]
  · simp [crosscapFrameHomotopy]
lemma crosscapFrameHomotopy_injective_iff (s : ℝ) (x : Base) :
    Function.Injective (crosscapFrameHomotopy s x) ↔ x ≠ 0 := by
  constructor
  · intro hi hx
    have he : crosscapFrameHomotopy s x (![0,1] : Base) =
        crosscapFrameHomotopy s x 0 := by
      subst x
      simp [crosscapFrameHomotopy]
    have hh := congrFun (hi he) 1
    norm_num at hh
  · intro hx u v he
    have h0 : u 0 = v 0 := by
      have h := congrArg Prod.snd he
      simpa [crosscapFrameHomotopy] using h
    have h1 : s*x 1*u 0+x 0*u 1 = s*x 1*v 0+x 0*v 1 := by
      have h := congrFun (congrArg Prod.fst he) 0
      simpa [crosscapFrameHomotopy,mul_comm,mul_left_comm,mul_assoc] using h
    have h2 : (2*x 1)*u 1 = (2*x 1)*v 1 := by
      have h := congrFun (congrArg Prod.fst he) 1
      simpa [crosscapFrameHomotopy,mul_comm,mul_left_comm,mul_assoc] using h
    have huv : u 1 = v 1 := by
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro h
          apply hx
          ext i
          fin_cases i
          · exact hx0
          · exact h
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx1) h2
      · rw [h0] at h1
        exact mul_left_cancel₀ hx0 (add_left_cancel h1)
    ext i
    fin_cases i
    · exact h0
    · exact huv
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def normalPlaneFrame (w : Base) : Base →L[ℝ] (Base × ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight ((0,1) : Base × ℝ) +
    (ContinuousLinearMap.proj 1).smulRight (w,0)
lemma normalPlaneFrame_apply (w v : Base) :
    normalPlaneFrame w v = (v 1 • w,v 0) := by
  apply Prod.ext <;> simp [normalPlaneFrame]
lemma normalPlaneFrame_smooth : ContDiff ℝ ∞ normalPlaneFrame := by
  exact contDiff_const.add (contDiff_const.smulRight (contDiff_id.prodMk contDiff_const))
lemma normalPlaneFrame_injective_iff (w : Base) :
    Function.Injective (normalPlaneFrame w) ↔ w ≠ 0 := by
  constructor
  · intro hi hw
    have he : normalPlaneFrame w (![0,1] : Base) = normalPlaneFrame w 0 := by
      simp [hw,normalPlaneFrame_apply]
    have hh := congrFun (hi he) 1
    norm_num at hh
  · intro hw u v he
    have h0 : u 0 = v 0 := by simpa only [normalPlaneFrame_apply] using congrArg Prod.snd he
    have hn : (u 1-v 1) • w = 0 := by
      rw [sub_smul,sub_eq_zero]
      simpa only [normalPlaneFrame_apply] using congrArg Prod.fst he
    have h1 : u 1 = v 1 := sub_eq_zero.mp ((smul_eq_zero.mp hn).resolve_right hw)
    ext i
    fin_cases i
    · exact h0
    · exact h1
lemma crosscapFrameHomotopy_zero_frame (x : Base) :
    crosscapFrameHomotopy 0 x = normalPlaneFrame ![x 0,2*x 1] := by
  ext v : 1
  rw [crosscapFrameHomotopy_zero,normalPlaneFrame_apply]
public def positiveNormalFrame (k : ℝ) (x : Base) : Base →L[ℝ] (Base × ℝ) :=
  normalPlaneFrame ![x 0,k*x 1]
lemma positiveNormalFrame_injective {k : ℝ} (hk : 0 < k) (x : Base) :
    Function.Injective (positiveNormalFrame k x) ↔ x ≠ 0 := by
  rw [positiveNormalFrame,normalPlaneFrame_injective_iff]
  constructor
  · intro hn hx
    apply hn
    subst x
    ext i
    fin_cases i <;> simp
  · intro hx hn
    apply hx
    have h0 : x 0 = 0 := congrFun hn 0
    have h1 : k*x 1 = 0 := congrFun hn 1
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left hk.ne'
    ext i
    fin_cases i
    · exact h0
    · exact hx1
lemma positiveNormalFrame_homotopy (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Base) :
    Function.Injective (positiveNormalFrame (2-s) x) ↔ x ≠ 0 :=
  positiveNormalFrame_injective (by linarith [hs.2]) x
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def planeComplexFrame (w : Base) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.proj 0).smulRight w+
    (ContinuousLinearMap.proj 1).smulRight ![-w 1,w 0]
lemma planeComplexFrame_apply (w v : Base) :
    planeComplexFrame w v = ![w 0*v 0-w 1*v 1,w 1*v 0+w 0*v 1] := by
  ext i
  fin_cases i <;> simp [planeComplexFrame] <;> ring
lemma planeComplexFrame_smooth : ContDiff ℝ ∞ planeComplexFrame := by
  have hJ : ContDiff ℝ ∞ (fun w : Base => (![-w 1,w 0] : Base)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 1).neg
    · exact contDiff_apply ℝ ℝ 0
  exact (contDiff_const.smulRight contDiff_id).add (contDiff_const.smulRight hJ)
lemma planeComplexFrame_injective {w : Base} (hw : w ≠ 0) :
    Function.Injective (planeComplexFrame w) := by
  have hs : (w 0)^2+(w 1)^2 ≠ 0 := by
    intro hz
    have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
    apply hw
    ext i
    fin_cases i
    · exact h0
    · exact h1
  intro u v he
  have h0 : w 0*u 0-w 1*u 1 = w 0*v 0-w 1*v 1 := by
    simpa only [planeComplexFrame_apply,Matrix.cons_val_zero] using congrFun he 0
  have h1 : w 1*u 0+w 0*u 1 = w 1*v 0+w 0*v 1 := by
    simpa only [planeComplexFrame_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using congrFun he 1
  have hd0 : ((w 0)^2+(w 1)^2)*(u 0-v 0) = 0 := by
    linear_combination w 0*h0+w 1*h1
  have hd1 : ((w 0)^2+(w 1)^2)*(u 1-v 1) = 0 := by
    linear_combination w 0*h1-w 1*h0
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hs)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hs)
lemma planeComplexFrame_bijective {w : Base} (hw : w ≠ 0) :
    Function.Bijective (planeComplexFrame w) := by
  have hi := planeComplexFrame_injective hw
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (planeComplexFrame w).toLinearMap) rfl).mp hi⟩
lemma planeComplexFrame_axis (w : Base) (r : ℝ) :
    planeComplexFrame w ![r,0] = r • w := by
  ext i
  fin_cases i <;> simp [planeComplexFrame_apply,mul_comm]
lemma planeComplexFrame_invertible {w : Base} (hw : w ≠ 0) :
    (planeComplexFrame w).IsInvertible := by
  have hb := planeComplexFrame_bijective hw
  exact ⟨ContinuousLinearEquiv.ofBijective (planeComplexFrame w)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),rfl⟩
lemma planeComplexFrame_inverse_axis {w : Base} (hw : w ≠ 0) (r : ℝ) :
    (planeComplexFrame w).inverse (r • w) = ![r,0] := by
  apply ((planeComplexFrame_invertible hw).inverse_apply_eq).mpr
  exact (planeComplexFrame_axis w r).symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
public def smoothZeroFactor (f : ℝ → V) (p t : ℝ) : V :=
  ∫ s in (0:ℝ)..1, deriv f (p+s*(t-p))
lemma smoothZeroFactor_smooth {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (p : ℝ) :
    ContDiff ℝ ∞ (smoothZeroFactor f p) := by
  have hD : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hF : ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv f (p+z.2*(z.1-p))) :=
    hD.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  exact SmoothParameterIntegral.contDiff_integral hF 0 1
lemma smoothZeroFactor_identity {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (p t : ℝ) :
    (t-p) • smoothZeroFactor f p t = f t-f p := by
  have hD : Continuous (deriv f) := (hf.deriv' (n := ∞)).continuous
  have hcont : Continuous (fun s : ℝ => (t-p) • deriv f (p+s*(t-p))) := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => f (p+s*(t-p)))
      ((t-p) • deriv f (p+s*(t-p))) s := by
    simpa [Function.comp_def] using ((hf.differentiable (by simp) _).hasDerivAt).scomp s
      (((hasDerivAt_id s).mul_const (t-p)).const_add p)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hi
  simpa only [smoothZeroFactor,zero_mul,add_zero,one_mul,add_sub_cancel] using hi
lemma smoothZeroFactor_self (f : ℝ → V) (p : ℝ) :
    smoothZeroFactor f p p = deriv f p := by
  simp [smoothZeroFactor]
theorem two_zero_smooth_factor {f : ℝ → V} (hf : ContDiff ℝ ∞ f)
    {p q : ℝ} (hpq : p ≠ q) (hp : f p = 0) (hq : f q = 0) :
    ∃ d : ℝ → V, ContDiff ℝ ∞ d ∧
      (∀ t, f t = ((t-p)*(t-q)) • d t) ∧
      deriv f p = (p-q) • d p ∧ deriv f q = (q-p) • d q := by
  let h := smoothZeroFactor f p
  have hh : ContDiff ℝ ∞ h := smoothZeroFactor_smooth hf p
  have he (t : ℝ) : f t = (t-p) • h t := by
    simpa only [hp,sub_zero] using (smoothZeroFactor_identity hf p t).symm
  have hhq : h q = 0 := by
    have hz := he q
    rw [hq] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr hpq.symm)
  let d := smoothZeroFactor h q
  have hd : ContDiff ℝ ∞ d := smoothZeroFactor_smooth hh q
  have hed (t : ℝ) : h t = (t-q) • d t := by
    simpa only [hhq,sub_zero] using (smoothZeroFactor_identity hh q t).symm
  have hef (t : ℝ) : f t = ((t-p)*(t-q)) • d t := by
    rw [he t,hed t,smul_smul]
  have hep : deriv f p = (p-q) • d p := by
    rw [←hed p]
    exact (smoothZeroFactor_self f p).symm
  have heq : deriv f q = (q-p) • d q := by
    have hder := (((hasDerivAt_id q).sub_const p).smul
      (hh.differentiable (by simp) q).hasDerivAt)
    have hefun : f = fun t => (t-p) • h t := funext he
    change HasDerivAt (fun t => (t-p) • h t)
      ((q-p) • deriv h q+1 • h q) q at hder
    rw [←hefun] at hder
    rw [hder.deriv,hhq,smul_zero,add_zero]
    exact congrArg ((q-p) • ·) (smoothZeroFactor_self h q).symm
  exact ⟨d,hd,hef,hep,heq⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
theorem nonzero_two_zero_factor {f : ℝ → V} (hf : ContDiff ℝ ∞ f)
    {p q : ℝ} (hpq : p ≠ q) (hp : f p = 0) (hq : f q = 0)
    (hdp : deriv f p ≠ 0) (hdq : deriv f q ≠ 0)
    {K : Set ℝ} (hz : ∀ t ∈ K, f t = 0 → t = p ∨ t = q) :
    ∃ d : ℝ → V, ContDiff ℝ ∞ d ∧ (∀ t, f t = ((t-p)*(t-q)) • d t) ∧
      (∀ t ∈ K, d t ≠ 0) ∧
      deriv f p = (p-q) • d p ∧ deriv f q = (q-p) • d q := by
  obtain ⟨d,hd,he,hep,heq⟩ := two_zero_smooth_factor hf hpq hp hq
  refine ⟨d,hd,he,?_,hep,heq⟩
  intro t ht hdt
  have hft : f t = 0 := by rw [he t,hdt,smul_zero]
  rcases hz t ht hft with rfl | rfl
  · exact hdp (by rw [hep,hdt,smul_zero])
  · exact hdq (by rw [heq,hdt,smul_zero])
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def normalFrameDomain (φ : Base → ProjectionTarget 3) (a : Fin 3 → ℝ) : Set Base :=
  {x | transverseDerivative φ x ⨯₃ a ≠ 0}
lemma normalFrameDomain_open {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ)
    (a : Fin 3 → ℝ) : IsOpen (normalFrameDomain φ a) := by
  have hu : Continuous (transverseDerivative φ) := (transverseDerivative_smooth hφ).continuous
  have hcross : Continuous (fun x => transverseDerivative φ x ⨯₃ a) := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  exact isOpen_ne.preimage hcross
lemma normalFrameDomain_nonzero {φ : Base → ProjectionTarget 3} {a : Fin 3 → ℝ}
    {x : Base} (hx : x ∈ normalFrameDomain φ a) : transverseDerivative φ x ≠ 0 := by
  intro hz
  apply hx
  rw [hz]
  simp
lemma normalFrameDomain_transverse {φ : Base → ProjectionTarget 3} {a : Fin 3 → ℝ}
    {x : Base} (hx : x ∈ normalFrameDomain φ a) :
    ∀ r : ℝ, r • transverseDerivative φ x ≠ a := by
  exact (LinearIndependent.pair_iff' (normalFrameDomain_nonzero hx)).mp
    (crossProduct_ne_zero_iff_linearIndependent.mp hx)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma CrosscapCoordinateStrip.transverseDerivative_axis (S : CrosscapCoordinateStrip A) (t : ℝ) :
    transverseDerivative S.model (![0,t] : Base) = S.transverseVector t := by
  simp only [transverseDerivative,coordinateDifferential,
    CrosscapCoordinateStrip.transverseVector,crosscapAxis_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
omit [IsManifold planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem CrosscapCoordinateStrip.normal_defect_rectangle (S : CrosscapCoordinateStrip A) :
    ∃ (a : Fin 3 → ℝ) (δ : ℝ) (U : Set Base), 0 < δ ∧ IsOpen U ∧ U ⊆ S.domain ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (A.arc.start-δ) (A.arc.finish+δ), (![x,t] : Base) ∈ U) ∧
      ContDiffOn ℝ ∞ (normalDefect S.model a) U ∧
      ∀ x ∈ U, Function.Injective (fderiv ℝ S.model x) ↔ normalDefect S.model a x ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_curve_transverse_vector S.transverseVector S.transverseVector_smooth
  let U := S.domain ∩ normalFrameDomain S.model a
  have hU : IsOpen U := S.domain_open.inter (normalFrameDomain_open S.model_smooth a)
  have haxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U := by
    intro t ht
    constructor
    · apply S.rectangle 0 ⟨by linarith [S.width_pos],by linarith [S.width_pos]⟩ t
      constructor <;> linarith [S.width_pos,ht.1,ht.2]
    · change transverseDerivative S.model (![0,t] : Base) ⨯₃ a ≠ 0
      rw [S.transverseDerivative_axis]
      exact curve_transverse_cross_ne_zero (S.transverseVector_ne_zero ht) (ha t)
  obtain ⟨δ,hδ,hrect⟩ := compact_axis_rectangle A.arc.start_lt_finish.le hU haxis
  refine ⟨a,δ,U,hδ,hU,inter_subset_left,hrect,?_,?_⟩
  · exact normalDefect_smooth S.model_smooth (fun _ hx => normalFrameDomain_nonzero hx.2)
      (fun _ hx => normalFrameDomain_transverse hx.2)
  · intro x hx
    exact normalDefect_immersion_iff S.model a x (normalFrameDomain_nonzero hx.2)
      (normalFrameDomain_transverse hx.2)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def directionBlock (K : Base →L[ℝ] (Fin 3 → ℝ)) (u : Fin 3 → ℝ) :
    (Base × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  K.comp (ContinuousLinearMap.fst ℝ Base ℝ) + (ContinuousLinearMap.snd ℝ Base ℝ).smulRight u
lemma directionBlock_apply (K : Base →L[ℝ] (Fin 3 → ℝ)) (u : Fin 3 → ℝ) (z : Base × ℝ) :
    directionBlock K u z = K z.1 + z.2 • u := rfl
lemma normal_frame_jet_bijective {u a : Fin 3 → ℝ} (hu : u ≠ 0)
    (ha : ∀ r : ℝ, r • u ≠ a) (K : Base →L[ℝ] (Fin 3 → ℝ))
    (hK : Function.Bijective (directionBlock K u)) :
    Function.Bijective ((ContinuousLinearMap.fst ℝ Base ℝ).comp
      ((curveNormalLinear u a).inverse.comp K)) := by
  let F := curveNormalLinear u a
  let J := F.inverse
  let P := (ContinuousLinearMap.fst ℝ Base ℝ).comp (J.comp K)
  have hI : F.IsInvertible := curveNormalLinear_invertible hu ha
  have hJu : J u = ((0:Base),1) := curveNormalLinear_inverse_velocity hu ha
  have hJinj : Function.Injective J := by
    intro v w he
    have hh := congrArg F he
    change F (F.inverse v) = F (F.inverse w) at hh
    simpa only [hI.self_apply_inverse] using hh
  have hnormal : ∀ z : Base × ℝ, (J (directionBlock K u z)).1 = P z.1 := by
    intro z
    rw [directionBlock_apply,map_add,map_smul,hJu]
    simp [P]
  change Function.Bijective P
  constructor
  · intro v w he
    have hz : P (v-w) = 0 := by rw [map_sub,he,sub_self]
    let z : Base × ℝ := (v-w,-(J (K (v-w))).2)
    have hzero : directionBlock K u z = 0 := by
      apply hJinj
      rw [map_zero,directionBlock_apply,map_add,map_smul,hJu]
      apply Prod.ext
      · simpa [P,z] using hz
      · simp [z]
    have hzz := hK.1 (hzero.trans (map_zero _).symm)
    have hdiff : v-w = 0 := congrArg Prod.fst hzz
    exact sub_eq_zero.mp hdiff
  · intro v
    obtain ⟨z,hz⟩ := hK.2 (F (v,0))
    refine ⟨z.1,?_⟩
    rw [← hnormal,hz,hI.inverse_apply_self]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma normalDefect_fderiv_at_zero {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Fin 3 → ℝ) (p : Base)
    (hu : transverseDerivative φ p ≠ 0)
    (ha : ∀ r : ℝ, r • transverseDerivative φ p ≠ a)
    (hz : fderiv ℝ φ p (![0,1] : Base) = 0) :
    fderiv ℝ (normalDefect φ a) p = (ContinuousLinearMap.fst ℝ Base ℝ).comp
      ((curveNormalLinear (transverseDerivative φ p) a).inverse.comp
        (fderiv ℝ (fun x => coordinateDifferential φ x (![0,1] : Base)) p)) := by
  let J := fun x => (curveNormalLinear (transverseDerivative φ x) a).inverse
  let W := fun x => coordinateDifferential φ x (![0,1] : Base)
  have hU := transverseDerivative_smooth hφ
  have hcross : ContDiff ℝ ∞ (fun x => transverseDerivative φ x ⨯₃ a) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe : ContDiff ℝ ∞ (fun x => curveNormalLinear (transverseDerivative φ x) a) :=
    ((contDiff_const.smulRight hU).add contDiff_const).add (contDiff_const.smulRight hcross)
  have hJ : ContDiffAt ℝ ∞ J p := by
    change ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse ∘
      (fun x => curveNormalLinear (transverseDerivative φ x) a)) p
    exact (curveNormalLinear_invertible hu ha).contDiffAt_map_inverse.comp p hframe.contDiffAt
  have hW : ContDiff ℝ ∞ W := (coordinateDifferential_smooth hφ).clm_apply contDiff_const
  have hWp : W p = 0 := by simp [W,coordinateDifferential,hz]
  have hd := (hJ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hW.differentiable (by simp) p).hasFDerivAt
  have he := hd.fst.fderiv
  have hfun : (fun x => (J x (W x)).1) = normalDefect φ a := rfl
  rw [hfun] at he
  apply ContinuousLinearMap.ext
  intro v
  have hev := congrArg (fun L => L v) he
  simpa [J,W,hWp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] using hev
lemma normalDefect_jet_bijective {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Fin 3 → ℝ) (p : Base)
    (hu : transverseDerivative φ p ≠ 0)
    (ha : ∀ r : ℝ, r • transverseDerivative φ p ≠ a)
    (hz : fderiv ℝ φ p (![0,1] : Base) = 0)
    (hK : Function.Bijective (directionBlock
      (fderiv ℝ (fun x => coordinateDifferential φ x (![0,1] : Base)) p)
      (transverseDerivative φ p))) :
    Function.Bijective (fderiv ℝ (normalDefect φ a) p) := by
  rw [normalDefect_fderiv_at_zero hφ a p hu ha hz]
  exact normal_frame_jet_bijective hu ha _ hK
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma surfaceDirection_true_block {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (p : Base) :
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
      (fderiv ℝ (surfaceDirection φ true) (p,0)) =
    directionBlock (fderiv ℝ (fun x => coordinateDifferential φ x (![0,1] : Base)) p)
      (transverseDerivative φ p) := by
  let E := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  let W := fun x => coordinateDifferential φ x (![0,1] : Base)
  let U := transverseDerivative φ
  have hW : ContDiff ℝ ∞ W := (coordinateDifferential_smooth hφ).clm_apply contDiff_const
  have hU : ContDiff ℝ ∞ U := transverseDerivative_smooth hφ
  have hWD := (hW.differentiable (by simp) p).hasFDerivAt.comp (p,(0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,(0:ℝ))))
  have hUD := (hU.differentiable (by simp) p).hasFDerivAt.comp (p,(0:ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p,(0:ℝ))))
  have hd := hWD.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p,(0:ℝ)))).smul hUD)
  have hEq : E ∘ surfaceDirection φ true =
      fun z : Base × ℝ => W z.1 + z.2 • U z.1 := by
    funext z
    have hray : tangentRay true z.2 = (z.2) • (![1,0] : Base) + (![0,1] : Base) := by
      ext i
      fin_cases i <;> simp [tangentRay]
    simp only [Function.comp_apply,surfaceDirection,hray,map_add,map_smul]
    dsimp [W,U,transverseDerivative,coordinateDifferential,E]
    abel
  have hleft := E.hasFDerivAt.comp (p,(0:ℝ)) ((surfaceDirection_smooth hφ true).differentiable (by simp) _).hasFDerivAt
  change HasFDerivAt (fun z : Base × ℝ => W z.1 + z.2 • U z.1) _ (p,0) at hd
  have hfd := hleft.fderiv
  rw [hEq,hd.fderiv] at hfd
  rw [← hfd]
  apply ContinuousLinearMap.ext
  intro z
  simp [directionBlock_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,W,U]
lemma normalDefect_nondegenerate_of_direction {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Fin 3 → ℝ) (p : Base)
    (hu : transverseDerivative φ p ≠ 0)
    (ha : ∀ r : ℝ, r • transverseDerivative φ p ≠ a)
    (hz : fderiv ℝ φ p (![0,1] : Base) = 0)
    (hreg : Function.Bijective (fderiv ℝ (surfaceDirection φ true) (p,0))) :
    Function.Bijective (fderiv ℝ (normalDefect φ a) p) := by
  apply normalDefect_jet_bijective hφ a p hu ha hz
  rw [← surfaceDirection_true_block hφ p]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).bijective.comp hreg
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma standardCrosscapDerivative_zero_apply (v : Base) :
    standardCrosscapDerivative 0 v = ((0:Base),v 0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [standardCrosscapDerivative]
  · simp [standardCrosscapDerivative]
lemma standardCrosscap_second (p v w : Base) :
    fderiv ℝ (fderiv ℝ standardCrosscap) p v w =
      (![v 1*w 0+v 0*w 1,2*v 1*w 1],(0:ℝ)) := by
  have he : (fun x => fderiv ℝ standardCrosscap x w) =
      fun x : Base => (x 1*w 0+x 0*w 1) • ((![1,0],0) : Base × ℝ) +
        (2*x 1*w 1) • ((![0,1],0) : Base × ℝ) + ((0,w 0) : Base × ℝ) := by
    funext x
    rw [(standardCrosscap_hasFDerivAt x).fderiv]
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [standardCrosscapDerivative]
    · simp [standardCrosscapDerivative]
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0:Fin 2) p
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1:Fin 2) p
  have hd := ((((h1.mul_const (w 0)).add (h0.mul_const (w 1))).smul_const
    ((![1,0],0) : Base × ℝ)).add
      (((h1.const_mul 2).mul_const (w 1)).smul_const ((![0,1],0) : Base × ℝ))).add_const
        ((0,w 0) : Base × ℝ)
  change HasFDerivAt (fun x : Base => (x 1*w 0+x 0*w 1) • ((![1,0],0) : Base × ℝ) +
    (2*x 1*w 1) • ((![0,1],0) : Base × ℝ) + ((0,w 0) : Base × ℝ)) _ p at hd
  rw [← SphericalJets.secondDerivative_apply standardCrosscap_smooth.contDiffAt v w,he,hd.fderiv]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp <;> ring
  · simp
lemma kernel_secondDerivative_comp {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : E → H} {g : H → Z} (hf : ContDiff ℝ ∞ f) {U : Set H}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {p : E} (hp : f p ∈ U)
    (v w : E) (hw : fderiv ℝ f p w = 0) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w =
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w) := by
  rw [SphericalJets.secondDerivative_comp hf hU hg hp v w,hw,map_zero,zero_add]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def axisDirectionJet (f : Base → V) (p : Base) : (Base × ℝ) →L[ℝ] V :=
  (fderiv ℝ f p).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (![1,0] : Base)) +
    ((fderiv ℝ (fderiv ℝ f) p).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip (![0,1] : Base)
lemma axisDirectionJet_apply (f : Base → V) (p : Base) (z : Base × ℝ) :
    axisDirectionJet f p z = z.2 • fderiv ℝ f p (![1,0] : Base) +
      fderiv ℝ (fderiv ℝ f) p z.1 (![0,1] : Base) := by
  change fderiv ℝ f p (z.2 • (![1,0] : Base)) +
    fderiv ℝ (fderiv ℝ f) p z.1 (![0,1] : Base) = _
  rw [map_smul]
lemma axisDirectionJet_surfaceDirection {f : Base → ProjectionTarget 3}
    (hf : ContDiff ℝ ∞ f) (p : Base) :
    fderiv ℝ (surfaceDirection f true) (p,0) = axisDirectionJet f p := by
  rw [(surfaceDirection_hasFDerivAt hf true (p,0)).fderiv]
  apply ContinuousLinearMap.ext
  intro z
  simp [surfaceDirectionLinearization,axisDirectionJet,tangentRay,tangentRayVelocity]
lemma axisDirectionJet_postcompose {f : Base → V} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : V → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : Base) (hz : fderiv ℝ f p (![0,1] : Base) = 0) :
    axisDirectionJet (g ∘ f) p = (fderiv ℝ g (f p)).comp (axisDirectionJet f p) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [axisDirectionJet_apply,ContinuousLinearMap.comp_apply,axisDirectionJet_apply,
    kernel_secondDerivative_comp hf isOpen_univ hg.contDiffOn (mem_univ _) _ _ hz,
    fderiv_comp p (hg.differentiable (by simp) _) (hf.differentiable (by simp) p)]
  simp
lemma bijective_base_vertical_columns (L : Base →L[ℝ] Base)
    (hL : Function.Bijective L) (hz : L (![0,1] : Base) 0 = 0) :
    L (![0,1] : Base) 1 ≠ 0 ∧ L (![1,0] : Base) 0 ≠ 0 := by
  have hcol : ∀ x : Base, L x = (x 0) • L (![1,0] : Base) + (x 1) • L (![0,1] : Base) := by
    intro x
    have he : x = (x 0) • (![1,0] : Base) + (x 1) • (![0,1] : Base) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [he]
    rw [map_add,map_smul,map_smul]
  constructor
  · intro hn
    have he : L (![0,1] : Base) = L 0 := by
      rw [map_zero]
      ext i
      fin_cases i
      · exact hz
      · exact hn
    have hh := congrFun (hL.1 he) 1
    norm_num at hh
  · intro hn
    obtain ⟨x,hx⟩ := hL.2 (![1,0] : Base)
    have h0 := congrFun hx 0
    rw [hcol] at h0
    simp [hn,hz] at h0
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma crosscap_composed_direction_bijective {g : Base → Base} (hg : ContDiff ℝ ∞ g)
    (p : Base) (hp : g p = 0) (hD : Function.Bijective (fderiv ℝ g p))
    (hy : fderiv ℝ g p (![0,1] : Base) 0 = 0) :
    Function.Bijective (axisDirectionJet (standardCrosscap ∘ g) p) := by
  have hc := bijective_base_vertical_columns (fderiv ℝ g p) hD hy
  have hfirst : ∀ v : Base, fderiv ℝ (standardCrosscap ∘ g) p v =
      standardCrosscapDerivative 0 (fderiv ℝ g p v) := by
    intro v
    rw [fderiv_comp p (standardCrosscap_smooth.differentiable (by simp) _)
      (hg.differentiable (by simp) p),hp,(standardCrosscap_hasFDerivAt 0).fderiv]
    rfl
  have hsecond : ∀ v w : Base,
      fderiv ℝ (fderiv ℝ (standardCrosscap ∘ g)) p v w =
        (![fderiv ℝ g p v 1 * fderiv ℝ g p w 0 + fderiv ℝ g p v 0 * fderiv ℝ g p w 1,
          2 * fderiv ℝ g p v 1 * fderiv ℝ g p w 1],(0:ℝ)) +
          standardCrosscapDerivative 0 (fderiv ℝ (fderiv ℝ g) p v w) := by
    intro v w
    rw [SphericalJets.secondDerivative_comp hg isOpen_univ standardCrosscap_smooth.contDiffOn
      (mem_univ _) v w,hp,standardCrosscap_second,(standardCrosscap_hasFDerivAt 0).fderiv]
  have hker : ∀ z : Base × ℝ, axisDirectionJet (standardCrosscap ∘ g) p z = 0 → z = 0 := by
    intro z hz
    rw [axisDirectionJet_apply,hfirst,hsecond] at hz
    simp only [standardCrosscapDerivative_zero_apply] at hz
    have hz0 := congrFun (congrArg Prod.fst hz) 0
    have hz1 := congrFun (congrArg Prod.fst hz) 1
    have hz2 := congrArg Prod.snd hz
    have hb0 : fderiv ℝ g p z.1 0 = 0 := by
      have hh : fderiv ℝ g p z.1 0 * fderiv ℝ g p (![0,1] : Base) 1 = 0 := by
        simpa [hy] using hz0
      exact (mul_eq_zero.mp hh).resolve_right hc.1
    have hb1 : fderiv ℝ g p z.1 1 = 0 := by
      have hh : 2 * fderiv ℝ g p z.1 1 * fderiv ℝ g p (![0,1] : Base) 1 = 0 := by
        simpa using hz1
      have hmul := (mul_eq_zero.mp hh).resolve_right hc.1
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    have hzfirst : z.1 = 0 := by
      apply hD.1
      rw [map_zero]
      ext i
      fin_cases i
      · exact hb0
      · exact hb1
    have hzlast : z.2 = 0 := by
      have hh : z.2 * fderiv ℝ g p (![1,0] : Base) 0 = 0 := by
        simpa [hzfirst] using hz2
      exact (mul_eq_zero.mp hh).resolve_right hc.2
    exact Prod.ext hzfirst hzlast
  have hi : Function.Injective (axisDirectionJet (standardCrosscap ∘ g) p) := by
    intro z w he
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,he,sub_self]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma axisDirectionJet_congr_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : Base → V} {p : Base} (h : f =ᶠ[𝓝 p] g) :
    axisDirectionJet f p = axisDirectionJet g p := by
  simp only [axisDirectionJet,h.fderiv_eq,h.fderiv.fderiv_eq]
lemma normal_form_direction_regularity {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) {g : Base → Base} (hg : ContDiff ℝ ∞ g)
    {H : Base × ℝ → ProjectionTarget 3} (hH : ContDiff ℝ ∞ H) (p : Base)
    (hp : g p = 0) (hgD : Function.Bijective (fderiv ℝ g p))
    (hHD : Function.Bijective (fderiv ℝ H 0))
    (hEq : φ =ᶠ[𝓝 p] H ∘ (standardCrosscap ∘ g))
    (hv : fderiv ℝ φ p (![0,1] : Base) = 0) :
    Function.Bijective (fderiv ℝ (surfaceDirection φ true) (p,0)) := by
  let G := standardCrosscap ∘ g
  have hG : ContDiff ℝ ∞ G := standardCrosscap_smooth.comp hg
  have hstd0 : standardCrosscap (0:Base) = 0 := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [standardCrosscap]
    · simp [standardCrosscap]
  have hGp : G p = 0 := by change standardCrosscap (g p) = 0; rw [hp,hstd0]
  have hfirst : fderiv ℝ φ p (![0,1] : Base) = fderiv ℝ H 0
      (standardCrosscapDerivative 0 (fderiv ℝ g p (![0,1] : Base))) := by
    rw [hEq.fderiv_eq,fderiv_comp p (hH.differentiable (by simp) _) (hG.differentiable (by simp) p)]
    change fderiv ℝ H (G p) (fderiv ℝ (standardCrosscap ∘ g) p (![0,1] : Base)) = _
    rw [hGp,fderiv_comp p (standardCrosscap_smooth.differentiable (by simp) _) (hg.differentiable (by simp) p),
      hp,(standardCrosscap_hasFDerivAt 0).fderiv]
    rfl
  have hy : fderiv ℝ g p (![0,1] : Base) 0 = 0 := by
    have hh := hHD.1 (hfirst.symm.trans (hv.trans (map_zero _).symm))
    simpa [standardCrosscapDerivative] using congrArg Prod.snd hh
  have hGv : fderiv ℝ G p (![0,1] : Base) = 0 := by
    change fderiv ℝ (standardCrosscap ∘ g) p (![0,1] : Base) = 0
    rw [fderiv_comp p (standardCrosscap_smooth.differentiable (by simp) _) (hg.differentiable (by simp) p),
      hp,(standardCrosscap_hasFDerivAt 0).fderiv]
    apply Prod.ext
    · ext i; fin_cases i <;> simp [standardCrosscapDerivative]
    · simpa [standardCrosscapDerivative] using hy
  rw [axisDirectionJet_surfaceDirection hφ,axisDirectionJet_congr_germ hEq,
    axisDirectionJet_postcompose hG hH p hGv,hGp]
  exact hHD.comp (crosscap_composed_direction_bijective hg p hp hgD hy)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
theorem crosscap_chart_transition (C : SurfaceCrosscapCoordinates f p)
    (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target)
    (hp : p ∈ c.source) {φ : Base → ProjectionTarget 3}
    (hφ : φ =ᶠ[𝓝 (c p)] f ∘ c.symm) :
    ∃ g : Base → Base, ContDiff ℝ ∞ g ∧ g (c p) = 0 ∧
      Function.Bijective (fderiv ℝ g (c p)) ∧
      φ =ᶠ[𝓝 (c p)] C.target ∘ (standardCrosscap ∘ g) := by
  let V := c.target ∩ c.symm ⁻¹' C.source.source
  have hV : IsOpen V := c.symm.isOpen_inter_preimage C.source.open_source
  have hpV : c p ∈ V := by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c p) ∈ C.source.source
    rw [c.left_inv hp]
    exact C.source_mem
  have hlocal : ContDiffOn ℝ ∞ (C.source ∘ c.symm) V :=
    (C.source_smooth.comp (hci.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  obtain ⟨U,hU,h0U,hUV,g,hg,hEq⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_singleton (x := c p)) hV (singleton_subset_iff.mpr hpV) hlocal
  have hpU : c p ∈ U := h0U (mem_singleton _)
  have hEqg := hEq.eventuallyEq_of_mem (hU.mem_nhds hpU)
  have hg0 : g (c p) = 0 := by
    rw [hEqg.eq_of_nhds]
    change C.source (c.symm (c p)) = 0
    rw [c.left_inv hp,C.source_center]
  have hDc : c.symm.MDifferentiable 𝓘(ℝ,Base) planeModel :=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hDC : C.source.MDifferentiable planeModel 𝓘(ℝ,Base) :=
    ⟨C.source_smooth.mdifferentiableOn (by simp),C.source_inverse_smooth.mdifferentiableOn (by simp)⟩
  have hgD : Function.Bijective (fderiv ℝ g (c p)) := by
    rw [hEqg.fderiv_eq,← mfderiv_eq_fderiv,mfderiv_comp (c p)
      (hDC.mdifferentiableAt hpV.2) (hDc.mdifferentiableAt hpV.1)]
    exact (hDC.mfderiv_bijective hpV.2).comp (hDc.mfderiv_bijective hpV.1)
  refine ⟨g,hg,hg0,hgD,?_⟩
  filter_upwards [hφ,hEqg,hV.mem_nhds hpV] with x hφx hgx hx
  change φ x = C.target (standardCrosscap (g x))
  calc
    φ x = f (c.symm x) := hφx
    _ = C.target (standardCrosscap (C.source (c.symm x))) := C.model_eq _ hx.2
    _ = C.target (standardCrosscap (g x)) := by rw [hgx]; rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f : M → ProjectionTarget 3} {p : M}
lemma crosscap_coordinate_direction_regularity (C : SurfaceCrosscapCoordinates f p)
    (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target)
    (hp : p ∈ c.source) {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (hEq : φ =ᶠ[𝓝 (c p)] f ∘ c.symm)
    (hv : fderiv ℝ φ (c p) (![0,1] : Base) = 0) :
    Function.Bijective (fderiv ℝ (surfaceDirection φ true) (c p,0)) := by
  obtain ⟨g,hg,hgp,hgD,hgEq⟩ := crosscap_chart_transition C c hcs hci hp hEq
  have htD : C.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,ProjectionTarget 3) :=
    ⟨C.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      C.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htbij : Function.Bijective (fderiv ℝ C.target 0) := by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_bijective C.target_mem
  exact normal_form_direction_regularity hφ hg C.target_smooth (c p) hgp hgD htbij hgEq hv
variable {q : M} {A : CrosscapConnectingArc f p q}
lemma CrosscapCoordinateStrip.endpoint_direction_regular (S : CrosscapCoordinateStrip A) :
    Function.Bijective (fderiv ℝ (surfaceDirection S.model true) (![0,A.arc.start],0)) ∧
      Function.Bijective (fderiv ℝ (surfaceDirection S.model true) (![0,A.arc.finish],0)) := by
  have hpsource : p ∈ S.chart.source :=
    (congrArg (fun y => y ∈ S.chart.source) A.source).mp
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hqsource : q ∈ S.chart.source :=
    (congrArg (fun y => y ∈ S.chart.source) A.target).mp
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hpchart : S.chart p = ![0,A.arc.start] :=
    (congrArg S.chart A.source).symm.trans
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hqchart : S.chart q = ![0,A.arc.finish] :=
    (congrArg S.chart A.target).symm.trans
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have haxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ S.domain := by
    intro t ht
    apply S.rectangle 0 ⟨by linarith [S.width_pos],by linarith [S.width_pos]⟩ t
    constructor <;> linarith [S.width_pos,ht.1,ht.2]
  have hpdom : S.chart p ∈ S.domain := by rw [hpchart]; exact haxis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hqdom : S.chart q ∈ S.domain := by rw [hqchart]; exact haxis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hpV : fderiv ℝ S.model (S.chart p) (![0,1] : Base) = 0 := by rw [hpchart]; exact S.left_vertical
  have hqV : fderiv ℝ S.model (S.chart q) (![0,1] : Base) = 0 := by rw [hqchart]; exact S.right_vertical
  constructor
  · simpa only [hpchart] using crosscap_coordinate_direction_regularity A.left S.chart
      S.chart_smooth S.inverse_smooth hpsource S.model_smooth
        (S.model_eq.eventuallyEq_of_mem (S.domain_open.mem_nhds hpdom)) hpV
  · simpa only [hqchart] using crosscap_coordinate_direction_regularity A.right S.chart
      S.chart_smooth S.inverse_smooth hqsource S.model_smooth
        (S.model_eq.eventuallyEq_of_mem (S.domain_open.mem_nhds hqdom)) hqV
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f : M → ProjectionTarget 3} {p : M}
lemma SurfaceCrosscapCoordinates.regular_iff (c : SurfaceCrosscapCoordinates f p)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {x : M} (hx : x ∈ c.source.source) :
    Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x) ↔ x ≠ p := by
  have hEq : EqOn (c.target ∘ standardCrosscap) (f ∘ c.source.symm) c.source.target := by
    intro y hy
    have hm := c.model_eq (c.source.symm y) (c.source.map_target hy)
    rw [c.source.right_inv hy] at hm
    exact hm.symm
  have hbridge := coordinate_representative_immersion_iff c.source c.source_smooth
    c.source_inverse_smooth hf c.source.open_target (subset_refl _) hEq (c.source.map_source hx)
  rw [c.source.left_inv hx] at hbridge
  rw [← hbridge]
  have htD : c.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,ProjectionTarget 3) :=
    ⟨c.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      c.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htI : Function.Injective (fderiv ℝ c.target (standardCrosscap (c.source x))) := by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_injective (c.model_mem x hx)
  rw [fderiv_comp (c.source x) (c.target_smooth.differentiable (by simp) _)
    (standardCrosscap_hasFDerivAt _).differentiableAt]
  have hcomp : Function.Injective ((fderiv ℝ c.target (standardCrosscap (c.source x))).comp
      (fderiv ℝ standardCrosscap (c.source x))) ↔
      Function.Injective (fderiv ℝ standardCrosscap (c.source x)) := by
    constructor
    · intro h u v huv
      exact h (congrArg (fderiv ℝ c.target (standardCrosscap (c.source x))) huv)
    · intro h
      exact htI.comp h
  rw [hcomp,standardCrosscap_immersion_iff]
  constructor
  · intro hn he
    apply hn
    rw [he,c.source_center]
  · intro hn hz
    apply hn
    exact c.source.injOn hx c.source_mem (hz.trans c.source_center.symm)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.regular_neighborhood (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ U : Set Base, IsOpen U ∧ U ⊆ S.domain ∧
      (∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U) ∧
      ∀ x ∈ U, Function.Injective (fderiv ℝ S.model x) ↔
        x ≠ ![0,A.arc.start] ∧ x ≠ ![0,A.arc.finish] := by
  let R := {y | Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f y)}
  let O := A.left.source.source ∪ A.right.source.source ∪ R
  have hO : IsOpen O := (A.left.source.open_source.union A.right.source.open_source).union
    (surface_regular_locus_open hf)
  let U := S.domain ∩ (S.chart.target ∩ S.chart.symm ⁻¹' O)
  have hU : IsOpen U := S.domain_open.inter (S.chart.symm.isOpen_inter_preimage hO)
  have haxisU : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U := by
    intro t ht
    have hs := S.axis t ht
    have hx : (![0,t] : Base) ∈ S.domain := by
      apply S.rectangle 0 ⟨by linarith [S.width_pos],by linarith [S.width_pos]⟩ t
      constructor <;> linarith [S.width_pos,ht.1,ht.2]
    refine ⟨hx,S.domain_target hx,?_⟩
    change S.chart.symm (![0,t] : Base) ∈ O
    rw [← hs.2,S.chart.left_inv hs.1]
    by_cases hts : t = A.arc.start
    · rw [hts,A.source]
      exact Or.inl (Or.inl A.left.source_mem)
    · by_cases htf : t = A.arc.finish
      · rw [htf,A.target]
        exact Or.inl (Or.inr A.right.source_mem)
      · exact Or.inr (A.regular t ⟨lt_of_le_of_ne ht.1 (Ne.symm hts),lt_of_le_of_ne ht.2 htf⟩)
  have hpsource : p ∈ S.chart.source :=
    (congrArg (fun y => y ∈ S.chart.source) A.source).mp
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hqsource : q ∈ S.chart.source :=
    (congrArg (fun y => y ∈ S.chart.source) A.target).mp
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hpchart : S.chart p = ![0,A.arc.start] :=
    (congrArg S.chart A.source).symm.trans
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hqchart : S.chart q = ![0,A.arc.finish] :=
    (congrArg S.chart A.target).symm.trans
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hprecover : S.chart.symm (![0,A.arc.start] : Base) = p :=
    (congrArg S.chart.symm hpchart).symm.trans (S.chart.left_inv hpsource)
  have hqrecover : S.chart.symm (![0,A.arc.finish] : Base) = q :=
    (congrArg S.chart.symm hqchart).symm.trans (S.chart.left_inv hqsource)
  refine ⟨U,hU,inter_subset_left,haxisU,?_⟩
  intro x hx
  have hbridge := coordinate_representative_immersion_iff S.chart S.chart_smooth S.inverse_smooth hf
    S.domain_open S.domain_target S.model_eq hx.1
  rw [hbridge]
  constructor
  · intro h
    constructor
    · intro he
      rw [he,hprecover] at h
      exact ((A.left.regular_iff hf A.left.source_mem).mp h) rfl
    · intro he
      rw [he,hqrecover] at h
      exact ((A.right.regular_iff hf A.right.source_mem).mp h) rfl
  · rintro ⟨hxp,hxq⟩
    have hyp : S.chart.symm x ≠ p := by
      intro h
      apply hxp
      calc
        x = S.chart (S.chart.symm x) := (S.chart.right_inv hx.2.1).symm
        _ = S.chart p := congrArg S.chart h
        _ = ![0,A.arc.start] := hpchart
    have hyq : S.chart.symm x ≠ q := by
      intro h
      apply hxq
      calc
        x = S.chart (S.chart.symm x) := (S.chart.right_inv hx.2.1).symm
        _ = S.chart q := congrArg S.chart h
        _ = ![0,A.arc.finish] := hqchart
    rcases hx.2.2 with (hleft | hright) | hreg
    · exact (A.left.regular_iff hf hleft).mpr hyp
    · exact (A.right.regular_iff hf hright).mpr hyq
    · exact hreg
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.normal_defect_two_zeros (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ (a : Fin 3 → ℝ) (δ : ℝ) (U : Set Base), 0 < δ ∧ IsOpen U ∧ U ⊆ S.domain ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (A.arc.start-δ) (A.arc.finish+δ), (![x,t] : Base) ∈ U) ∧
      ContDiffOn ℝ ∞ (normalDefect S.model a) U ∧
      ∀ x ∈ U, normalDefect S.model a x = 0 ↔
        x = ![0,A.arc.start] ∨ x = ![0,A.arc.finish] := by
  classical
  obtain ⟨a,r,V,hr,hV,hVD,hrect,hN,hNI⟩ := S.normal_defect_rectangle
  obtain ⟨W,hW,hWD,hWaxis,hWI⟩ := S.regular_neighborhood hf
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hW
  have haxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U := by
    intro t ht
    refine ⟨?_,hWaxis t ht⟩
    apply hrect 0 ⟨by linarith,by linarith⟩ t
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨δ,hδ,hδrect⟩ := compact_axis_rectangle A.arc.start_lt_finish.le hU haxis
  refine ⟨a,δ,U,hδ,hU,inter_subset_left.trans hVD,hδrect,hN.mono inter_subset_left,?_⟩
  intro x hx
  have hh : normalDefect S.model a x ≠ 0 ↔
      x ≠ ![0,A.arc.start] ∧ x ≠ ![0,A.arc.finish] :=
    (hNI x hx.1).symm.trans (hWI x hx.2)
  simpa only [not_not,not_and_or] using not_congr hh
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.nondegenerate_normal_defect (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ (a : Fin 3 → ℝ) (δ : ℝ) (U : Set Base), 0 < δ ∧ IsOpen U ∧ U ⊆ S.domain ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (A.arc.start-δ) (A.arc.finish+δ), (![x,t] : Base) ∈ U) ∧
      ContDiffOn ℝ ∞ (normalDefect S.model a) U ∧
      (∀ x ∈ U, normalDefect S.model a x = 0 ↔
        x = ![0,A.arc.start] ∨ x = ![0,A.arc.finish]) ∧
      Function.Bijective (fderiv ℝ (normalDefect S.model a) (![0,A.arc.start] : Base)) ∧
      Function.Bijective (fderiv ℝ (normalDefect S.model a) (![0,A.arc.finish] : Base)) := by
  classical
  obtain ⟨a,ha⟩ := exists_curve_transverse_vector S.transverseVector S.transverseVector_smooth
  obtain ⟨V,hV,hVD,hVaxis,hVI⟩ := S.regular_neighborhood hf
  let U := V ∩ normalFrameDomain S.model a
  have hU : IsOpen U := hV.inter (normalFrameDomain_open S.model_smooth a)
  have hframe : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ normalFrameDomain S.model a := by
    intro t ht
    change transverseDerivative S.model (![0,t] : Base) ⨯₃ a ≠ 0
    rw [S.transverseDerivative_axis]
    exact curve_transverse_cross_ne_zero (S.transverseVector_ne_zero ht) (ha t)
  have hUaxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U :=
    fun t ht => ⟨hVaxis t ht,hframe t ht⟩
  obtain ⟨δ,hδ,hrect⟩ := compact_axis_rectangle A.arc.start_lt_finish.le hU hUaxis
  have hl := hframe A.arc.start (left_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hr := hframe A.arc.finish (right_mem_Icc.mpr A.arc.start_lt_finish.le)
  refine ⟨a,δ,U,hδ,hU,inter_subset_left.trans hVD,hrect,?_,?_,?_,?_⟩
  · exact normalDefect_smooth S.model_smooth (fun _ hx => normalFrameDomain_nonzero hx.2)
      (fun _ hx => normalFrameDomain_transverse hx.2)
  · intro x hx
    have hh : normalDefect S.model a x ≠ 0 ↔
        x ≠ ![0,A.arc.start] ∧ x ≠ ![0,A.arc.finish] :=
      (normalDefect_immersion_iff S.model a x (normalFrameDomain_nonzero hx.2)
        (normalFrameDomain_transverse hx.2)).symm.trans (hVI x hx.1)
    simpa only [not_not,not_and_or] using not_congr hh
  · exact normalDefect_nondegenerate_of_direction S.model_smooth a _
      (normalFrameDomain_nonzero hl) (normalFrameDomain_transverse hl) S.left_vertical
      S.endpoint_direction_regular.1
  · exact normalDefect_nondegenerate_of_direction S.model_smooth a _
      (normalFrameDomain_nonzero hr) (normalFrameDomain_transverse hr) S.right_vertical
      S.endpoint_direction_regular.2
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem two_zero_axis_factor {N : Base → Base} {U : Set Base} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ N U) {p q : ℝ} (hpq : p < q)
    (haxis : ∀ t ∈ Icc p q, crosscapAxis t ∈ U)
    (hz : ∀ x ∈ U, N x = 0 ↔ x = crosscapAxis p ∨ x = crosscapAxis q)
    (hDp : Function.Bijective (fderiv ℝ N (crosscapAxis p)))
    (hDq : Function.Bijective (fderiv ℝ N (crosscapAxis q))) :
    ∃ (d : ℝ → Base) (W : Set ℝ), ContDiff ℝ ∞ d ∧ IsOpen W ∧ Icc p q ⊆ W ∧
      (∀ t ∈ Icc p q, d t ≠ 0) ∧
      ∀ t ∈ W, N (crosscapAxis t) = ((t-p)*(t-q)) • d t := by
  let V := crosscapAxis ⁻¹' U
  have hV : IsOpen V := hU.preimage crosscapAxis.continuous
  have hfV : ContDiffOn ℝ ∞ (N ∘ crosscapAxis) V :=
    hN.comp crosscapAxis.contDiff.contDiffOn (fun _ hx => hx)
  obtain ⟨W,hW,hKW,_hWV,g,hg,hge⟩ := CollarVelocity.compact_smooth_extension
    (isCompact_Icc : IsCompact (Icc p q)) hV haxis hfV
  have hgevent (t : ℝ) (ht : t ∈ Icc p q) : g =ᶠ[𝓝 t] N ∘ crosscapAxis :=
    hge.eventuallyEq_of_mem (hW.mem_nhds (hKW ht))
  have hder (t : ℝ) (ht : t ∈ Icc p q) :
      deriv g t = fderiv ℝ N (crosscapAxis t) (![0,1] : Base) := by
    rw [(hgevent t ht).deriv_eq]
    have hd := ((hN.contDiffAt (hU.mem_nhds (haxis t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t crosscapAxis.hasFDerivAt.hasDerivAt
    simpa only [crosscapAxis_apply] using hd.deriv
  have hp : g p = 0 := by
    rw [(hgevent p (left_mem_Icc.mpr hpq.le)).self_of_nhds]
    exact (hz _ (haxis p (left_mem_Icc.mpr hpq.le))).mpr (Or.inl rfl)
  have hq : g q = 0 := by
    rw [(hgevent q (right_mem_Icc.mpr hpq.le)).self_of_nhds]
    exact (hz _ (haxis q (right_mem_Icc.mpr hpq.le))).mpr (Or.inr rfl)
  have hdp : deriv g p ≠ 0 := by
    rw [hder p (left_mem_Icc.mpr hpq.le)]
    intro he
    have h := hDp.1 (he.trans (map_zero _).symm)
    have h1 := congrFun h 1
    norm_num at h1
  have hdq : deriv g q ≠ 0 := by
    rw [hder q (right_mem_Icc.mpr hpq.le)]
    intro he
    have h := hDq.1 (he.trans (map_zero _).symm)
    have h1 := congrFun h 1
    norm_num at h1
  have hzero : ∀ t ∈ Icc p q, g t = 0 → t = p ∨ t = q := by
    intro t ht he
    rw [(hgevent t ht).self_of_nhds] at he
    rcases (hz _ (haxis t ht)).mp he with h | h
    · exact Or.inl (congrFun h 1)
    · exact Or.inr (congrFun h 1)
  obtain ⟨d,hd,he,hn,_hdp,_hdq⟩ := nonzero_two_zero_factor hg hpq.ne hp hq hdp hdq hzero
  refine ⟨d,W,hd,hW,hKW,hn,?_⟩
  intro t ht
  exact (hge ht).symm.trans (he t)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def axisNormalizedDefect (d : ℝ → Base) (N : Base → Base) (x : Base) : Base :=
  (planeComplexFrame (d (x 1))).inverse (N x)
lemma axisNormalizedDefect_smoothAt {d : ℝ → Base} (hd : ContDiff ℝ ∞ d)
    {N : Base → Base} {x : Base} (hN : ContDiffAt ℝ ∞ N x) (hx : d (x 1) ≠ 0) :
    ContDiffAt ℝ ∞ (axisNormalizedDefect d N) x := by
  have hF : ContDiff ℝ ∞ (fun y : Base => planeComplexFrame (d (y 1))) :=
    planeComplexFrame_smooth.comp (hd.comp (contDiff_apply ℝ ℝ 1))
  exact ((planeComplexFrame_invertible hx).contDiffAt_map_inverse.comp x hF.contDiffAt).clm_apply hN
lemma axisNormalizedDefect_fderiv_zero {d : ℝ → Base} (hd : ContDiff ℝ ∞ d)
    {N : Base → Base} {x : Base} (hN : ContDiffAt ℝ ∞ N x)
    (hx : d (x 1) ≠ 0) (hz : N x = 0) :
    fderiv ℝ (axisNormalizedDefect d N) x =
      ((planeComplexFrame (d (x 1))).inverse).comp (fderiv ℝ N x) := by
  have hF : ContDiff ℝ ∞ (fun y : Base => planeComplexFrame (d (y 1))) :=
    planeComplexFrame_smooth.comp (hd.comp (contDiff_apply ℝ ℝ 1))
  have hJ := (planeComplexFrame_invertible hx).contDiffAt_map_inverse.comp x hF.contDiffAt
  have hD := (hJ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hN.differentiableAt (by simp)).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have he := congrArg (fun L => L v) hD.fderiv
  change (fderiv ℝ (fun y : Base => (planeComplexFrame (d (y 1))).inverse (N y)) x) v = _
  simpa [Function.comp_def,hz] using he
lemma axisNormalizedDefect_axis {d : ℝ → Base} {N : Base → Base} {p q t : ℝ}
    (hd : d t ≠ 0) (he : N (crosscapAxis t) = ((t-p)*(t-q)) • d t) :
    axisNormalizedDefect d N (crosscapAxis t) = ![(t-p)*(t-q),0] := by
  change (planeComplexFrame (d t)).inverse (N (crosscapAxis t)) = _
  rw [he,planeComplexFrame_inverse_axis hd]
lemma injective_second_column_nonzero (L : Base →L[ℝ] Base)
    (hL : Function.Surjective L) (haxis : (L (![0,1] : Base)) 1 = 0) :
    (L (![1,0] : Base)) 1 ≠ 0 := by
  intro hz
  obtain ⟨v,hv⟩ := hL (![0,1] : Base)
  have hsplit : v = v 0 • (![1,0] : Base)+v 1 • (![0,1] : Base) := by
    ext i
    fin_cases i <;> simp
  have he := congrFun hv 1
  rw [hsplit,map_add,map_smul,map_smul] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,haxis,mul_zero,add_zero,
    Matrix.cons_val_one,Matrix.cons_val_zero] at he
  norm_num at he
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma axisNormalizedDefect_derivative_bijective {d : ℝ → Base} (hd : ContDiff ℝ ∞ d)
    {N : Base → Base} {x : Base} (hN : ContDiffAt ℝ ∞ N x)
    (hx : d (x 1) ≠ 0) (hz : N x = 0) (hD : Function.Bijective (fderiv ℝ N x)) :
    Function.Bijective (fderiv ℝ (axisNormalizedDefect d N) x) := by
  rw [axisNormalizedDefect_fderiv_zero hd hN hx hz]
  exact (planeComplexFrame_invertible hx).inverse.bijective.comp hD
lemma normalized_axis_derivative {G : Base → Base} {p q t : ℝ}
    (hG : ContDiffAt ℝ ∞ G (crosscapAxis t)) {W : Set ℝ} (hW : IsOpen W) (ht : t ∈ W)
    (haxis : ∀ s ∈ W, G (crosscapAxis s) = ![(s-p)*(s-q),0]) :
    fderiv ℝ G (crosscapAxis t) (![0,1] : Base) = ![(t-p)+(t-q),0] := by
  have he : G ∘ crosscapAxis =ᶠ[𝓝 t] fun s => (![(s-p)*(s-q),0] : Base) := by
    filter_upwards [hW.mem_nhds ht] with s hs
    exact haxis s hs
  have hd := (hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    crosscapAxis.hasFDerivAt.hasDerivAt
  have hp : HasDerivAt (fun s : ℝ => (![(s-p)*(s-q),0] : Base))
      (![(t-p)+(t-q),0] : Base) t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (((hasDerivAt_id t).sub_const p).mul ((hasDerivAt_id t).sub_const q)).congr_deriv (by simp [add_comm])
    · exact hasDerivAt_const t 0
  have hj := he.deriv_eq.trans hp.deriv
  exact (by simpa only [crosscapAxis_apply] using hd.deriv.symm.trans hj)
lemma normalized_axis_transverse_nonzero {G : Base → Base} {p q t : ℝ}
    (hG : ContDiffAt ℝ ∞ G (crosscapAxis t)) {W : Set ℝ} (hW : IsOpen W) (ht : t ∈ W)
    (haxis : ∀ s ∈ W, G (crosscapAxis s) = ![(s-p)*(s-q),0])
    (hD : Function.Bijective (fderiv ℝ G (crosscapAxis t))) :
    (fderiv ℝ G (crosscapAxis t) (![1,0] : Base)) 1 ≠ 0 := by
  apply injective_second_column_nonzero _ hD.2
  rw [normalized_axis_derivative hG hW ht haxis]
  rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem normalized_two_zero_axis_framed {N : Base → Base} {U : Set Base} (hU : IsOpen U)
    (hN : ContDiffOn ℝ ∞ N U) {p q : ℝ} (hpq : p < q)
    (haxis : ∀ t ∈ Icc p q, crosscapAxis t ∈ U)
    (hz : ∀ x ∈ U, N x = 0 ↔ x = crosscapAxis p ∨ x = crosscapAxis q)
    (hDp : Function.Bijective (fderiv ℝ N (crosscapAxis p)))
    (hDq : Function.Bijective (fderiv ℝ N (crosscapAxis q))) :
    ∃ (d : ℝ → Base) (O : Set Base) (W : Set ℝ), ContDiff ℝ ∞ d ∧
      IsOpen O ∧ O ⊆ U ∧ IsOpen W ∧ Icc p q ⊆ W ∧ (∀ t ∈ W, crosscapAxis t ∈ O) ∧
      ContDiffOn ℝ ∞ (axisNormalizedDefect d N) O ∧
      (∀ t ∈ W, axisNormalizedDefect d N (crosscapAxis t) = ![(t-p)*(t-q),0]) ∧
      (∀ x ∈ O, axisNormalizedDefect d N x = 0 ↔ x = crosscapAxis p ∨ x = crosscapAxis q) ∧
      Function.Bijective (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis p)) ∧
      Function.Bijective (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis q)) ∧
      (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis p) (![1,0] : Base)) 1 ≠ 0 ∧
      (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis q) (![1,0] : Base)) 1 ≠ 0 ∧
      (∀ x ∈ O, d (x 1) ≠ 0) := by
  obtain ⟨d,V,hd,hV,hKV,hn,he⟩ := two_zero_axis_factor hU hN hpq haxis hz hDp hDq
  let O := U ∩ {x : Base | d (x 1) ≠ 0}
  have hO : IsOpen O := hU.inter
    (isOpen_ne.preimage (hd.continuous.comp (continuous_apply 1)))
  let W := V ∩ crosscapAxis ⁻¹' O
  have hW : IsOpen W := hV.inter (hO.preimage crosscapAxis.continuous)
  have hKW : Icc p q ⊆ W := by
    intro t ht
    refine ⟨hKV ht,haxis t ht,?_⟩
    simpa only [mem_ofPred_eq,crosscapAxis_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using hn t ht
  have hGO : ContDiffOn ℝ ∞ (axisNormalizedDefect d N) O := by
    intro x hx
    exact (axisNormalizedDefect_smoothAt hd (hN.contDiffAt (hU.mem_nhds hx.1)) hx.2).contDiffWithinAt
  have hGa : ∀ t ∈ W, axisNormalizedDefect d N (crosscapAxis t) = ![(t-p)*(t-q),0] := by
    intro t ht
    apply axisNormalizedDefect_axis
    · simpa only [mem_ofPred_eq,crosscapAxis_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using ht.2.2
    · exact he t ht.1
  have hpW := hKW (left_mem_Icc.mpr hpq.le)
  have hqW := hKW (right_mem_Icc.mpr hpq.le)
  have hGp := hGO.contDiffAt (hO.mem_nhds hpW.2)
  have hGq := hGO.contDiffAt (hO.mem_nhds hqW.2)
  have hDpG : Function.Bijective (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis p)) :=
    axisNormalizedDefect_derivative_bijective hd
      (hN.contDiffAt (hU.mem_nhds hpW.2.1)) hpW.2.2
      ((hz _ hpW.2.1).mpr (Or.inl rfl)) hDp
  have hDqG : Function.Bijective (fderiv ℝ (axisNormalizedDefect d N) (crosscapAxis q)) :=
    axisNormalizedDefect_derivative_bijective hd
      (hN.contDiffAt (hU.mem_nhds hqW.2.1)) hqW.2.2
      ((hz _ hqW.2.1).mpr (Or.inr rfl)) hDq
  refine ⟨d,O,W,hd,hO,inter_subset_left,hW,hKW,fun _ ht => ht.2,hGO,hGa,?_,hDpG,hDqG,
    normalized_axis_transverse_nonzero hGp hW hpW hGa hDpG,
    normalized_axis_transverse_nonzero hGq hW hqW hGa hDqG,fun _ hx => hx.2⟩
  intro x hx
  change (planeComplexFrame (d (x 1))).inverse (N x) = 0 ↔ _
  rw [←(map_zero (planeComplexFrame (d (x 1))).inverse)]
  exact (planeComplexFrame_invertible hx.2).inverse.injective.eq_iff.trans (hz x hx.1)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def normalizedAxisPolynomial (p q : ℝ) (x : Base) : Base :=
  ![(x 1-p)*(x 1-q),0]
public def normalTransverse (G : Base → Base) (t : ℝ) : Base :=
  fderiv ℝ G (crosscapAxis t) (![1,0] : Base)
public def normalizedLinearModel (G : Base → Base) (p q : ℝ) (x : Base) : Base :=
  normalizedAxisPolynomial p q x+x 0 • normalTransverse G (x 1)
lemma normalizedAxisPolynomial_smooth (p q : ℝ) :
    ContDiff ℝ ∞ (normalizedAxisPolynomial p q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [normalizedAxisPolynomial] <;> fun_prop
lemma normalTransverse_smooth {G : Base → Base} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (normalTransverse G) :=
  ((hG.fderiv_right (m := ∞) (by simp)).comp crosscapAxis.contDiff).clm_apply contDiff_const
lemma normalizedLinearModel_smooth {G : Base → Base} (hG : ContDiff ℝ ∞ G) (p q : ℝ) :
    ContDiff ℝ ∞ (normalizedLinearModel G p q) :=
  (normalizedAxisPolynomial_smooth p q).add ((contDiff_apply ℝ ℝ 0).smul
    ((normalTransverse_smooth hG).comp (contDiff_apply ℝ ℝ 1)))
lemma normalizedLinearModel_axis (G : Base → Base) (p q t : ℝ) :
    normalizedLinearModel G p q (crosscapAxis t) = ![(t-p)*(t-q),0] := by
  simp [normalizedLinearModel,normalizedAxisPolynomial,crosscapAxis_apply]
lemma normalizedAxisPolynomial_hasFDerivAt (p q : ℝ) (x : Base) :
    HasFDerivAt (normalizedAxisPolynomial p q)
      ((ContinuousLinearMap.proj 1 : Base →L[ℝ] ℝ).smulRight (![(x 1-p)+(x 1-q),0] : Base)) x := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).sub_const p).mul
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x).sub_const q)).smul_const
      (![1,0] : Base)
  have heq : normalizedAxisPolynomial p q =
      fun y : Base => ((fun x : Base => x 1 - p) * fun x : Base => x 1 - q) y • (![1, 0] : Base) := by
    funext y; ext i; fin_cases i <;> simp [normalizedAxisPolynomial]
  rw [heq]
  refine h.congr_fderiv ?_
  ext v i; fin_cases i <;> simp; ring
lemma normalizedLinearModel_fderiv_axis {G : Base → Base} (hG : ContDiff ℝ ∞ G)
    (p q t : ℝ) :
    fderiv ℝ (normalizedLinearModel G p q) (crosscapAxis t) =
      (ContinuousLinearMap.proj 1).smulRight (![(t-p)+(t-q),0] : Base)+
      (ContinuousLinearMap.proj 0).smulRight (normalTransverse G t) := by
  have hA := normalizedAxisPolynomial_hasFDerivAt p q (crosscapAxis t)
  have ha := ((normalTransverse_smooth hG).differentiable (by simp) t).hasFDerivAt.comp
    (crosscapAxis t) (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (crosscapAxis t))
  have hh := hA.add ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (crosscapAxis t)).smul ha)
  have he := hh.fderiv
  change fderiv ℝ (normalizedLinearModel G p q) (crosscapAxis t) = _ at he
  simpa [crosscapAxis_apply] using he
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma compact_fixed_value_neighborhood {E F : Type*} [TopologicalSpace E]
    [PseudoMetricSpace F] {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ × E → F} (hf : Continuous f) (p : E) (v : F)
    (hfix : ∀ t ∈ K, f (t,p) = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∀ t ∈ K, ∀ x ∈ U, dist (f (t,x)) v < ε := by
  let O : Set (ℝ × E) := f ⁻¹' ball v ε
  have hO : IsOpen O := isOpen_ball.preimage hf
  have hsub : K ×ˢ {p} ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have he : x = p := hx
    subst x
    change f (t,p) ∈ ball v ε
    simpa [hfix t ht] using hε
  obtain ⟨V,U,hV,hU,hKV,hpU,hVU⟩ := generalized_tube_lemma hK isCompact_singleton hO hsub
  refine ⟨U,hU,hpU (by simp),?_⟩
  intro t ht x hx
  exact hVU ⟨hKV ht,hx⟩
theorem compact_fixed_jet_injectivity {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → (Base × ℝ) → ProjectionTarget 3)
    (hF : ∀ t ∈ K, ContDiff ℝ ∞ (F t))
    (hD : Continuous (fun z : ℝ × (Base × ℝ) => fderiv ℝ (F z.1) z.2))
    (p : Base × ℝ) (L : (Base × ℝ) ≃L[ℝ] ProjectionTarget 3)
    (hfix : ∀ t ∈ K, fderiv ℝ (F t) p = L.toContinuousLinearMap) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, (ball p r).InjOn (F t) := by
  let c := (2*(‖L.symm.toContinuousLinearMap‖+1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : ‖L.symm.toContinuousLinearMap‖*c < 1 := by
    dsimp [c]
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [norm_nonneg L.symm.toContinuousLinearMap]
  obtain ⟨U,hU,hpU,hnear⟩ := compact_fixed_value_neighborhood hK hD p
    L.toContinuousLinearMap hfix hc
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hpU
  refine ⟨r,hr,?_⟩
  intro t ht
  apply near_equiv_derivative_injOn L (fun x _ => (hF t ht).differentiable (by simp) x)
    (convex_ball p r) hc.le hsmall
  intro x hx
  exact (show ‖fderiv ℝ (F t) x-L.toContinuousLinearMap‖ < c from by
    simpa only [dist_eq_norm] using hnear t ht x (hrU hx)).le
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma near_plane_equiv_derivative_injOn (L : Base ≃L[ℝ] Base)
    {g : Base → Base} {S : Set Base} (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hS : Convex ℝ S) {c : ℝ}
    (hsmall : ‖L.symm.toContinuousLinearMap‖*c < 1)
    (hbound : ∀ x ∈ S, ‖fderiv ℝ g x-L.toContinuousLinearMap‖ ≤ c) :
    S.InjOn g := by
  intro x hx y hy heq
  have hd : ∀ z ∈ S, DifferentiableAt ℝ (fun z => g z-L z) z :=
    fun z hz => (hg z hz).sub L.differentiableAt
  have hb : ∀ z ∈ S, ‖fderiv ℝ (fun z => g z-L z) z‖ ≤ c := by
    intro z hz
    rw [fderiv_fun_sub (hg z hz) L.differentiableAt,L.fderiv]
    exact hbound z hz
  have herr := hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy
  have hL : ‖L (y-x)‖ ≤ c*‖y-x‖ := by
    have he : (g y-L y)-(g x-L x) = -L (y-x) := by
      rw [←heq,map_sub]
      abel
    rw [he,norm_neg] at herr
    exact herr
  have hback : ‖y-x‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖L (y-x)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using
      L.symm.toContinuousLinearMap.le_opNorm (L (y-x))
  have hn : ‖y-x‖ = 0 := by
    have hh := hback.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem compact_plane_jet_injectivity {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → Base → Base) (hF : ∀ t ∈ K, ContDiff ℝ ∞ (F t))
    (hD : Continuous (fun z : ℝ × Base => fderiv ℝ (F z.1) z.2)) (p : Base)
    (hI : ∀ t ∈ K, Function.Bijective (fderiv ℝ (F t) p)) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, (ball p r).InjOn (F t) := by
  have hJ : ContinuousOn (fun t => (fderiv ℝ (F t) p).inverse) K := by
    intro t ht
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (F t) p)
      (LinearMap.ker_eq_bot.mpr (hI t ht).1) (LinearMap.range_eq_top.mpr (hI t ht).2)
    have hi : (fderiv ℝ (F t) p).IsInvertible := ⟨L,rfl⟩
    have hinv : ContDiffAt ℝ 0 ContinuousLinearMap.inverse (fderiv ℝ (F t) p) :=
      hi.contDiffAt_map_inverse
    have hP : Continuous (fun s : ℝ => fderiv ℝ (F s) p) :=
      hD.comp (continuous_id.prodMk continuous_const)
    have hJt : ContinuousAt (fun s : ℝ => (fderiv ℝ (F s) p).inverse) t :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun s : ℝ => fderiv ℝ (F s) p) hinv.continuousAt hP.continuousAt
    exact hJt.continuousWithinAt
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hJ
  let c : ℝ := (2*(|C|+1))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hdiff : Continuous (fun z : ℝ × Base =>
      fderiv ℝ (F z.1) z.2-fderiv ℝ (F z.1) p) :=
    hD.sub (hD.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨U,hU,hpU,hnear⟩ := compact_fixed_value_neighborhood hK hdiff p
    (0 : Base →L[ℝ] Base) (fun _ _ => sub_self _) hc
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU p hpU
  refine ⟨r,hr,?_⟩
  intro t ht
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (F t) p)
    (LinearMap.ker_eq_bot.mpr (hI t ht).1) (LinearMap.range_eq_top.mpr (hI t ht).2)
  have hLI : (fderiv ℝ (F t) p).inverse = L.symm.toContinuousLinearMap := by
    change (L.toContinuousLinearMap).inverse = _
    exact ContinuousLinearMap.inverse_equiv L
  have hLn : ‖L.symm.toContinuousLinearMap‖ ≤ |C| := by
    rw [←hLI]
    exact (hC t ht).trans (le_abs_self C)
  apply near_plane_equiv_derivative_injOn L
    (fun x _ => (hF t ht).differentiable (by simp) x) (convex_ball p r) (c := c)
  · calc
      _ ≤ |C| * c := mul_le_mul_of_nonneg_right hLn hc.le
      _ < 1 := by
        dsimp [c]
        rw [←div_eq_mul_inv]
        apply (div_lt_iff₀ (by positivity)).mpr
        linarith [abs_nonneg C]
  · intro x hx
    have hh : ‖fderiv ℝ (F t) x-fderiv ℝ (F t) p‖ < c := by
      simpa only [dist_zero_right] using hnear t ht x (hrU hx)
    exact hh.le
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma compact_nonzero_locus_open {K : Set ℝ} (hK : IsCompact K)
    {F : ℝ → Base → Base} (hF : Continuous (fun z : ℝ × Base => F z.1 z.2)) :
    IsOpen {x | ∀ t ∈ K, F t x ≠ 0} := by
  let O := {z : ℝ × Base | F z.1 z.2 ≠ 0}
  have hO : IsOpen O := isOpen_ne.preimage hF
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hsub : K ×ˢ {x} ⊆ O := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have he : y = x := hy
    subst y
    exact hx t ht
  obtain ⟨V,U,_hV,hU,hKV,hxU,hVU⟩ := generalized_tube_lemma hK isCompact_singleton hO hsub
  apply Filter.mem_of_superset (hU.mem_nhds (hxU (by simp)))
  intro y hy t ht
  exact hVU (show (t,y) ∈ V ×ˢ U from ⟨hKV ht,hy⟩)
theorem compact_plane_zero_isolation {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → Base → Base) (hF : ∀ t ∈ K, ContDiff ℝ ∞ (F t))
    (hD : Continuous (fun z : ℝ × Base => fderiv ℝ (F z.1) z.2)) (p : Base)
    (hI : ∀ t ∈ K, Function.Bijective (fderiv ℝ (F t) p))
    (hz : ∀ t ∈ K, F t p = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ K, ∀ x ∈ ball p r, F t x = 0 ↔ x = p := by
  obtain ⟨r,hr,hri⟩ := compact_plane_jet_injectivity hK F hF hD p hI
  refine ⟨r,hr,?_⟩
  intro t ht x hx
  constructor
  · intro he
    exact hri t ht hx (mem_ball_self hr) (he.trans (hz t ht).symm)
  · rintro rfl
    exact hz t ht
theorem compact_two_zero_rectangle {K : Set ℝ} (hK : IsCompact K)
    (F : ℝ → Base → Base) (hF : ∀ t ∈ K, ContDiff ℝ ∞ (F t))
    (hFc : Continuous (fun z : ℝ × Base => F z.1 z.2))
    (hD : Continuous (fun z : ℝ × Base => fderiv ℝ (F z.1) z.2))
    {p q : ℝ} (hpq : p < q)
    (haxis : ∀ t ∈ K, ∀ s ∈ Icc p q, F t (crosscapAxis s) = ![(s-p)*(s-q),0])
    (hIp : ∀ t ∈ K, Function.Bijective (fderiv ℝ (F t) (crosscapAxis p)))
    (hIq : ∀ t ∈ K, Function.Bijective (fderiv ℝ (F t) (crosscapAxis q))) :
    ∃ (r : ℝ) (O : Set Base), 0 < r ∧ IsOpen O ∧
      (∀ x ∈ Icc (-r) r, ∀ s ∈ Icc (p-r) (q+r), (![x,s] : Base) ∈ O) ∧
      ∀ t ∈ K, ∀ x ∈ O, F t x = 0 ↔ x = crosscapAxis p ∨ x = crosscapAxis q := by
  have hzp : ∀ t ∈ K, F t (crosscapAxis p) = 0 := by
    intro t ht
    rw [haxis t ht p (left_mem_Icc.mpr hpq.le)]
    ext i
    fin_cases i <;> simp
  have hzq : ∀ t ∈ K, F t (crosscapAxis q) = 0 := by
    intro t ht
    rw [haxis t ht q (right_mem_Icc.mpr hpq.le)]
    ext i
    fin_cases i <;> simp
  obtain ⟨rp,hrp,hp⟩ := compact_plane_zero_isolation hK F hF hD _ hIp hzp
  obtain ⟨rq,hrq,hq⟩ := compact_plane_zero_isolation hK F hF hD _ hIq hzq
  let U : Set Base := {x | ∀ t ∈ K, F t x ≠ 0}
  let O := (ball (crosscapAxis p) rp ∪ ball (crosscapAxis q) rq) ∪ U
  have hO : IsOpen O := (isOpen_ball.union isOpen_ball).union (compact_nonzero_locus_open hK hFc)
  have hAO : ∀ s ∈ Icc p q, crosscapAxis s ∈ O := by
    intro s hs
    by_cases hsp : s = p
    · subst s
      exact Or.inl (Or.inl (mem_ball_self hrp))
    by_cases hsq : s = q
    · subst s
      exact Or.inl (Or.inr (mem_ball_self hrq))
    apply Or.inr
    intro t ht he
    have he0 := congrFun he 0
    rw [haxis t ht s hs] at he0
    have hmul : (s-p)*(s-q) = 0 := he0
    rcases mul_eq_zero.mp hmul with hh | hh
    · exact hsp (sub_eq_zero.mp hh)
    · exact hsq (sub_eq_zero.mp hh)
  obtain ⟨r,hr,hrect⟩ := compact_axis_rectangle hpq.le hO
    (by simpa only [crosscapAxis_apply] using hAO)
  refine ⟨r,O,hr,hO,hrect,?_⟩
  intro t ht x hx
  constructor
  · intro hz
    rcases hx with (hxp | hxq) | hxU
    · exact Or.inl ((hp t ht x hxp).mp hz)
    · exact Or.inr ((hq t ht x hxq).mp hz)
    · exact False.elim (hxU t ht hz)
  · rintro (rfl | rfl)
    · exact hzp t ht
    · exact hzq t ht
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma plane_map_columns (L : Base →L[ℝ] Base) :
    L = (ContinuousLinearMap.proj 0).smulRight (L (![1,0] : Base))+
      (ContinuousLinearMap.proj 1).smulRight (L (![0,1] : Base)) := by
  ext v : 1
  have hv : v = v 0 • (![1,0] : Base)+v 1 • (![0,1] : Base) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl
lemma normalizedLinearModel_fderiv_eq {G : Base → Base} (hG : ContDiff ℝ ∞ G)
    {p q t : ℝ} {W : Set ℝ} (hW : IsOpen W) (ht : t ∈ W)
    (haxis : ∀ s ∈ W, G (crosscapAxis s) = ![(s-p)*(s-q),0]) :
    fderiv ℝ (normalizedLinearModel G p q) (crosscapAxis t) = fderiv ℝ G (crosscapAxis t) := by
  rw [normalizedLinearModel_fderiv_axis hG]
  rw [←normalized_axis_derivative hG.contDiffAt hW ht haxis]
  change (ContinuousLinearMap.proj 1 : Base →L[ℝ] ℝ).smulRight (fderiv ℝ G (crosscapAxis t) (![0,1] : Base))+
    (ContinuousLinearMap.proj 0 : Base →L[ℝ] ℝ).smulRight (fderiv ℝ G (crosscapAxis t) (![1,0] : Base)) = _
  rw [add_comm]
  exact (plane_map_columns _).symm
public def linearDefectHomotopy (G : Base → Base) (p q s : ℝ) (x : Base) : Base :=
  (1-s) • G x+s • normalizedLinearModel G p q x
lemma linearDefectHomotopy_smooth {G : Base → Base} (hG : ContDiff ℝ ∞ G) (p q : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Base => linearDefectHomotopy G p q z.1 z.2) :=
  ((contDiff_const.sub contDiff_fst).smul (hG.comp contDiff_snd)).add
    (contDiff_fst.smul ((normalizedLinearModel_smooth hG p q).comp contDiff_snd))
lemma linearDefectHomotopy_fderiv {G : Base → Base} (hG : ContDiff ℝ ∞ G) (p q s : ℝ) (x : Base) :
    fderiv ℝ (linearDefectHomotopy G p q s) x =
      (1-s) • fderiv ℝ G x+s • fderiv ℝ (normalizedLinearModel G p q) x := by
  exact (((hG.differentiable (by simp) x).hasFDerivAt.const_smul (1-s)).add
    (((normalizedLinearModel_smooth hG p q).differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv
lemma linearDefectHomotopy_axis {G : Base → Base} {p q t : ℝ}
    (he : G (crosscapAxis t) = ![(t-p)*(t-q),0]) (s : ℝ) :
    linearDefectHomotopy G p q s (crosscapAxis t) = ![(t-p)*(t-q),0] := by
  rw [linearDefectHomotopy,he,normalizedLinearModel_axis,←add_smul]
  simp
lemma linearDefectHomotopy_jet {G : Base → Base} (hG : ContDiff ℝ ∞ G)
    {p q t : ℝ} {W : Set ℝ} (hW : IsOpen W) (ht : t ∈ W)
    (haxis : ∀ s ∈ W, G (crosscapAxis s) = ![(s-p)*(s-q),0]) (s : ℝ) :
    fderiv ℝ (linearDefectHomotopy G p q s) (crosscapAxis t) = fderiv ℝ G (crosscapAxis t) := by
  rw [linearDefectHomotopy_fderiv hG,normalizedLinearModel_fderiv_eq hG hW ht haxis,
    ←add_smul]
  simp
theorem linearDefectHomotopy_two_zeros {G : Base → Base} (hG : ContDiff ℝ ∞ G)
    {p q : ℝ} (hpq : p < q) {W : Set ℝ} (hW : IsOpen W) (hKW : Icc p q ⊆ W)
    (haxis : ∀ t ∈ W, G (crosscapAxis t) = ![(t-p)*(t-q),0])
    (hIp : Function.Bijective (fderiv ℝ G (crosscapAxis p)))
    (hIq : Function.Bijective (fderiv ℝ G (crosscapAxis q))) :
    ∃ (r : ℝ) (O : Set Base), 0 < r ∧ IsOpen O ∧
      (∀ x ∈ Icc (-r) r, ∀ t ∈ Icc (p-r) (q+r), (![x,t] : Base) ∈ O) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ O, linearDefectHomotopy G p q s x = 0 ↔
        x = crosscapAxis p ∨ x = crosscapAxis q := by
  have hsmooth := linearDefectHomotopy_smooth hG p q
  have hFs : ∀ s ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (linearDefectHomotopy G p q s) := by
    intro s _
    exact hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hD : Continuous (fun z : ℝ × Base => fderiv ℝ (linearDefectHomotopy G p q z.1) z.2) := by
    simp_rw [linearDefectHomotopy_fderiv hG]
    exact ((continuous_const.sub continuous_fst).smul
      ((hG.continuous_fderiv (by simp)).comp continuous_snd)).add
      (continuous_fst.smul (((normalizedLinearModel_smooth hG p q).continuous_fderiv (by simp)).comp continuous_snd))
  apply compact_two_zero_rectangle isCompact_Icc _ hFs hsmooth.continuous hD hpq
  · intro s _ t ht
    exact linearDefectHomotopy_axis (haxis t (hKW ht)) s
  · intro s _
    rw [linearDefectHomotopy_jet hG hW (hKW (left_mem_Icc.mpr hpq.le)) haxis]
    exact hIp
  · intro s _
    rw [linearDefectHomotopy_jet hG hW (hKW (right_mem_Icc.mpr hpq.le)) haxis]
    exact hIq
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def triangularPlaneJet (a b c : ℝ) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.proj 0).smulRight (![a,b] : Base)+
    (ContinuousLinearMap.proj 1).smulRight (![c,0] : Base)
lemma triangularPlaneJet_bijective {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    Function.Bijective (triangularPlaneJet a b c) := by
  have hi : Function.Injective (triangularPlaneJet a b c) := by
    intro u v he
    have h1 : u 0 = v 0 := by
      have hh := congrFun he 1
      simp [triangularPlaneJet] at hh
      exact hh.resolve_right hb
    have h0 := congrFun he 0
    simp only [triangularPlaneJet,add_apply,ContinuousLinearMap.smulRight_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero] at h0
    rw [h1] at h0
    have h2 : u 1 = v 1 := mul_right_cancel₀ hc (add_left_cancel h0)
    ext i
    fin_cases i
    · exact h1
    · exact h2
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (triangularPlaneJet a b c).toLinearMap) rfl).mp hi⟩
lemma plane_jet_bijective_of_columns (L : Base →L[ℝ] Base) {c : ℝ}
    (hc : c ≠ 0) (he : L (![0,1] : Base) = ![c,0])
    (hb : (L (![1,0] : Base)) 1 ≠ 0) : Function.Bijective L := by
  have hL : L = triangularPlaneJet (L ![1,0] 0) (L ![1,0] 1) c := by
    rw [plane_map_columns L,he]
    ext v i
    fin_cases i <;> simp [triangularPlaneJet]
  rw [hL]
  exact triangularPlaneJet_bijective hb hc
lemma convex_same_sign_ne_zero {a b s : ℝ} (hab : 0 < a*b) (hs : s ∈ Icc (0:ℝ) 1) :
    (1-s)*a+s*b ≠ 0 := by
  rcases mul_pos_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hpos : 0 < (1-s)*a+s*b := by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg hs.1 hb.le)
      · simpa using hb
    exact hpos.ne'
  · have hneg : (1-s)*a+s*b < 0 := by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
          (mul_nonpos_of_nonneg_of_nonpos hs.1 hb.le)
      · simpa using hb
    exact hneg.ne
lemma convex_plane_jets_bijective (L J : Base →L[ℝ] Base) {c s : ℝ}
    (hc : c ≠ 0) (hL : L (![0,1] : Base) = ![c,0])
    (hJ : J (![0,1] : Base) = ![c,0])
    (hprod : 0 < (L (![1,0] : Base) 1)*(J (![1,0] : Base) 1))
    (hs : s ∈ Icc (0:ℝ) 1) : Function.Bijective ((1-s) • L+s • J) := by
  apply plane_jet_bijective_of_columns _ hc
  · simp only [add_apply,smul_apply,hL,hJ]
    rw [←add_smul]
    simp
  · change (1-s)*(L (![1,0] : Base) 1)+s*(J (![1,0] : Base) 1) ≠ 0
    exact convex_same_sign_ne_zero hprod hs
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
public def nonzeroSign (r : ℝ) : ℝ := if 0 < r then 1 else -1
public def endpointSignModel (p q a b t : ℝ) : ℝ :=
  ((q-t)/(q-p))*nonzeroSign a+((t-p)/(q-p))*nonzeroSign b
lemma nonzeroSign_mul_pos {r : ℝ} (hr : r ≠ 0) : 0 < r*nonzeroSign r := by
  by_cases hp : 0 < r
  · simp [nonzeroSign,hp]
  · have hn : r < 0 := lt_of_le_of_ne (le_of_not_gt hp) hr
    simp [nonzeroSign,hp,hn]
lemma endpointSignModel_left {p q a b : ℝ} (hpq : p ≠ q) :
    endpointSignModel p q a b p = nonzeroSign a := by
  simp [endpointSignModel,sub_ne_zero.mpr hpq.symm]
lemma endpointSignModel_right {p q a b : ℝ} (hpq : p ≠ q) :
    endpointSignModel p q a b q = nonzeroSign b := by
  simp [endpointSignModel,sub_ne_zero.mpr hpq.symm]
lemma endpointSignModel_smooth (p q a b : ℝ) :
    ContDiff ℝ ∞ (endpointSignModel p q a b) := by
  unfold endpointSignModel
  fun_prop
lemma endpointSignModel_left_mul_pos {p q a b : ℝ} (hpq : p ≠ q) (ha : a ≠ 0) :
    0 < a*endpointSignModel p q a b p := by
  rw [endpointSignModel_left hpq]
  exact nonzeroSign_mul_pos ha
lemma endpointSignModel_right_mul_pos {p q a b : ℝ} (hpq : p ≠ q) (hb : b ≠ 0) :
    0 < b*endpointSignModel p q a b q := by
  rw [endpointSignModel_right hpq]
  exact nonzeroSign_mul_pos hb
lemma endpointSignModel_same {p q a b : ℝ} (hpq : p ≠ q)
    (hsame : nonzeroSign a = nonzeroSign b) (t : ℝ) :
    endpointSignModel p q a b t = nonzeroSign a := by
  unfold endpointSignModel
  rw [←hsame]
  field_simp [sub_ne_zero.mpr hpq.symm]
  ring
lemma endpointSignModel_opposite {p q a b : ℝ} (hpq : p ≠ q)
    (hopp : nonzeroSign b = -nonzeroSign a) (t : ℝ) :
    endpointSignModel p q a b t = ((p+q-2*t)/(q-p))*nonzeroSign a := by
  unfold endpointSignModel
  rw [hopp]
  field_simp [sub_ne_zero.mpr hpq.symm]
  ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def diagonalDefectModel (b : ℝ → ℝ) (p q : ℝ) (x : Base) : Base :=
  normalizedAxisPolynomial p q x+(x 0*b (x 1)) • (![0,1] : Base)
lemma diagonalDefectModel_smooth {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (p q : ℝ) :
    ContDiff ℝ ∞ (diagonalDefectModel b p q) := by
  unfold diagonalDefectModel
  exact (normalizedAxisPolynomial_smooth p q).add
    (((contDiff_apply ℝ ℝ 0).mul (hb.comp (contDiff_apply ℝ ℝ 1))).smul contDiff_const)
lemma diagonalDefectModel_apply (b : ℝ → ℝ) (p q : ℝ) (x : Base) :
    diagonalDefectModel b p q x = ![(x 1-p)*(x 1-q),x 0*b (x 1)] := by
  ext i
  fin_cases i <;> simp [diagonalDefectModel,normalizedAxisPolynomial]
lemma diagonalDefectModel_axis (b : ℝ → ℝ) (p q t : ℝ) :
    diagonalDefectModel b p q (crosscapAxis t) = ![(t-p)*(t-q),0] := by
  simp [diagonalDefectModel_apply,crosscapAxis_apply]
lemma diagonalDefectModel_fderiv_axis {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (p q t : ℝ) :
    fderiv ℝ (diagonalDefectModel b p q) (crosscapAxis t) =
      triangularPlaneJet 0 (b t) ((t-p)+(t-q)) := by
  have hb' := (hb.differentiable (by simp) t).hasFDerivAt.comp
    (crosscapAxis t) (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (crosscapAxis t))
  have hh := (normalizedAxisPolynomial_hasFDerivAt p q (crosscapAxis t)).add
    (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (crosscapAxis t)).mul hb').smul_const
      (![0,1] : Base))
  change HasFDerivAt (diagonalDefectModel b p q) _ _ at hh
  rw [hh.fderiv]
  ext v i
  fin_cases i <;> simp [triangularPlaneJet,crosscapAxis_apply]
  ring
lemma diagonalDefectModel_zero_iff {b : ℝ → ℝ} {p q : ℝ}
    (hp : b p ≠ 0) (hq : b q ≠ 0) (x : Base) :
    diagonalDefectModel b p q x = 0 ↔ x = crosscapAxis p ∨ x = crosscapAxis q := by
  rw [diagonalDefectModel_apply]
  constructor
  · intro he
    have h0 : (x 1-p)*(x 1-q) = 0 := congrFun he 0
    have h1 : x 0*b (x 1) = 0 := congrFun he 1
    rcases mul_eq_zero.mp h0 with h | h
    · have hx : x 1 = p := sub_eq_zero.mp h
      rw [hx] at h1
      have hz := (mul_eq_zero.mp h1).resolve_right hp
      left
      ext i
      fin_cases i <;> simp [crosscapAxis_apply,hz,hx]
    · have hx : x 1 = q := sub_eq_zero.mp h
      rw [hx] at h1
      have hz := (mul_eq_zero.mp h1).resolve_right hq
      right
      ext i
      fin_cases i <;> simp [crosscapAxis_apply,hz,hx]
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [crosscapAxis_apply]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def planeDefectInterpolation (F G : Base → Base) (s : ℝ) (x : Base) : Base :=
  (1-s) • F x+s • G x
lemma planeDefectInterpolation_smooth {F G : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : ℝ × Base => planeDefectInterpolation F G z.1 z.2) :=
  ((contDiff_const.sub contDiff_fst).smul (hF.comp contDiff_snd)).add
    (contDiff_fst.smul (hG.comp contDiff_snd))
lemma planeDefectInterpolation_fderiv {F G : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (s : ℝ) (x : Base) :
    fderiv ℝ (planeDefectInterpolation F G s) x =
      (1-s) • fderiv ℝ F x+s • fderiv ℝ G x :=
  (((hF.differentiable (by simp) x).hasFDerivAt.const_smul (1-s)).add
    ((hG.differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv
lemma planeDefectInterpolation_axis {F G : Base → Base} {p q t : ℝ}
    (hF : F (crosscapAxis t) = ![(t-p)*(t-q),0])
    (hG : G (crosscapAxis t) = ![(t-p)*(t-q),0]) (s : ℝ) :
    planeDefectInterpolation F G s (crosscapAxis t) = ![(t-p)*(t-q),0] := by
  rw [planeDefectInterpolation,hF,hG,←add_smul]
  simp
theorem planeDefectInterpolation_two_zeros {F G : Base → Base}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {p q : ℝ} (hpq : p < q) {W : Set ℝ} (hW : IsOpen W) (hKW : Icc p q ⊆ W)
    (hFa : ∀ t ∈ W, F (crosscapAxis t) = ![(t-p)*(t-q),0])
    (hGa : ∀ t ∈ W, G (crosscapAxis t) = ![(t-p)*(t-q),0])
    (hsp : 0 < (fderiv ℝ F (crosscapAxis p) ![1,0] 1)*
      (fderiv ℝ G (crosscapAxis p) ![1,0] 1))
    (hsq : 0 < (fderiv ℝ F (crosscapAxis q) ![1,0] 1)*
      (fderiv ℝ G (crosscapAxis q) ![1,0] 1)) :
    ∃ (r : ℝ) (O : Set Base), 0 < r ∧ IsOpen O ∧
      (∀ x ∈ Icc (-r) r, ∀ t ∈ Icc (p-r) (q+r), (![x,t] : Base) ∈ O) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ O, planeDefectInterpolation F G s x = 0 ↔
        x = crosscapAxis p ∨ x = crosscapAxis q := by
  have hsm := planeDefectInterpolation_smooth hF hG
  have hFs : ∀ s ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (planeDefectInterpolation F G s) := by
    intro s _
    exact hsm.comp (contDiff_const.prodMk contDiff_id)
  have hD : Continuous (fun z : ℝ × Base => fderiv ℝ (planeDefectInterpolation F G z.1) z.2) := by
    simp_rw [planeDefectInterpolation_fderiv hF hG]
    exact ((continuous_const.sub continuous_fst).smul
      ((hF.continuous_fderiv (by simp)).comp continuous_snd)).add
      (continuous_fst.smul ((hG.continuous_fderiv (by simp)).comp continuous_snd))
  apply compact_two_zero_rectangle isCompact_Icc _ hFs hsm.continuous hD hpq
  · intro s _ t ht
    exact planeDefectInterpolation_axis (hFa t (hKW ht)) (hGa t (hKW ht)) s
  · intro s hs
    rw [planeDefectInterpolation_fderiv hF hG]
    apply convex_plane_jets_bijective _ _ (c := (p-p)+(p-q)) (by linarith)
      (normalized_axis_derivative hF.contDiffAt hW (hKW (left_mem_Icc.mpr hpq.le)) hFa)
      (normalized_axis_derivative hG.contDiffAt hW (hKW (left_mem_Icc.mpr hpq.le)) hGa) hsp hs
  · intro s hs
    rw [planeDefectInterpolation_fderiv hF hG]
    apply convex_plane_jets_bijective _ _ (c := (q-p)+(q-q)) (by linarith)
      (normalized_axis_derivative hF.contDiffAt hW (hKW (right_mem_Icc.mpr hpq.le)) hFa)
      (normalized_axis_derivative hG.contDiffAt hW (hKW (right_mem_Icc.mpr hpq.le)) hGa) hsq hs
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public abbrev FrameTarget := Fin 3 → ℝ
public def rotationFirst (a b c : ℝ) : FrameTarget :=
  ![a^2+b^2-c^2,2*b*c,-2*a*c]
public def rotationSecond (a b c : ℝ) : FrameTarget :=
  ![2*b*c,a^2-b^2+c^2,2*a*b]
public def polynomialRotationFrame (a b c : ℝ) : Base →L[ℝ] FrameTarget :=
  (ContinuousLinearMap.proj 0).smulRight (rotationFirst a b c) +
    (ContinuousLinearMap.proj 1).smulRight (rotationSecond a b c)
lemma polynomialRotationFrame_apply (a b c : ℝ) (v : Base) :
    polynomialRotationFrame a b c v =
      v 0 • rotationFirst a b c + v 1 • rotationSecond a b c := by
  rfl
lemma rotationFirst_sq (a b c : ℝ) :
    (rotationFirst a b c 0)^2+(rotationFirst a b c 1)^2+
      (rotationFirst a b c 2)^2 = (a^2+b^2+c^2)^2 := by
  dsimp [rotationFirst]
  ring
lemma rotationSecond_sq (a b c : ℝ) :
    (rotationSecond a b c 0)^2+(rotationSecond a b c 1)^2+
      (rotationSecond a b c 2)^2 = (a^2+b^2+c^2)^2 := by
  dsimp [rotationSecond]
  ring
lemma rotation_columns_orthogonal (a b c : ℝ) :
    rotationFirst a b c 0 * rotationSecond a b c 0+
      rotationFirst a b c 1 * rotationSecond a b c 1+
      rotationFirst a b c 2 * rotationSecond a b c 2 = 0 := by
  dsimp [rotationFirst,rotationSecond]
  ring
lemma polynomialRotationFrame_injective {a b c : ℝ} (hq : 0 < a^2+b^2+c^2) :
    Function.Injective (polynomialRotationFrame a b c) := by
  intro u v huv
  have he (i : Fin 3) :
      (u 0-v 0)*rotationFirst a b c i+(u 1-v 1)*rotationSecond a b c i = 0 := by
    have hi := congrFun huv i
    simp only [polynomialRotationFrame_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
    linear_combination hi
  have hd0 : (u 0-v 0)*(a^2+b^2+c^2)^2 = 0 := by
    rw [←rotationFirst_sq a b c]
    linear_combination (rotationFirst a b c 0)*he 0+
      (rotationFirst a b c 1)*he 1+(rotationFirst a b c 2)*he 2-
      (u 1-v 1)*rotation_columns_orthogonal a b c
  have hd1 : (u 1-v 1)*(a^2+b^2+c^2)^2 = 0 := by
    rw [←rotationSecond_sq a b c]
    linear_combination (rotationSecond a b c 0)*he 0+
      (rotationSecond a b c 1)*he 1+(rotationSecond a b c 2)*he 2-
      (u 0-v 0)*rotation_columns_orthogonal a b c
  have hn : (a^2+b^2+c^2)^2 ≠ 0 := (sq_pos_of_pos hq).ne'
  have h0 := sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right hn)
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hn)
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma polynomialRotationFrame_smooth :
    ContDiff ℝ ∞ (fun q : FrameTarget => polynomialRotationFrame (q 0) (q 1) (q 2)) := by
  have hu : ContDiff ℝ ∞ (fun q : FrameTarget => rotationFirst (q 0) (q 1) (q 2)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [rotationFirst] <;> fun_prop
  have hv : ContDiff ℝ ∞ (fun q : FrameTarget => rotationSecond (q 0) (q 1) (q 2)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [rotationSecond] <;> fun_prop
  exact (contDiff_const.smulRight hu).add (contDiff_const.smulRight hv)
lemma polynomialRotationFrame_boundary (a b : ℝ) :
    polynomialRotationFrame a b 0 =
      (ContinuousLinearMap.proj 0).smulRight (![a^2+b^2,0,0] : FrameTarget)+
      (ContinuousLinearMap.proj 1).smulRight (![0,a^2-b^2,2*a*b] : FrameTarget) := by
  simp [polynomialRotationFrame,rotationFirst,rotationSecond]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def axisNormalFrame (r y z : ℝ) : Base →L[ℝ] FrameTarget :=
  (ContinuousLinearMap.proj 0).smulRight (![r,0,0] : FrameTarget)+
    (ContinuousLinearMap.proj 1).smulRight (![0,y,z] : FrameTarget)
public def shiftedRotationFrame (a b c e : ℝ) : Base →L[ℝ] FrameTarget :=
  polynomialRotationFrame a b c-
    (ContinuousLinearMap.proj 1).smulRight (![0,e,0] : FrameTarget)
lemma axisNormalFrame_injective {r y z : ℝ} (hr : r ≠ 0) (hn : y ≠ 0 ∨ z ≠ 0) :
    Function.Injective (axisNormalFrame r y z) := by
  intro u v he
  have h0 : u 0 = v 0 := by
    have hh := congrFun he 0
    simp [axisNormalFrame] at hh
    exact hh.resolve_right hr
  have h1 : u 1 = v 1 := by
    rcases hn with hn | hn
    · have hh := congrFun he 1
      simp [axisNormalFrame] at hh
      exact hh.resolve_right hn
    · have hh := congrFun he 2
      simp [axisNormalFrame] at hh
      exact hh.resolve_right hn
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma shiftedRotationFrame_zero_c (a b e : ℝ) :
    shiftedRotationFrame a b 0 e = axisNormalFrame (a^2+b^2) (a^2-b^2-e) (2*a*b) := by
  ext v i
  fin_cases i <;> simp [shiftedRotationFrame,axisNormalFrame,polynomialRotationFrame,
    rotationFirst,rotationSecond]
  all_goals ring
lemma shiftedRotationFrame_injective_exterior {a b e : ℝ} (hr : 1 < a^2+b^2)
    (he : e ∈ Icc (0:ℝ) 1) : Function.Injective (shiftedRotationFrame a b 0 e) := by
  rw [shiftedRotationFrame_zero_c]
  apply axisNormalFrame_injective (by linarith)
  by_contra hn
  push Not at hn
  have hab : a*b = 0 := by nlinarith [hn.2]
  rcases mul_eq_zero.mp hab with ha | hb
  · rw [ha] at hr hn
    simp only [zero_mul,mul_zero] at hr hn
    nlinarith [he.1,sq_nonneg b]
  · rw [hb] at hr hn
    simp only [mul_zero] at hr hn
    linarith [he.2]
lemma shiftedRotationFrame_injective {a b c e : ℝ} (hq : 0 < a^2+b^2+c^2)
    (hcase : e = 0 ∨ c = 0 ∧ 1 < a^2+b^2 ∧ e ∈ Icc (0:ℝ) 1) :
    Function.Injective (shiftedRotationFrame a b c e) := by
  rcases hcase with rfl | ⟨rfl,hr,he⟩
  · have hz : (ContinuousLinearMap.proj 1 : Base →L[ℝ] ℝ).smulRight
        (![0,(0:ℝ),0] : FrameTarget) = 0 := by
      ext v i
      fin_cases i <;> simp
    rw [shiftedRotationFrame,hz,sub_zero]
    exact polynomialRotationFrame_injective hq
  · exact shiftedRotationFrame_injective_exterior hr he
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def scaleFirstInput (r : ℝ) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.proj 0).smulRight (![r,0] : Base)+
    (ContinuousLinearMap.proj 1).smulRight (![0,1] : Base)
lemma scaleFirstInput_apply (r : ℝ) (v : Base) :
    scaleFirstInput r v = ![r*v 0,v 1] := by
  ext i
  fin_cases i <;> simp [scaleFirstInput,mul_comm]
lemma scaleFirstInput_injective {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (scaleFirstInput r) := by
  intro u v he
  rw [scaleFirstInput_apply,scaleFirstInput_apply] at he
  have h0 : u 0 = v 0 := mul_left_cancel₀ hr (congrFun he 0)
  have h1 : u 1 = v 1 := congrFun he 1
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma scaleFirstInput_smooth : ContDiff ℝ ∞ scaleFirstInput := by
  have hV : ContDiff ℝ ∞ (fun r : ℝ => (![r,0] : Base)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  exact (contDiff_const.smulRight hV).add contDiff_const
public def firstColumnLength (L : Base →L[ℝ] FrameTarget) : ℝ :=
  Real.sqrt ((L (![1,0] : Base) 0)^2+(L (![1,0] : Base) 1)^2+(L (![1,0] : Base) 2)^2)
public def normalizeFrameColumn (L : Base →L[ℝ] FrameTarget) : Base →L[ℝ] FrameTarget :=
  L.comp (scaleFirstInput (firstColumnLength L)⁻¹)
lemma firstColumnLength_pos {L : Base →L[ℝ] FrameTarget} (hL : Function.Injective L) :
    0 < firstColumnLength L := by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have hs : (L (![1,0] : Base) 0)^2+(L (![1,0] : Base) 1)^2+(L (![1,0] : Base) 2)^2 ≤ 0 :=
    le_of_not_gt hn
  have h0 : L (![1,0] : Base) 0 = 0 := by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have h1 : L (![1,0] : Base) 1 = 0 := by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have h2 : L (![1,0] : Base) 2 = 0 := by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have hz : L (![1,0] : Base) = L 0 := by
    rw [map_zero]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have he := congrFun (hL hz) 0
  norm_num at he
lemma normalizeFrameColumn_injective {L : Base →L[ℝ] FrameTarget} (hL : Function.Injective L) :
    Function.Injective (normalizeFrameColumn L) :=
  hL.comp (scaleFirstInput_injective (inv_ne_zero (firstColumnLength_pos hL).ne'))
lemma firstColumnLength_smooth {A : Base → Base →L[ℝ] FrameTarget} (hA : ContDiff ℝ ∞ A)
    (hI : ∀ x, Function.Injective (A x)) : ContDiff ℝ ∞ (fun x => firstColumnLength (A x)) := by
  have hv := hA.clm_apply (contDiff_const (c := (![1,0] : Base)))
  have h0 : ContDiff ℝ ∞ (fun x => (A x) (![1,0] : Base) 0) := (contDiff_apply ℝ ℝ 0).comp hv
  have h1 : ContDiff ℝ ∞ (fun x => (A x) (![1,0] : Base) 1) := (contDiff_apply ℝ ℝ 1).comp hv
  have h2 : ContDiff ℝ ∞ (fun x => (A x) (![1,0] : Base) 2) := (contDiff_apply ℝ ℝ 2).comp hv
  apply ((h0.pow 2).add (h1.pow 2) |>.add (h2.pow 2)).sqrt
  intro x
  exact (Real.sqrt_pos.mp (firstColumnLength_pos (hI x))).ne'
lemma normalizeFrameColumn_smooth {A : Base → Base →L[ℝ] FrameTarget} (hA : ContDiff ℝ ∞ A)
    (hI : ∀ x, Function.Injective (A x)) : ContDiff ℝ ∞ (fun x => normalizeFrameColumn (A x)) :=
  hA.clm_comp (scaleFirstInput_smooth.comp
    ((firstColumnLength_smooth hA hI).inv (fun x => (firstColumnLength_pos (hI x)).ne')))
lemma firstColumnLength_axisNormalFrame (r y z : ℝ) (hr : 0 ≤ r) :
    firstColumnLength (axisNormalFrame r y z) = r := by
  simp [firstColumnLength,axisNormalFrame,Real.sqrt_sq hr]
lemma normalizeFrameColumn_axisNormalFrame (r y z : ℝ) (hr : 0 < r) :
    normalizeFrameColumn (axisNormalFrame r y z) = axisNormalFrame 1 y z := by
  rw [normalizeFrameColumn,firstColumnLength_axisNormalFrame r y z hr.le]
  ext v i
  fin_cases i <;> simp [ContinuousLinearMap.comp_apply,scaleFirstInput_apply,axisNormalFrame,
    hr.ne',mul_comm,mul_left_comm]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def doubleRotationFrame (x : Base) : Base →L[ℝ] FrameTarget :=
  polynomialRotationFrame (x 0) (x 1) 0
public def filledDoubleRotation (χ : Base → ℝ) (x : Base) : Base →L[ℝ] FrameTarget :=
  polynomialRotationFrame (x 0) (x 1) (χ x)
lemma filledDoubleRotation_smooth {χ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (filledDoubleRotation χ) := by
  have hu : ContDiff ℝ ∞ (fun x : Base => rotationFirst (x 0) (x 1) (χ x)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [rotationFirst] <;> fun_prop
  have hv : ContDiff ℝ ∞ (fun x : Base => rotationSecond (x 0) (x 1) (χ x)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [rotationSecond] <;> fun_prop
  exact (contDiff_const.smulRight hu).add (contDiff_const.smulRight hv)
lemma filledDoubleRotation_injective {χ : Base → ℝ} (hχ : χ 0 ≠ 0) (x : Base) :
    Function.Injective (filledDoubleRotation χ x) := by
  apply polynomialRotationFrame_injective
  by_cases hx : x = 0
  · subst x
    simpa using sq_pos_of_ne_zero hχ
  · have hn : (x 0)^2+(x 1)^2 > 0 := by
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact h1
        simpa [h0] using sq_pos_of_ne_zero h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg hn (sq_nonneg _)
lemma filledDoubleRotation_exterior {χ : Base → ℝ} {x : Base}
    (hx : x ∉ tsupport χ) :
    filledDoubleRotation χ =ᶠ[𝓝 x] doubleRotationFrame := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  change χ y = 0 at hy
  simp only [filledDoubleRotation,doubleRotationFrame,hy]
theorem compact_double_rotation_filling {U : Set Base} (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ (A : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ A ∧ (∀ x, Function.Injective (A x)) ∧ IsCompact K ∧ K ⊆ U ∧
      ∀ x ∉ K, A =ᶠ[𝓝 x] doubleRotationFrame := by
  obtain ⟨χ,hχ,hχc,_hχrange,hχsupp,hχone⟩ :=
    CollarVelocity.compact_cutoff (isCompact_singleton (x := (0 : Base))) hU
      (singleton_subset_iff.mpr h0)
  refine ⟨filledDoubleRotation χ,tsupport χ,filledDoubleRotation_smooth hχ,
    filledDoubleRotation_injective ?_,hχc,hχsupp,fun x hx => filledDoubleRotation_exterior hx⟩
  rw [hχone 0 (mem_singleton 0)]
  norm_num
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def shiftedDoubleFrame (x : Base) : Base →L[ℝ] FrameTarget :=
  shiftedRotationFrame (x 0) (x 1) 0 1
public def filledShiftedRotation (χ ψ : Base → ℝ) (x : Base) : Base →L[ℝ] FrameTarget :=
  filledDoubleRotation χ x-
    (ContinuousLinearMap.proj 1).smulRight (![0,1-ψ x,0] : FrameTarget)
lemma filledShiftedRotation_smooth {χ ψ : Base → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (filledShiftedRotation χ ψ) := by
  have hV : ContDiff ℝ ∞ (fun x => (![0,1-ψ x,0] : FrameTarget)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.sub hψ
    · exact contDiff_const
  exact (filledDoubleRotation_smooth hχ).sub (contDiff_const.smulRight hV)
lemma norm_large_square_sum_radius {x : Base} {r : ℝ} (hr : 1 < r)
    (hx : x ∉ closedBall (0:Base) r) :
    1 < (x 0)^2+(x 1)^2 := by
  by_contra hh
  have hs : (x 0)^2+(x 1)^2 ≤ 1 := le_of_not_gt hh
  have hn : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    fin_cases i
    · change -1 ≤ x 0 ∧ x 0 ≤ 1
      constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    · change -1 ≤ x 1 ∧ x 1 ≤ 1
      constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  apply hx
  simpa only [mem_closedBall,dist_zero_right] using hn.trans hr.le
theorem compact_shifted_double_filling_radius {R : ℝ} (hR : 1 < R) :
    ∃ (A : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ A ∧ (∀ x, Function.Injective (A x)) ∧ IsCompact K ∧
      K ⊆ ball (0:Base) R ∧ ∀ x ∉ K, A =ᶠ[𝓝 x] shiftedDoubleFrame := by
  let r : ℝ := (1+R)/2
  have hr : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  obtain ⟨χ,hχ,hχc,_hχr,hχs,hχone⟩ := CollarVelocity.compact_cutoff
    (isCompact_singleton (x := (0:Base))) isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self (by linarith : (0:ℝ)<r)))
  obtain ⟨ψ,hψ,hψc,hψr,hψs,hψone⟩ := CollarVelocity.compact_cutoff
    (isCompact_closedBall (0:Base) r) isOpen_ball
    (closedBall_subset_ball hrR)
  let A := filledShiftedRotation χ ψ
  let K := tsupport χ ∪ tsupport ψ
  refine ⟨A,K,filledShiftedRotation_smooth hχ hψ,?_,hχc.union hψc,?_,?_⟩
  · intro x
    change Function.Injective (shiftedRotationFrame (x 0) (x 1) (χ x) (1-ψ x))
    apply shiftedRotationFrame_injective
    · by_cases hx : x = 0
      · subst x
        rw [hχone 0 (mem_singleton 0)]
        norm_num
      · have hn : 0 < (x 0)^2+(x 1)^2 := by
          by_contra hh
          have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
          have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact h1
        exact add_pos_of_pos_of_nonneg hn (sq_nonneg _)
    · by_cases he : 1-ψ x = 0
      · exact Or.inl he
      · have hx : x ∉ closedBall (0:Base) r := by
          intro hx
          exact he (by rw [hψone x hx]; ring)
        have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hh => hx (ball_subset_closedBall (hχs hh)))
        exact Or.inr ⟨hc,norm_large_square_sum_radius hr hx,by
          constructor <;> linarith [(hψr x).1,(hψr x).2]⟩
  · intro x hx
    rcases hx with hx | hx
    · exact (ball_subset_ball hrR.le) (hχs hx)
    · exact hψs hx
  · intro x hx
    have hxc : x ∉ tsupport χ := fun h => hx (Or.inl h)
    have hxp : x ∉ tsupport ψ := fun h => hx (Or.inr h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxc,
      notMem_tsupport_iff_eventuallyEq.mp hxp] with y hyc hyp
    change χ y = 0 at hyc
    change ψ y = 0 at hyp
    change shiftedRotationFrame (y 0) (y 1) (χ y) (1-ψ y) = shiftedDoubleFrame y
    simp only [hyc,hyp,sub_zero,shiftedDoubleFrame]
lemma norm_large_square_sum {x : Base} (hx : x ∉ closedBall (0:Base) 2) :
    1 < (x 0)^2+(x 1)^2 := norm_large_square_sum_radius (by norm_num) hx
theorem compact_shifted_double_filling :
    ∃ (A : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ A ∧ (∀ x, Function.Injective (A x)) ∧ IsCompact K ∧
      K ⊆ ball (0:Base) 3 ∧ ∀ x ∉ K, A =ᶠ[𝓝 x] shiftedDoubleFrame :=
  compact_shifted_double_filling_radius (by norm_num)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def equalIndexFrame (x : Base) : Base →L[ℝ] FrameTarget :=
  axisNormalFrame 1 ((x 0)^2-(x 1)^2-1) (2*x 0*x 1)
theorem compact_equal_index_frame_filling_radius {R : ℝ} (hR : 1 < R) :
    ∃ (B : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ B ∧ (∀ x, Function.Injective (B x)) ∧ IsCompact K ∧
      K ⊆ ball (0:Base) R ∧ ∀ x ∉ K, B =ᶠ[𝓝 x] equalIndexFrame := by
  obtain ⟨A,K,hA,hAI,hK,hKB,hAe⟩ := compact_shifted_double_filling_radius hR
  refine ⟨fun x => normalizeFrameColumn (A x),K,normalizeFrameColumn_smooth hA hAI,
    fun x => normalizeFrameColumn_injective (hAI x),hK,hKB,?_⟩
  intro x hx
  filter_upwards [hAe x hx] with y hy
  have he : shiftedDoubleFrame y =
      axisNormalFrame ((y 0)^2+(y 1)^2) ((y 0)^2-(y 1)^2-1) (2*y 0*y 1) :=
    shiftedRotationFrame_zero_c _ _ _
  have hr : 0 < (y 0)^2+(y 1)^2 := by
    have hp := firstColumnLength_pos (hAI y)
    rwa [hy,he,firstColumnLength_axisNormalFrame _ _ _ (by positivity)] at hp
  change normalizeFrameColumn (A y) = _
  rw [hy,he,normalizeFrameColumn_axisNormalFrame _ _ _ hr]
  rfl
theorem compact_equal_index_frame_filling :
    ∃ (B : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ B ∧ (∀ x, Function.Injective (B x)) ∧ IsCompact K ∧
      K ⊆ ball (0:Base) 3 ∧ ∀ x ∉ K, B =ᶠ[𝓝 x] equalIndexFrame :=
  compact_equal_index_frame_filling_radius (by norm_num)
lemma equalIndexFrame_singular_iff (x : Base) :
    ¬ Function.Injective (equalIndexFrame x) ↔ x = ![1,0] ∨ x = ![-1,0] := by
  have hi : Function.Injective (equalIndexFrame x) ↔
      (x 0)^2-(x 1)^2-1 ≠ 0 ∨ 2*x 0*x 1 ≠ 0 := by
    constructor
    · intro hi
      by_contra hn
      push Not at hn
      have he : equalIndexFrame x (![0,1] : Base) = equalIndexFrame x 0 := by
        simp [equalIndexFrame,axisNormalFrame,hn.1,hn.2]
      have hh := congrFun (hi he) 1
      norm_num at hh
    · exact fun h => axisNormalFrame_injective (by norm_num) h
  rw [hi]
  constructor
  · intro hn
    push Not at hn
    have hab : x 0*x 1 = 0 := by nlinarith [hn.2]
    have h1 : x 1 = 0 := by
      rcases mul_eq_zero.mp hab with h0 | h1
      · nlinarith [hn.1,sq_nonneg (x 1)]
      · exact h1
    have h0 : x 0 = 1 ∨ x 0 = -1 := by
      have hs : (x 0-1)*(x 0+1) = 0 := by nlinarith [hn.1,h1]
      rcases mul_eq_zero.mp hs with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h0 with h0 | h0
    · left
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · right
      ext i
      fin_cases i
      · exact h0
      · exact h1
  · rintro (rfl | rfl) <;> norm_num
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def defectFrame (N : Base → Base) (x : Base) : Base →L[ℝ] FrameTarget :=
  axisNormalFrame 1 (N x 0) (N x 1)
lemma defectFrame_smooth {N : Base → Base} (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (defectFrame N) := by
  have h : ContDiff ℝ ∞ (fun x => (![0,N x 0,N x 1] : FrameTarget)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_apply ℝ ℝ 0).comp hN
    · exact (contDiff_apply ℝ ℝ 1).comp hN
  exact contDiff_const.add (contDiff_const.smulRight h)
lemma defectFrame_injective {N : Base → Base} {x : Base} (hN : N x ≠ 0) :
    Function.Injective (defectFrame N x) := by
  apply axisNormalFrame_injective (by norm_num)
  by_contra hn
  push Not at hn
  apply hN
  ext i
  fin_cases i
  · exact hn.1
  · exact hn.2
public def HasRelativeDefectFilling (N : Base → Base) (U : Set Base) : Prop :=
  ∃ (A : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
    ContDiff ℝ ∞ A ∧ IsCompact K ∧ K ⊆ U ∧
    (∀ x ∈ U, Function.Injective (A x)) ∧
    ∀ x ∉ K, A x = defectFrame N x
theorem relativeDefectFilling_homotopy
    {H : ℝ → Base → Base} (hH : ContDiff ℝ ∞ (fun z : ℝ × Base => H z.1 z.2))
    {U Z : Set Base} (hU : IsOpen U) (hZ : IsCompact Z) (hZU : Z ⊆ U)
    (hz : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ U, x ∉ Z → H s x ≠ 0)
    (hfill : HasRelativeDefectFilling (H 1) U) :
    HasRelativeDefectFilling (H 0) U := by
  obtain ⟨B,K,hB,hK,hKU,hBI,hBe⟩ := hfill
  obtain ⟨χ,hχ,hχc,hχr,hχs,hχone⟩ :=
    CollarVelocity.compact_cutoff (hK.union hZ) hU (union_subset hKU hZU)
  let Q := fun s x => defectFrame (H s) x
  let A := fun x => B x+Q (χ x) x-Q 1 x
  have hQc : ContDiff ℝ ∞ (fun x => Q (χ x) x) :=
    defectFrame_smooth (hH.comp (hχ.prodMk contDiff_id))
  have hQ1 : ContDiff ℝ ∞ (Q 1) :=
    defectFrame_smooth (hH.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨A,K ∪ tsupport χ,(hB.add hQc).sub hQ1,hK.union hχc,
    union_subset hKU hχs,?_,?_⟩
  · intro x hx
    by_cases he : χ x = 1
    · have hAB : A x = B x := by simp [A,he]
      rw [hAB]
      exact hBI x hx
    · have hxK : x ∉ K := fun hk => he (hχone x (Or.inl hk))
      have hxZ : x ∉ Z := fun hz' => he (hχone x (Or.inr hz'))
      have hAQ : A x = Q (χ x) x := by
        dsimp only [A]
        rw [hBe x hxK]
        dsimp [Q]
        abel
      rw [hAQ]
      exact defectFrame_injective (hz (χ x) (hχr x) x hx hxZ)
  · intro x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hxχ : x ∉ tsupport χ := fun h => hx (Or.inr h)
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
    dsimp only [A]
    rw [hχ0,hBe x hxK]
    dsimp [Q]
    abel
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem compact_relative_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D A : Base → E} (hD : ContDiff ℝ ∞ D) {V K : Set Base}
    (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V) (hK : IsCompact K) (hKV : K ⊆ V)
    (he : ∀ x ∈ V, x ∉ K → A x = D x) :
    ∃ B : Base → E, ContDiff ℝ ∞ B ∧ tsupport (B-D) ⊆ K ∧
      EqOn B A V ∧ ∀ x ∉ K, B x = D x := by
  obtain ⟨χ,hχ,_hc,_hr,hχV,hχone⟩ := CollarVelocity.compact_cutoff hK hV hKV
  let B := fun x => D x+χ x • (A x-D x)
  have hB : ContDiff ℝ ∞ B := hD.add
    (CollarVelocity.supported_local_smul hV hχ (hA.sub hD.contDiffOn) hχV)
  have hext : ∀ x ∉ K, B x = D x := by
    intro x hx
    by_cases hxV : x ∈ V
    · simp [B,he x hxV hx]
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hxV (hχV ht))
      simp [B,hz]
  refine ⟨B,hB,?_,?_,hext⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (by simp only [Pi.sub_apply,hext x hxK,sub_self])
  · intro x hx
    by_cases hxK : x ∈ K
    · simp only [B,hχone x hxK,one_smul,add_sub_cancel]
    · rw [hext x hxK,he x hx hxK]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def longitudinalShear (c : ℝ) : Base →L[ℝ] Base :=
  ContinuousLinearMap.id ℝ Base+(ContinuousLinearMap.proj 1).smulRight (![c,0] : Base)
lemma longitudinalShear_injective (c : ℝ) : Function.Injective (longitudinalShear c) := by
  intro u v he
  have h1 : u 1 = v 1 := by simpa [longitudinalShear] using congrFun he 1
  have h0 : u 0+u 1*c = v 0+v 1*c := congrFun he 0
  rw [h1] at h0
  ext i
  fin_cases i
  · exact add_right_cancel h0
  · exact h1
lemma longitudinalShear_smooth : ContDiff ℝ ∞ longitudinalShear := by
  have h : ContDiff ℝ ∞ (fun c : ℝ => (![c,0] : Base)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact contDiff_const.add (contDiff_const.smulRight h)
lemma defectFrame_shear_apply (N : Base → Base) (x : Base) (c : ℝ) (v : Base) :
    defectFrame N x (longitudinalShear c v) = ![v 0+v 1*c,v 1*N x 0,v 1*N x 1] := by
  ext i
  fin_cases i <;> simp [defectFrame,axisNormalFrame,longitudinalShear,Matrix.vecHead,Matrix.vecTail]
public def normalOutput (d : Base) : FrameTarget →L[ℝ] (Base × ℝ) :=
  (ContinuousLinearMap.proj 0).smulRight ((0:Base),1)+
    (ContinuousLinearMap.proj 1).smulRight (planeComplexFrame d (![1,0] : Base),0)+
    (ContinuousLinearMap.proj 2).smulRight (planeComplexFrame d (![0,1] : Base),0)
lemma normalOutput_apply (d : Base) (v : FrameTarget) :
    normalOutput d v = (planeComplexFrame d ![v 1,v 2],v 0) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [normalOutput,planeComplexFrame_apply] <;> ring
  · simp [normalOutput]
lemma normalOutput_injective {d : Base} (hd : d ≠ 0) : Function.Injective (normalOutput d) := by
  intro u v he
  rw [normalOutput_apply,normalOutput_apply] at he
  have h12 := (planeComplexFrame_invertible hd).injective (congrArg Prod.fst he)
  ext i
  fin_cases i
  · exact congrArg Prod.snd he
  · exact congrFun h12 0
  · exact congrFun h12 1
lemma normalOutput_smooth : ContDiff ℝ ∞ normalOutput := by
  exact (contDiff_const.add (contDiff_const.smulRight
    ((planeComplexFrame_smooth.clm_apply contDiff_const).prodMk contDiff_const))).add
    (contDiff_const.smulRight
      ((planeComplexFrame_smooth.clm_apply contDiff_const).prodMk contDiff_const))
lemma frameTarget_plane_columns (L : Base →L[ℝ] FrameTarget) :
    L = (ContinuousLinearMap.proj 0).smulRight (L (![1,0] : Base))+
      (ContinuousLinearMap.proj 1).smulRight (L (![0,1] : Base)) := by
  ext v : 1
  have hv : v = v 0 • (![1,0] : Base)+v 1 • (![0,1] : Base) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl
public def longitudinalCoefficient (φ : Base → ProjectionTarget 3) (a : FrameTarget) (x : Base) : ℝ :=
  ((curveNormalLinear (transverseDerivative φ x) a).inverse
    (coordinateDifferential φ x (![0,1] : Base))).2
public def transportedNormalFrame (φ : Base → ProjectionTarget 3) (a : FrameTarget)
    (d : ℝ → Base) (B : Base → Base →L[ℝ] FrameTarget) (x : Base) :
    Base →L[ℝ] FrameTarget :=
  (curveNormalLinear (transverseDerivative φ x) a).comp
    ((normalOutput (d (x 1))).comp ((B x).comp (longitudinalShear (longitudinalCoefficient φ a x))))
lemma transportedNormalFrame_injective {φ : Base → ProjectionTarget 3} {a : FrameTarget}
    {d : ℝ → Base} {B : Base → Base →L[ℝ] FrameTarget} {x : Base}
    (hu : transverseDerivative φ x ≠ 0) (ha : ∀ r : ℝ, r • transverseDerivative φ x ≠ a)
    (hd : d (x 1) ≠ 0) (hB : Function.Injective (B x)) :
    Function.Injective (transportedNormalFrame φ a d B x) :=
  (curveNormalLinear_bijective hu ha).1.comp ((normalOutput_injective hd).comp
    (hB.comp (longitudinalShear_injective _)))
lemma transportedNormalFrame_exact (φ : Base → ProjectionTarget 3) (a : FrameTarget)
    (d : ℝ → Base) (x : Base) (hu : transverseDerivative φ x ≠ 0)
    (ha : ∀ r : ℝ, r • transverseDerivative φ x ≠ a) (hd : d (x 1) ≠ 0) :
    transportedNormalFrame φ a d (defectFrame (axisNormalizedDefect d (normalDefect φ a))) x =
      coordinateDifferential φ x := by
  let T := curveNormalLinear (transverseDerivative φ x) a
  have hT := curveNormalLinear_invertible hu ha
  have hP := planeComplexFrame_invertible hd
  have hL := frameTarget_plane_columns (coordinateDifferential φ x)
  rw [hL]
  ext v : 1
  change T (normalOutput (d (x 1))
    (defectFrame (axisNormalizedDefect d (normalDefect φ a)) x (longitudinalShear (longitudinalCoefficient φ a x) v))) = _
  rw [defectFrame_shear_apply,normalOutput_apply]
  have he : planeComplexFrame (d (x 1)) (axisNormalizedDefect d (normalDefect φ a) x) = normalDefect φ a x :=
    hP.self_apply_inverse _
  have hz : (![v 1 * axisNormalizedDefect d (normalDefect φ a) x 0,
      v 1 * axisNormalizedDefect d (normalDefect φ a) x 1] : Base) =
      v 1 • axisNormalizedDefect d (normalDefect φ a) x := by ext i; fin_cases i <;> rfl
  change T (planeComplexFrame (d (x 1))
    ![v 1 * axisNormalizedDefect d (normalDefect φ a) x 0,
      v 1 * axisNormalizedDefect d (normalDefect φ a) x 1],
    v 0+v 1*longitudinalCoefficient φ a x) = _
  rw [hz,map_smul,he]
  have hepair : (v 1 • normalDefect φ a x,v 0+v 1*longitudinalCoefficient φ a x) =
      v 0 • ((0:Base),1)+v 1 • T.inverse (coordinateDifferential φ x ![0,1]) := by
    apply Prod.ext
    · simp [normalDefect,T]
    · simp [longitudinalCoefficient,T]
  rw [hepair,map_add,map_smul,map_smul,hT.self_apply_inverse]
  have hvel : T ((0:Base),1) = coordinateDifferential φ x ![1,0] := by
    simp [T,curveNormalLinear_apply,transverseDerivative]
  rw [hvel]
  rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma transportedNormalFrame_smoothOn {φ : Base → ProjectionTarget 3}
    (hφ : ContDiff ℝ ∞ φ) (a : FrameTarget) {d : ℝ → Base} (hd : ContDiff ℝ ∞ d)
    {B : Base → Base →L[ℝ] FrameTarget} (hB : ContDiff ℝ ∞ B)
    {V : Set Base} (hV : V ⊆ normalFrameDomain φ a) :
    ContDiffOn ℝ ∞ (transportedNormalFrame φ a d B) V := by
  have hu := transverseDerivative_smooth hφ
  have hcross : ContDiff ℝ ∞ (fun x => transverseDerivative φ x ⨯₃ a) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe : ContDiff ℝ ∞ (fun x => curveNormalLinear (transverseDerivative φ x) a) :=
    ((contDiff_const.smulRight hu).add contDiff_const).add (contDiff_const.smulRight hcross)
  have hc : ContDiffOn ℝ ∞ (longitudinalCoefficient φ a) V := by
    intro x hx
    have hi := (curveNormalLinear_invertible (normalFrameDomain_nonzero (hV hx))
      (normalFrameDomain_transverse (hV hx))).contDiffAt_map_inverse.comp x hframe.contDiffAt
    exact (hi.clm_apply ((coordinateDifferential_smooth hφ).clm_apply contDiff_const).contDiffAt).snd.contDiffWithinAt
  exact hframe.contDiffOn.clm_comp
    (((normalOutput_smooth.comp (hd.comp (contDiff_apply ℝ ℝ 1))).contDiffOn).clm_comp
      (hB.contDiffOn.clm_comp (longitudinalShear_smooth.comp_contDiffOn hc)))
theorem actual_relative_frame {φ : Base → ProjectionTarget 3} (hφ : ContDiff ℝ ∞ φ)
    (a : FrameTarget) {d : ℝ → Base} (hd : ContDiff ℝ ∞ d)
    {V : Set Base} (hV : IsOpen V) (hVF : V ⊆ normalFrameDomain φ a)
    (hdn : ∀ x ∈ V, d (x 1) ≠ 0) {G : Base → Base}
    (hG : EqOn G (axisNormalizedDefect d (normalDefect φ a)) V)
    (hfill : HasRelativeDefectFilling G V) :
    ∃ (A : Base → Base →L[ℝ] ProjectionTarget 3) (K : Set Base),
      ContDiff ℝ ∞ A ∧ IsCompact K ∧ K ⊆ V ∧
      tsupport (A-fderiv ℝ φ) ⊆ K ∧ (∀ x ∈ V, Function.Injective (A x)) := by
  obtain ⟨B,K,hB,hK,hKV,hBI,hBe⟩ := hfill
  let C := transportedNormalFrame φ a d B
  have hC : ContDiffOn ℝ ∞ C V := transportedNormalFrame_smoothOn hφ a hd hB hVF
  have hCI : ∀ x ∈ V, Function.Injective (C x) := by
    intro x hx
    exact transportedNormalFrame_injective (normalFrameDomain_nonzero (hVF hx))
      (normalFrameDomain_transverse (hVF hx)) (hdn x hx) (hBI x hx)
  have hCe : ∀ x ∈ V, x ∉ K → C x = coordinateDifferential φ x := by
    intro x hx hxK
    have hb : B x = defectFrame (axisNormalizedDefect d (normalDefect φ a)) x := by
      rw [hBe x hxK]
      unfold defectFrame
      rw [hG hx]
    change (curveNormalLinear (transverseDerivative φ x) a).comp
      ((normalOutput (d (x 1))).comp ((B x).comp (longitudinalShear (longitudinalCoefficient φ a x)))) = _
    rw [hb]
    exact transportedNormalFrame_exact φ a d x (normalFrameDomain_nonzero (hVF hx))
      (normalFrameDomain_transverse (hVF hx)) (hdn x hx)
  obtain ⟨D,hD,hDs,hDC,hDe⟩ := compact_relative_field (coordinateDifferential_smooth hφ)
    hV hC hK hKV hCe
  let E := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let A := fun x => E.comp (D x)
  have hA : ContDiff ℝ ∞ A := contDiff_const.clm_comp hD
  have hAe : ∀ x ∉ K, A x = fderiv ℝ φ x := by
    intro x hx
    dsimp [A,E]
    rw [hDe x hx]
    ext v
    simp [coordinateDifferential]
  refine ⟨A,K,hA,hK,hKV,?_,?_⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (by simp only [Pi.sub_apply,hAe x hxK,sub_self])
  · intro x hx
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective.comp
    rw [hDC hx]
    exact hCI x hx
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.nondegenerate_normal_defect_framed (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ (a : Fin 3 → ℝ) (δ : ℝ) (U : Set Base), 0 < δ ∧ IsOpen U ∧ U ⊆ S.domain ∧
      (∀ x ∈ Icc (-δ) δ, ∀ t ∈ Icc (A.arc.start-δ) (A.arc.finish+δ), (![x,t] : Base) ∈ U) ∧
      ContDiffOn ℝ ∞ (normalDefect S.model a) U ∧
      (∀ x ∈ U, normalDefect S.model a x = 0 ↔
        x = ![0,A.arc.start] ∨ x = ![0,A.arc.finish]) ∧
      Function.Bijective (fderiv ℝ (normalDefect S.model a) (![0,A.arc.start] : Base)) ∧
      Function.Bijective (fderiv ℝ (normalDefect S.model a) (![0,A.arc.finish] : Base)) ∧
      U ⊆ normalFrameDomain S.model a := by
  classical
  obtain ⟨a,ha⟩ := exists_curve_transverse_vector S.transverseVector S.transverseVector_smooth
  obtain ⟨V,hV,hVD,hVaxis,hVI⟩ := S.regular_neighborhood hf
  let U := V ∩ normalFrameDomain S.model a
  have hU : IsOpen U := hV.inter (normalFrameDomain_open S.model_smooth a)
  have hframe : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ normalFrameDomain S.model a := by
    intro t ht
    change transverseDerivative S.model (![0,t] : Base) ⨯₃ a ≠ 0
    rw [S.transverseDerivative_axis]
    exact curve_transverse_cross_ne_zero (S.transverseVector_ne_zero ht) (ha t)
  have hUaxis : ∀ t ∈ Icc A.arc.start A.arc.finish, (![0,t] : Base) ∈ U :=
    fun t ht => ⟨hVaxis t ht,hframe t ht⟩
  obtain ⟨δ,hδ,hrect⟩ := compact_axis_rectangle A.arc.start_lt_finish.le hU hUaxis
  have hl := hframe A.arc.start (left_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hr := hframe A.arc.finish (right_mem_Icc.mpr A.arc.start_lt_finish.le)
  refine ⟨a,δ,U,hδ,hU,inter_subset_left.trans hVD,hrect,?_,?_,?_,?_,inter_subset_right⟩
  · exact normalDefect_smooth S.model_smooth (fun _ hx => normalFrameDomain_nonzero hx.2)
      (fun _ hx => normalFrameDomain_transverse hx.2)
  · intro x hx
    have hh : normalDefect S.model a x ≠ 0 ↔
        x ≠ ![0,A.arc.start] ∧ x ≠ ![0,A.arc.finish] :=
      (normalDefect_immersion_iff S.model a x (normalFrameDomain_nonzero hx.2)
        (normalFrameDomain_transverse hx.2)).symm.trans (hVI x hx.1)
    simpa only [not_not,not_and_or] using not_congr hh
  · exact normalDefect_nondegenerate_of_direction S.model_smooth a _
      (normalFrameDomain_nonzero hl) (normalFrameDomain_transverse hl) S.left_vertical
      S.endpoint_direction_regular.1
  · exact normalDefect_nondegenerate_of_direction S.model_smooth a _
      (normalFrameDomain_nonzero hr) (normalFrameDomain_transverse hr) S.right_vertical
      S.endpoint_direction_regular.2
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.normalized_defect_rectangle_framed (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ (a : Fin 3 → ℝ) (d : ℝ → Base) (r : ℝ) (O : Set Base),
      ContDiff ℝ ∞ d ∧ 0 < r ∧ IsOpen O ∧ O ⊆ S.domain ∧
      (∀ x ∈ Icc (-r) r, ∀ t ∈ Icc (A.arc.start-r) (A.arc.finish+r), (![x,t] : Base) ∈ O) ∧
      ContDiffOn ℝ ∞ (axisNormalizedDefect d (normalDefect S.model a)) O ∧
      (∀ t, crosscapAxis t ∈ O →
        axisNormalizedDefect d (normalDefect S.model a) (crosscapAxis t) =
          ![(t-A.arc.start)*(t-A.arc.finish),0]) ∧
      (∀ x ∈ O, axisNormalizedDefect d (normalDefect S.model a) x = 0 ↔
        x = crosscapAxis A.arc.start ∨ x = crosscapAxis A.arc.finish) ∧
      Function.Bijective (fderiv ℝ (axisNormalizedDefect d (normalDefect S.model a))
        (crosscapAxis A.arc.start)) ∧
      Function.Bijective (fderiv ℝ (axisNormalizedDefect d (normalDefect S.model a))
        (crosscapAxis A.arc.finish)) ∧
      (fderiv ℝ (axisNormalizedDefect d (normalDefect S.model a))
        (crosscapAxis A.arc.start) (![1,0] : Base)) 1 ≠ 0 ∧
      (fderiv ℝ (axisNormalizedDefect d (normalDefect S.model a))
        (crosscapAxis A.arc.finish) (![1,0] : Base)) 1 ≠ 0 ∧
      (∀ x ∈ O, d (x 1) ≠ 0) ∧ O ⊆ normalFrameDomain S.model a := by
  obtain ⟨a,δ,U,hδ,hU,hUD,hrect,hN,hz,hDp,hDq,hUF⟩ := S.nondegenerate_normal_defect_framed hf
  have haxis : ∀ t ∈ Icc A.arc.start A.arc.finish, crosscapAxis t ∈ U := by
    intro t ht
    rw [crosscapAxis_apply]
    apply hrect 0 (by constructor <;> linarith) t
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨d,V,W,hd,hV,hVU,hW,hKW,hWa,hGV,hGa,hGz,hDpG,hDqG,hvp,hvq,hdn⟩ :=
    normalized_two_zero_axis_framed hU hN A.arc.start_lt_finish haxis
      (by simpa only [crosscapAxis_apply] using hz)
      (by simpa only [crosscapAxis_apply] using hDp)
      (by simpa only [crosscapAxis_apply] using hDq)
  let O := V ∩ {x : Base | x 1 ∈ W}
  have hO : IsOpen O := hV.inter (hW.preimage (continuous_apply 1))
  have hKO : ∀ t ∈ Icc A.arc.start A.arc.finish, crosscapAxis t ∈ O := by
    intro t ht
    refine ⟨hWa t (hKW ht),?_⟩
    simpa only [mem_ofPred_eq,crosscapAxis_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using hKW ht
  obtain ⟨r,hr,hrrect⟩ := compact_axis_rectangle A.arc.start_lt_finish.le hO
    (by simpa only [crosscapAxis_apply] using hKO)
  refine ⟨a,d,r,O,hd,hr,hO,inter_subset_left.trans (hVU.trans hUD),hrrect,
    hGV.mono inter_subset_left,?_,fun x hx => hGz x hx.1,hDpG,hDqG,hvp,hvq,fun x hx => hdn x hx.1,
    inter_subset_left.trans (hVU.trans hUF)⟩
  intro t ht
  apply hGa t
  simpa only [mem_ofPred_eq,crosscapAxis_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using ht.2
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def oppositeIndexFrame (x : Base) : Base →L[ℝ] FrameTarget :=
  axisNormalFrame 1 ((x 0)^2-1) (x 1)
public def filledOppositeIndex (χ : ℝ → ℝ) (x : Base) : Base →L[ℝ] FrameTarget :=
  axisNormalFrame 1 ((x 0)^2-1+2*χ (x 0)*χ (x 1)) (x 1)
lemma filledOppositeIndex_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (filledOppositeIndex χ) := by
  have hy : ContDiff ℝ ∞ (fun x : Base =>
      (![0,(x 0)^2-1+2*χ (x 0)*χ (x 1),x 1] : FrameTarget)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (((contDiff_apply ℝ ℝ 0).pow 2).sub contDiff_const).add
        ((contDiff_const.mul (hχ.comp (contDiff_apply ℝ ℝ 0))).mul
          (hχ.comp (contDiff_apply ℝ ℝ 1)))
    · exact contDiff_apply ℝ ℝ 1
  exact contDiff_const.add (contDiff_const.smulRight hy)
theorem compact_opposite_index_frame_filling_radius {R : ℝ} (hR : 1 < R) :
    ∃ (B : Base → Base →L[ℝ] FrameTarget) (K : Set Base),
      ContDiff ℝ ∞ B ∧ (∀ x, Function.Injective (B x)) ∧ IsCompact K ∧
      K ⊆ ball (0:Base) R ∧ ∀ x ∉ K, B =ᶠ[𝓝 x] oppositeIndexFrame := by
  let u : ℝ := (1+R)/2
  let v : ℝ := (u+R)/2
  have hu : 1 < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u,v]; linarith
  have hvR : v < R := by dsimp [u,v]; linarith
  have hv : 0 < v := by linarith
  obtain ⟨χ,hχ,_hχc,hχrange,hχsupp,hχone⟩ := CollarVelocity.compact_cutoff
    (isCompact_closedBall (0:ℝ) u) isOpen_ball (closedBall_subset_ball huv)
  have hχ0 : χ 0 = 1 := hχone 0 (mem_closedBall_self (by linarith))
  let B := filledOppositeIndex χ
  let K := closedBall (0:Base) v
  have hz : ∀ x ∉ K, χ (x 0)*χ (x 1) = 0 := by
    intro x hx
    by_contra hh
    obtain ⟨h0,h1⟩ := mul_ne_zero_iff.mp hh
    have hb0 := hχsupp (subset_tsupport χ h0)
    have hb1 := hχsupp (subset_tsupport χ h1)
    have hn : ‖x‖ ≤ v := by
      apply (pi_norm_le_iff_of_nonneg hv.le).mpr
      intro i
      fin_cases i
      · change ‖x 0‖ ≤ v
        have hb : ‖x 0‖ < v := by simpa only [mem_ball,dist_zero_right] using hb0
        exact hb.le
      · change ‖x 1‖ ≤ v
        have hb : ‖x 1‖ < v := by simpa only [mem_ball,dist_zero_right] using hb1
        exact hb.le
    exact hx (by simpa only [K,mem_closedBall,dist_zero_right] using hn)
  refine ⟨B,K,filledOppositeIndex_smooth hχ,?_,isCompact_closedBall _ _,
    closedBall_subset_ball hvR,?_⟩
  · intro x
    apply axisNormalFrame_injective (by norm_num)
    by_cases hx1 : x 1 = 0
    · left
      rw [hx1,hχ0,mul_one]
      have hp : 0 < (x 0)^2-1+2*χ (x 0) := by
        by_cases hxu : x 0 ∈ closedBall (0:ℝ) u
        · rw [hχone _ hxu]
          nlinarith [sq_nonneg (x 0)]
        · have ha : u < |x 0| := by
            simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs,not_le] using hxu
          have hs := (one_lt_sq_iff_one_lt_abs (x 0)).mpr (hu.trans ha)
          nlinarith [(hχrange (x 0)).1]
      exact hp.ne'
    · exact Or.inr hx1
  · intro x hx
    filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hx] with y hy
    have he := hz y hy
    change axisNormalFrame 1 ((y 0)^2-1+2*χ (y 0)*χ (y 1)) (y 1) = _
    have hzero : 2*χ (y 0)*χ (y 1) = 0 := by rw [mul_assoc,he,mul_zero]
    simp only [hzero,add_zero,oppositeIndexFrame]
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def pairCoordinateMap (c h k : ℝ) (x : Base) : Base := ![(x 1-c)/h,k*x 0]
public def pairCoordinateInverse (c h k : ℝ) (y : Base) : Base := ![y 1/k,c+h*y 0]
lemma pairCoordinateMap_smooth (c h k : ℝ) : ContDiff ℝ ∞ (pairCoordinateMap c h k) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [pairCoordinateMap] <;> fun_prop
lemma pairCoordinateInverse_smooth (c h k : ℝ) : ContDiff ℝ ∞ (pairCoordinateInverse c h k) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [pairCoordinateInverse] <;> fun_prop
public def pairCoordinates (c h k : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) : Base ≃ₜ Base where
  toFun := pairCoordinateMap c h k
  invFun := pairCoordinateInverse c h k
  left_inv := by
    intro x
    ext i
    fin_cases i
    · change (k*x 0)/k = x 0
      field_simp
    · change c+h*((x 1-c)/h) = x 1
      field_simp
      ring
  right_inv := by
    intro x
    ext i
    fin_cases i
    · change (c+h*x 0-c)/h = x 0
      field_simp
      ring
    · change k*(x 1/k) = x 1
      field_simp
  continuous_toFun := (pairCoordinateMap_smooth c h k).continuous
  continuous_invFun := (pairCoordinateInverse_smooth c h k).continuous
public def normalPairScale (a b : ℝ) : FrameTarget →L[ℝ] FrameTarget :=
  (ContinuousLinearMap.proj 0).smulRight (![1,0,0] : FrameTarget)+
  (ContinuousLinearMap.proj 1).smulRight (![0,a,0] : FrameTarget)+
  (ContinuousLinearMap.proj 2).smulRight (![0,0,b] : FrameTarget)
lemma normalPairScale_apply (a b : ℝ) (v : FrameTarget) :
    normalPairScale a b v = ![v 0,a*v 1,b*v 2] := by
  ext i
  fin_cases i <;> simp [normalPairScale,mul_comm]
lemma normalPairScale_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (normalPairScale a b) := by
  intro u v he
  rw [normalPairScale_apply,normalPairScale_apply] at he
  ext i
  fin_cases i
  · exact congrFun he 0
  · exact mul_left_cancel₀ ha (congrFun he 1)
  · exact mul_left_cancel₀ hb (congrFun he 2)
lemma normalPairScale_axis (a b r y z : ℝ) :
    (normalPairScale a b).comp (axisNormalFrame r y z) = axisNormalFrame r (a*y) (b*z) := by
  ext v i
  fin_cases i <;> simp [normalPairScale,axisNormalFrame] <;> ring
theorem pullback_model_filling {Q : Base → Base →L[ℝ] FrameTarget}
    {B : Base → Base →L[ℝ] FrameTarget} (hB : ContDiff ℝ ∞ B)
    (hBI : ∀ x, Function.Injective (B x)) {K : Set Base} (hK : IsCompact K)
    (hBe : ∀ x ∉ K, B =ᶠ[𝓝 x] Q)
    (c h k a b : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ A : Base → Base →L[ℝ] FrameTarget,
      ContDiff ℝ ∞ A ∧ (∀ x, Function.Injective (A x)) ∧
      IsCompact ((pairCoordinates c h k hh hk) ⁻¹' K) ∧
      ∀ x ∉ (pairCoordinates c h k hh hk) ⁻¹' K,
        A x = (normalPairScale a b).comp (Q (pairCoordinateMap c h k x)) := by
  let e := pairCoordinates c h k hh hk
  let A := fun x => (normalPairScale a b).comp (B (e x))
  refine ⟨A,contDiff_const.clm_comp (hB.comp (pairCoordinateMap_smooth c h k)),?_,?_,?_⟩
  · intro x
    exact (normalPairScale_injective ha hb).comp (hBI (e x))
  · exact e.isCompact_preimage.mpr hK
  · intro x hx
    have he : B (e x) = Q (e x) := (hBe (e x) hx).eq_of_nhds
    dsimp [A]
    rw [he]
    rfl
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma thin_pair_coordinates {c h : ℝ} (hh : 0 < h) {U : Set Base} (hU : IsOpen U)
    (haxis : ∀ t ∈ Icc (c-h) (c+h), crosscapAxis t ∈ U) :
    ∃ R k : ℝ, 1 < R ∧ 0 < k ∧
      (pairCoordinateMap c h k) ⁻¹' ball (0:Base) R ⊆ U := by
  obtain ⟨r,hr,hrect⟩ := compact_axis_rectangle (show c-h ≤ c+h by linarith) hU
    (by simpa only [crosscapAxis_apply] using haxis)
  let R := 1+r/(2*h)
  let k := 2*R/r
  have hR : 1 < R := by
    have hp : 0 < r/(2*h) := div_pos hr (mul_pos (by norm_num) hh)
    dsimp [R]
    linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hRh : R*h = h+r/2 := by dsimp [R]; field_simp
  have hkhalf : k*(r/2) = R := by dsimp [k]; field_simp
  refine ⟨R,k,hR,hk,?_⟩
  intro x hx
  have hn : ‖pairCoordinateMap c h k x‖ < R := by simpa only [mem_preimage,mem_ball,dist_zero_right] using hx
  have hu : |(x 1-c)/h| < R := by
    exact (norm_le_pi_norm (pairCoordinateMap c h k x) 0).trans_lt hn
  have hv : |k*x 0| < R := by
    exact (norm_le_pi_norm (pairCoordinateMap c h k x) 1).trans_lt hn
  have hxt : -r ≤ x 0 ∧ x 0 ≤ r := by
    rw [abs_lt] at hv
    constructor <;> nlinarith
  have htt : c-h-r ≤ x 1 ∧ x 1 ≤ c+h+r := by
    rw [abs_lt] at hu
    have hl : -R*h < x 1-c := (lt_div_iff₀ hh).mp hu.1
    have hu' : x 1-c < R*h := (div_lt_iff₀ hh).mp hu.2
    constructor <;> linarith
  have he : (![x 0,x 1] : Base) = x := by ext i; fin_cases i <;> rfl
  rw [←he]
  exact hrect (x 0) hxt (x 1) htt
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
public def centeredOppositeNormal (c h s : ℝ) (x : Base) : Base :=
  ![(x 1-c)^2-h^2,s*x 0]
public def centeredEqualNormal (c h k s : ℝ) (x : Base) : Base :=
  ![(x 1-c)^2-h^2-(h*k*x 0)^2,s*((x 1-c)/h)*x 0]
public def centeredEqualHomotopy (c h k s v : ℝ) (x : Base) : Base :=
  ![(x 1-c)^2-h^2-v*(h*k*x 0)^2,s*((x 1-c)/h)*x 0]
lemma centeredEqualHomotopy_smooth (c h k s : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × Base => centeredEqualHomotopy c h k s z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [centeredEqualHomotopy] <;> fun_prop
lemma centeredEqualHomotopy_zero_iff {c h k s v : ℝ} (hh : 0 < h) (hs : s ≠ 0)
    (hv : 0 ≤ v) (x : Base) :
    centeredEqualHomotopy c h k s v x = 0 ↔
      x = crosscapAxis (c-h) ∨ x = crosscapAxis (c+h) := by
  constructor
  · intro he
    have h0 : (x 1-c)^2-h^2-v*(h*k*x 0)^2 = 0 := congrFun he 0
    have h1 : s*((x 1-c)/h)*x 0 = 0 := congrFun he 1
    have hx0 : x 0 = 0 := by
      by_contra hn
      have hc : x 1 = c := by
        have hc' := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn)).resolve_left hs
        exact sub_eq_zero.mp ((div_eq_zero_iff).mp hc' |>.resolve_right hh.ne')
      rw [hc] at h0
      have := mul_nonneg hv (sq_nonneg (h*k*x 0))
      nlinarith [sq_pos_of_pos hh]
    rw [hx0] at h0
    have hf : (x 1-(c-h))*(x 1-(c+h)) = 0 := by nlinarith [h0]
    rcases mul_eq_zero.mp hf with hl | hr
    · left
      ext i
      fin_cases i <;> simp [crosscapAxis_apply,hx0,sub_eq_zero.mp hl]
    · right
      ext i
      fin_cases i <;> simp [crosscapAxis_apply,hx0,sub_eq_zero.mp hr]
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;>
      simp [centeredEqualHomotopy,crosscapAxis_apply]
lemma centeredOppositeNormal_scaled (c h k s : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) (x : Base) :
    (normalPairScale (h^2) (s/k)).comp (oppositeIndexFrame (pairCoordinateMap c h k x)) =
      defectFrame (centeredOppositeNormal c h s) x := by
  rw [oppositeIndexFrame,normalPairScale_axis]
  congr 1 <;> dsimp [pairCoordinateMap,defectFrame,centeredOppositeNormal]
  · field_simp
  · field_simp
lemma centeredEqualNormal_scaled (c h k s : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) (x : Base) :
    (normalPairScale (h^2) (s/(2*k))).comp (equalIndexFrame (pairCoordinateMap c h k x)) =
      defectFrame (centeredEqualNormal c h k s) x := by
  rw [equalIndexFrame,normalPairScale_axis]
  congr 1 <;> dsimp [pairCoordinateMap,defectFrame,centeredEqualNormal]
  · field_simp
    ring
  · field_simp
theorem centeredOppositeNormal_filling {c h s : ℝ} (hh : 0 < h) (hs : s ≠ 0)
    {U : Set Base} (hU : IsOpen U)
    (haxis : ∀ t ∈ Icc (c-h) (c+h), crosscapAxis t ∈ U) :
    HasRelativeDefectFilling (centeredOppositeNormal c h s) U := by
  obtain ⟨R,k,hR,hk,hbox⟩ := thin_pair_coordinates hh hU haxis
  obtain ⟨B,K,hB,hBI,hK,hKR,hBe⟩ := compact_opposite_index_frame_filling_radius hR
  obtain ⟨A,hA,hAI,hK',hAe⟩ := pullback_model_filling hB hBI hK hBe c h k (h^2) (s/k)
    hh.ne' hk.ne' (pow_ne_zero _ hh.ne') (div_ne_zero hs hk.ne')
  refine ⟨A,(pairCoordinates c h k hh.ne' hk.ne') ⁻¹' K,hA,hK',?_,fun x _ => hAI x,?_⟩
  · intro x hx
    exact hbox (hKR hx)
  · intro x hx
    rw [hAe x hx]
    exact centeredOppositeNormal_scaled c h k s hh.ne' hk.ne' x
theorem centeredEqualNormal_filling {c h k s R : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hs : s ≠ 0) (hR : 1 < R) {U : Set Base}
    (hbox : (pairCoordinateMap c h k) ⁻¹' ball (0:Base) R ⊆ U) :
    HasRelativeDefectFilling (centeredEqualNormal c h k s) U := by
  obtain ⟨B,K,hB,hBI,hK,hKR,hBe⟩ := compact_equal_index_frame_filling_radius hR
  obtain ⟨A,hA,hAI,hK',hAe⟩ := pullback_model_filling hB hBI hK hBe c h k (h^2) (s/(2*k))
    hh.ne' hk.ne' (pow_ne_zero _ hh.ne') (div_ne_zero hs (mul_ne_zero (by norm_num) hk.ne'))
  refine ⟨A,(pairCoordinates c h k hh.ne' hk.ne') ⁻¹' K,hA,hK',?_,fun x _ => hAI x,?_⟩
  · intro x hx
    exact hbox (hKR hx)
  · intro x hx
    rw [hAe x hx]
    exact centeredEqualNormal_scaled c h k s hh.ne' hk.ne' x
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
lemma nonzeroSign_ne_zero (a : ℝ) : nonzeroSign a ≠ 0 := by
  unfold nonzeroSign
  split <;> norm_num
lemma nonzeroSign_cases (a b : ℝ) :
    nonzeroSign a = nonzeroSign b ∨ nonzeroSign b = -nonzeroSign a := by
  unfold nonzeroSign
  split <;> split <;> norm_num
theorem signed_diagonal_filling {p q a b : ℝ} (hpq : p < q)
    {U : Set Base} (hU : IsOpen U)
    (haxis : ∀ t ∈ Icc p q, crosscapAxis t ∈ U) :
    HasRelativeDefectFilling (diagonalDefectModel (endpointSignModel p q a b) p q) U := by
  let c := (p+q)/2
  let h := (q-p)/2
  have hh : 0 < h := by dsimp [h]; linarith
  have hleft : c-h = p := by dsimp [c,h]; ring
  have hright : c+h = q := by dsimp [c,h]; ring
  have hax : ∀ t ∈ Icc (c-h) (c+h), crosscapAxis t ∈ U := by
    simpa only [hleft,hright] using haxis
  rcases nonzeroSign_cases a b with hsame | hopp
  · have hmodel : diagonalDefectModel (endpointSignModel p q a b) p q =
        centeredOppositeNormal c h (nonzeroSign a) := by
      funext x
      rw [diagonalDefectModel_apply,endpointSignModel_same hpq.ne hsame]
      ext i
      fin_cases i
      · dsimp [centeredOppositeNormal,c,h]
        ring
      · dsimp [centeredOppositeNormal]
        ring
    rw [hmodel]
    exact centeredOppositeNormal_filling hh (nonzeroSign_ne_zero a) hU hax
  · obtain ⟨R,k,hR,hk,hbox⟩ := thin_pair_coordinates hh hU hax
    let H := centeredEqualHomotopy c h k (-nonzeroSign a)
    have h1 : H 1 = centeredEqualNormal c h k (-nonzeroSign a) := by
      funext x
      ext i
      fin_cases i <;> simp [H,centeredEqualHomotopy,centeredEqualNormal]
    have h0 : H 0 = diagonalDefectModel (endpointSignModel p q a b) p q := by
      funext x
      rw [diagonalDefectModel_apply,endpointSignModel_opposite hpq.ne hopp]
      ext i
      fin_cases i
      · dsimp [H,centeredEqualHomotopy,c,h]
        ring
      · dsimp [H,centeredEqualHomotopy,c,h]
        field_simp
        ring
    have hfill : HasRelativeDefectFilling (H 1) U := by
      rw [h1]
      exact centeredEqualNormal_filling hh hk (neg_ne_zero.mpr (nonzeroSign_ne_zero a)) hR hbox
    have hz : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ∈ U,
        x ∉ ({crosscapAxis p,crosscapAxis q} : Set Base) → H s x ≠ 0 := by
      intro s hs x _ hx he
      have hr := (centeredEqualHomotopy_zero_iff hh
        (neg_ne_zero.mpr (nonzeroSign_ne_zero a)) hs.1 x).mp he
      rw [hleft,hright] at hr
      exact hx (by simpa only [mem_insert_iff,mem_singleton_iff] using hr)
    have hzU : ({crosscapAxis p,crosscapAxis q} : Set Base) ⊆ U := by
      intro x hx
      rcases hx with (rfl | rfl)
      · exact haxis p (left_mem_Icc.mpr hpq.le)
      · exact haxis q (right_mem_Icc.mpr hpq.le)
    have hres := relativeDefectFilling_homotopy (centeredEqualHomotopy_smooth c h k (-nonzeroSign a))
      hU (isCompact_singleton.insert _) hzU hz hfill
    change HasRelativeDefectFilling (H 0) U at hres
    rwa [h0] at hres
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
theorem normalized_pair_frame_filling {G : Base → Base} (hG : ContDiff ℝ ∞ G)
    {p q : ℝ} (hpq : p < q) {W : Set ℝ} (hW : IsOpen W) (hKW : Icc p q ⊆ W)
    (haxis : ∀ t ∈ W, G (crosscapAxis t) = ![(t-p)*(t-q),0])
    (hIp : Function.Bijective (fderiv ℝ G (crosscapAxis p)))
    (hIq : Function.Bijective (fderiv ℝ G (crosscapAxis q)))
    {U : Set Base} (hU : IsOpen U) (hAU : ∀ t ∈ Icc p q, crosscapAxis t ∈ U) :
    ∃ V : Set Base, IsOpen V ∧ V ⊆ U ∧
      (∀ t ∈ Icc p q, crosscapAxis t ∈ V) ∧ HasRelativeDefectFilling G V := by
  let a := fderiv ℝ G (crosscapAxis p) (![1,0] : Base) 1
  let b := fderiv ℝ G (crosscapAxis q) (![1,0] : Base) 1
  let F := normalizedLinearModel G p q
  let D := diagonalDefectModel (endpointSignModel p q a b) p q
  have hF : ContDiff ℝ ∞ F := normalizedLinearModel_smooth hG p q
  have hD : ContDiff ℝ ∞ D := diagonalDefectModel_smooth (endpointSignModel_smooth p q a b) p q
  have ha : a ≠ 0 := normalized_axis_transverse_nonzero hG.contDiffAt hW
    (hKW (left_mem_Icc.mpr hpq.le)) haxis hIp
  have hb : b ≠ 0 := normalized_axis_transverse_nonzero hG.contDiffAt hW
    (hKW (right_mem_Icc.mpr hpq.le)) haxis hIq
  have hprod : ∀ t, 0 < (fderiv ℝ G (crosscapAxis t) (![1,0] : Base) 1)*
      endpointSignModel p q a b t →
      0 < (fderiv ℝ F (crosscapAxis t) (![1,0] : Base) 1)*
        (fderiv ℝ D (crosscapAxis t) (![1,0] : Base) 1) := by
    intro t ht
    dsimp [F,D]
    rw [normalizedLinearModel_fderiv_axis hG,diagonalDefectModel_fderiv_axis
      (endpointSignModel_smooth p q a b)]
    simpa [normalTransverse,triangularPlaneJet] using ht
  obtain ⟨r₁,O₁,hr₁,hO₁,hrect₁,hz₁⟩ := linearDefectHomotopy_two_zeros hG hpq hW hKW haxis hIp hIq
  obtain ⟨r₂,O₂,hr₂,hO₂,hrect₂,hz₂⟩ := planeDefectInterpolation_two_zeros hF hD hpq
    isOpen_univ (subset_univ _) (fun t _ => normalizedLinearModel_axis G p q t)
    (fun t _ => diagonalDefectModel_axis _ p q t)
    (hprod p (endpointSignModel_left_mul_pos hpq.ne ha))
    (hprod q (endpointSignModel_right_mul_pos hpq.ne hb))
  let V := U ∩ O₁ ∩ O₂
  have hV : IsOpen V := (hU.inter hO₁).inter hO₂
  have hAV : ∀ t ∈ Icc p q, crosscapAxis t ∈ V := by
    intro t ht
    refine ⟨⟨hAU t ht,?_⟩,?_⟩ <;> rw [crosscapAxis_apply]
    · exact hrect₁ 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · exact hrect₂ 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let Z : Set Base := {crosscapAxis p,crosscapAxis q}
  have hZ : IsCompact Z := isCompact_singleton.insert _
  have hZV : Z ⊆ V := by
    rintro x (rfl | rfl)
    · exact hAV p (left_mem_Icc.mpr hpq.le)
    · exact hAV q (right_mem_Icc.mpr hpq.le)
  have hDF : HasRelativeDefectFilling D V := signed_diagonal_filling hpq hV hAV
  have hP1 : planeDefectInterpolation F D 1 = D := by
    funext x
    simp [planeDefectInterpolation]
  have hP0 : planeDefectInterpolation F D 0 = F := by
    funext x
    simp [planeDefectInterpolation]
  have hL1 : linearDefectHomotopy G p q 1 = F := by
    funext x
    simp [linearDefectHomotopy,F]
  have hL0 : linearDefectHomotopy G p q 0 = G := by
    funext x
    simp [linearDefectHomotopy]
  have hFfill : HasRelativeDefectFilling F V := by
    have h := relativeDefectFilling_homotopy (planeDefectInterpolation_smooth hF hD) hV hZ hZV
      (fun s hs x hx hnot he => hnot (by
        have hz := (hz₂ s hs x hx.2).mp he
        simpa only [Z,mem_insert_iff,mem_singleton_iff] using hz))
      (by rw [hP1]; exact hDF)
    rwa [hP0] at h
  have hGfill : HasRelativeDefectFilling G V := by
    have h := relativeDefectFilling_homotopy (linearDefectHomotopy_smooth hG p q) hV hZ hZV
      (fun s hs x hx hnot he => hnot (by
        have hz := (hz₁ s hs x hx.1.2).mp he
        simpa only [Z,mem_insert_iff,mem_singleton_iff] using hz))
      (by rw [hL1]; exact hFfill)
    rwa [hL0] at h
  exact ⟨V,hV,fun _ hx => hx.1.1,hAV,hGfill⟩
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
variable {f : M → ProjectionTarget 3} {p q : M} {A : CrosscapConnectingArc f p q}
theorem CrosscapCoordinateStrip.formal_pair (S : CrosscapCoordinateStrip A)
    (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f) :
    ∃ (V : Set Base) (B : Base → Base →L[ℝ] ProjectionTarget 3) (K : Set Base),
      IsOpen V ∧ V ⊆ S.domain ∧
      (∀ t ∈ Icc A.arc.start A.arc.finish, crosscapAxis t ∈ V) ∧
      ContDiff ℝ ∞ B ∧ IsCompact K ∧ K ⊆ V ∧ tsupport (B-fderiv ℝ S.model) ⊆ K ∧
      (∀ x ∈ V, Function.Injective (B x)) ∧
      ∀ x ∈ V, Function.Injective (fderiv ℝ S.model x) ↔
        x ≠ crosscapAxis A.arc.start ∧ x ≠ crosscapAxis A.arc.finish := by
  obtain ⟨a,d,r,O,hd,hr,hO,hOD,hrect,hN,haxis,hzeros,hIp,hIq,_hvp,_hvq,hdn,hOF⟩ :=
    S.normalized_defect_rectangle_framed hf
  let N := axisNormalizedDefect d (normalDefect S.model a)
  have hAO : ∀ t ∈ Icc A.arc.start A.arc.finish, crosscapAxis t ∈ O := by
    intro t ht
    rw [crosscapAxis_apply]
    exact hrect 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hK : IsCompact (crosscapAxis '' Icc A.arc.start A.arc.finish) :=
    isCompact_Icc.image crosscapAxis.continuous
  obtain ⟨W,hW,hKW,hWO,G,hG,hGW⟩ := CollarVelocity.compact_smooth_extension hK hO
    (by rintro x ⟨t,ht,rfl⟩; exact hAO t ht) hN
  have hAW : ∀ t ∈ Icc A.arc.start A.arc.finish, crosscapAxis t ∈ W :=
    fun t ht => hKW ⟨t,ht,rfl⟩
  have hDG : ∀ x ∈ W, fderiv ℝ G x = fderiv ℝ N x :=
    fun x hx => (hGW.eventuallyEq_of_mem (hW.mem_nhds hx)).fderiv_eq
  have hIpG : Function.Bijective (fderiv ℝ G (crosscapAxis A.arc.start)) := by
    rw [hDG _ (hAW _ (left_mem_Icc.mpr A.arc.start_lt_finish.le))]
    exact hIp
  have hIqG : Function.Bijective (fderiv ℝ G (crosscapAxis A.arc.finish)) := by
    rw [hDG _ (hAW _ (right_mem_Icc.mpr A.arc.start_lt_finish.le))]
    exact hIq
  obtain ⟨V,hV,hVW,hAV,hfill⟩ := normalized_pair_frame_filling hG A.arc.start_lt_finish
    (hW.preimage crosscapAxis.continuous) hAW
    (fun t ht => (hGW ht).trans (haxis t (hWO ht))) hIpG hIqG hW hAW
  have hVO : V ⊆ O := hVW.trans hWO
  obtain ⟨B,K,hB,hK,hKV,hBs,hBI⟩ := actual_relative_frame S.model_smooth a hd hV
    (hVO.trans hOF) (fun x hx => hdn x (hVO hx)) (hGW.mono hVW) hfill
  refine ⟨V,B,K,hV,hVO.trans hOD,hAV,hB,hK,hKV,hBs,hBI,?_⟩
  intro x hx
  have hF := hOF (hVO hx)
  have hbase := normalDefect_immersion_iff S.model a x (normalFrameDomain_nonzero hF)
    (normalFrameDomain_transverse hF)
  have he : N x = 0 ↔ normalDefect S.model a x = 0 := by
    change (planeComplexFrame (d (x 1))).inverse (normalDefect S.model a x) = 0 ↔ _
    constructor
    · intro he
      exact (planeComplexFrame_invertible (hdn x (hVO hx))).inverse.injective
        (he.trans (map_zero _).symm)
    · intro he
      rw [he,map_zero]
  exact hbase.trans ((not_congr he).symm.trans ((not_congr (hzeros x (hVO hx))).trans not_or))
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M]
variable {V : Type*} [NormedAddCommGroup V]
public def coordinatePushforward (c : OpenPartialHomeomorph M Base) (δ : Base → V) : M → V :=
  c.source.indicator (δ ∘ c)
lemma coordinatePushforward_source (c : OpenPartialHomeomorph M Base)
    (δ : Base → V) {q : M} (hq : q ∈ c.source) :
    coordinatePushforward c δ q = δ (c q) := indicator_of_mem hq _
lemma coordinatePushforward_zero_off (c : OpenPartialHomeomorph M Base)
    (δ : Base → V) {q : M} (hq : q ∉ c.symm '' tsupport δ) :
    coordinatePushforward c δ q = 0 := by
  by_cases hs : q ∈ c.source
  · rw [coordinatePushforward_source c δ hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact hq ⟨c q,hz,c.left_inv hs⟩
  · exact indicator_of_notMem hs _
variable [T2Space M]
lemma coordinatePushforward_tsupport (c : OpenPartialHomeomorph M Base)
    {δ : Base → V} (hc : HasCompactSupport δ) (hs : tsupport δ ⊆ c.target) :
    tsupport (coordinatePushforward c δ) ⊆ c.symm '' tsupport δ := by
  have hK : IsCompact (c.symm '' tsupport δ) :=
    hc.image_of_continuousOn (c.continuousOn_symm.mono hs)
  apply closure_minimal _ hK.isClosed
  intro q hq
  by_contra hn
  exact hq (coordinatePushforward_zero_off c δ hn)
variable [ChartedSpace Plane M] [NormedSpace ℝ V]
lemma coordinatePushforward_smooth (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    {δ : Base → V} (hd : ContDiff ℝ ∞ δ) (hc : HasCompactSupport δ)
    (hs : tsupport δ ⊆ c.target) :
    ContMDiff planeModel 𝓘(ℝ,V) ∞ (coordinatePushforward c δ) := by
  intro q
  by_cases hq : q ∈ tsupport (coordinatePushforward c δ)
  · obtain ⟨z,hz,rfl⟩ := coordinatePushforward_tsupport c hc hs hq
    have hsource := c.map_target (hs hz)
    have hlocal := hd.contMDiff.contMDiffAt.comp _
      (hcs.contMDiffAt (c.open_source.mem_nhds hsource))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hsource] with y hy
    exact coordinatePushforward_source c δ hy
  · exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hq)
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (Base)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
theorem coordinate_regular_replacement (c : OpenPartialHomeomorph M Base)
    (hcs : ContMDiffOn planeModel 𝓘(ℝ,Base) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ,Base) planeModel ∞ c.symm c.target)
    {f : M → ProjectionTarget 3} (hf : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ f)
    {φ Q : Base → ProjectionTarget 3} (hQ : ContDiff ℝ ∞ Q)
    (hc : HasCompactSupport Q) {O : Set Base} (hO : IsOpen O) (hOt : O ⊆ c.target)
    (hs : tsupport Q ⊆ O) (hmatch : EqOn φ (f ∘ c.symm) O)
    (hrel : ∀ x ∈ tsupport Q, Function.Injective (fderiv ℝ (φ+Q) x) ↔
      Function.Injective (fderiv ℝ φ x)) :
    ∃ g : M → ProjectionTarget 3, ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g ∧
      (∀ x, Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) g x) ↔
        Function.Injective (mfderiv planeModel 𝓘(ℝ,ProjectionTarget 3) f x)) ∧
      (∀ x ∉ c.symm '' tsupport Q, g =ᶠ[𝓝 x] f) ∧
      ∀ x ∈ c.source, c x ∈ O → g =ᶠ[𝓝 x] (φ+Q) ∘ c := by
  let g := f+coordinatePushforward c Q
  have hg : ContMDiff planeModel 𝓘(ℝ,ProjectionTarget 3) ∞ g :=
    hf.add (coordinatePushforward_smooth c hcs hQ hc (hs.trans hOt))
  have hout : ∀ x ∉ c.symm '' tsupport Q, g =ᶠ[𝓝 x] f := by
    intro x hx
    have hn : x ∉ tsupport (coordinatePushforward c Q) :=
      fun h => hx (coordinatePushforward_tsupport c hc (hs.trans hOt) h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    change f y+coordinatePushforward c Q y = f y
    simp only [Pi.zero_apply] at hy
    rw [hy,add_zero]
  have hmatchG : EqOn (φ+Q) (g ∘ c.symm) O := by
    intro x hx
    have hxt := hOt hx
    change φ x+Q x = f (c.symm x)+coordinatePushforward c Q (c.symm x)
    rw [coordinatePushforward_source c Q (c.map_target hxt),c.right_inv hxt,hmatch hx]
    rfl
  refine ⟨g,hg,?_,hout,?_⟩
  · intro x
    by_cases hx : x ∈ c.symm '' tsupport Q
    · obtain ⟨z,hz,rfl⟩ := hx
      have hzO := hs hz
      have hiF := coordinate_representative_immersion_iff c hcs hci hf hO hOt hmatch hzO
      have hiG := coordinate_representative_immersion_iff c hcs hci hg hO hOt hmatchG hzO
      exact hiG.symm.trans ((hrel z hz).trans hiF)
    · rw [(hout x hx).mfderiv_eq]
      exact Iff.rfl
  · intro x hx hcx
    filter_upwards [c.open_source.mem_nhds hx,
      (c.continuousAt hx).preimage_mem_nhds (hO.mem_nhds hcx)] with y hy hyO
    have he := hmatchG hyO
    change (φ+Q) (c y) = g (c.symm (c y)) at he
    rw [c.left_inv hy] at he
    exact he.symm
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m20 : Prop := ∀ {M : Type} [TopologicalSpace M] [ChartedSpace OAI.ClosedSurfaceR4.Plane M] [IsManifold OAI.ClosedSurfaceR4.planeModel ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → OAI.ClosedSurfaceR4.FiniteOrderSmoothing.ProjectionTarget 3} {p q : M}, ContMDiff OAI.ClosedSurfaceR4.planeModel (modelWithCornersSelf ℝ (OAI.ClosedSurfaceR4.FiniteOrderSmoothing.ProjectionTarget 3)) ∞ f → ∀ (A : OAI.ClosedSurfaceR4.FiniteOrderSmoothing.CrosscapConnectingArc f p q), Nonempty (OAI.ClosedSurfaceR4.FiniteOrderSmoothing.CrosscapCoordinateStrip A)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m20
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → OAI.SM.m15 → OAI.SM.m16 → OAI.SM.m17 → OAI.SM.m18 → OAI.SM.m19 → OAI.SM.m20 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
