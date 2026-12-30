import OMAStatements.S_mo_250386
import Mathlib

open OMA.S_mo_250386 Set Filter MeasureTheory Topology
open scoped Manifold ContDiff
noncomputable section
namespace Counter
variable {n : ℕ}
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev B (n : ℕ) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
def J (f : E n → E n) (x : E n) := (fderiv ℝ f x).toLinearMap.det

lemma intD {f : E n → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E n) :
    Integrable (fun x ↦ fderiv ℝ f x v) ∧ (∫ x, fderiv ℝ f x v) = 0 := by
  have hi : Integrable (fun x ↦ fderiv ℝ f x v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (g := fun L : E n →L[ℝ] ℝ ↦ L v) rfl)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E n ↦ (1:ℝ)) (g := f) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hf.differentiable one_ne_zero x)
  simpa using h

abbrev Form (n : ℕ) := E (n+1) [⋀^Fin n]→L[ℝ] ℝ
def weight (u : E (n+1) → ℝ) (w : Form n) (x : E (n+1)) :=
  extDeriv (fun y ↦ u y • w) x (B (n+1))
def term (u : E (n+1) → ℝ) (w : Form n) (f : E (n+1) → E (n+1))
    (i : Fin (n+1)) (x : E (n+1)) :=
  u (f x) * w (fun j ↦ fderiv ℝ f x (i.removeNth (B (n+1)) j))

lemma cdTerm {u : E (n+1) → ℝ} (hu : ContDiff ℝ 1 u) (w : Form n)
    {f : E (n+1) → E (n+1)} (hf : ContDiff ℝ 2 f) (i : Fin (n+1)) :
    ContDiff ℝ 1 (term u w f i) := by
  exact (hu.comp (hf.of_le (by norm_num))).mul
    (w.toContinuousMultilinearMap.contDiff.comp
      (contDiff_pi.mpr fun _ ↦ (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
        contDiff_const))

lemma expansion {u : E (n+1) → ℝ} (hu : ContDiff ℝ 1 u) (w : Form n)
    {f : E (n+1) → E (n+1)} (hf : ContDiff ℝ 2 f) (x : E (n+1)) :
    weight u w (f x) * J f x =
    ∑ i : Fin (n+1), (-1:ℝ)^i.val * fderiv ℝ (term u w f i) x (B (n+1) i) := by
  let a := fun y ↦ u y • w
  have ha : Differentiable ℝ a := (hu.differentiable one_ne_zero).smul_const w
  have hp := extDeriv_pullback (ha (f x)) (hf.contDiffAt (x := x)) (by simp)
  have hd := ((ha (f x)).comp x (hf.differentiable (by norm_num) x)).continuousAlternatingMapCompContinuousLinearMap
    ((hf.fderiv_right (by norm_num : (1:ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero x)
  have H := congrArg (fun r ↦ r (B (n+1))) hp
  simp only [Function.comp_apply] at hd
  rw [extDeriv_apply hd] at H
  let A := (extDeriv a (f x)).toAlternatingMap
  have hdet : A ((fderiv ℝ f x).toLinearMap ∘ B (n+1)) = weight u w (f x) * J f x := by
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det (B (n+1)) A]
    rw [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
    rfl
  rw [← hdet]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at H
  exact H.symm

lemma localInv {u : E (n+1) → ℝ} (hu : ContDiff ℝ 1 u) (w : Form n)
    {f g : E (n+1) → E (n+1)} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {K : Set (E (n+1))} (hK : IsCompact K) (he : EqOn f g Kᶜ) :
    (∫ x, (weight u w (f x) * J f x - weight u w (g x) * J g x)) = 0 := by
  let a := fun i x ↦ term u w f i x - term u w g i x
  have h (i : Fin (n+1)) := intD (f := a i)
    ((cdTerm hu w hf i).sub (cdTerm hu w hg i)) (by
      apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      by_contra h
      have h' : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds h) fun y hy ↦ he hy
      exact hx (by simp [a, term, h'.eq_of_nhds, h'.fderiv_eq])) (B (n+1) i)
  simp_rw [expansion hu w hf, expansion hu w hg, ← Finset.sum_sub_distrib, ← mul_sub]
  have ha (i : Fin (n+1)) (x : E (n+1)) : fderiv ℝ (term u w f i) x (B (n+1) i) -
      fderiv ℝ (term u w g i) x (B (n+1) i) = fderiv ℝ (a i) x (B (n+1) i) := by
    rw [show a i = term u w f i - term u w g i from rfl,
      fderiv_sub ((cdTerm hu w hf i).differentiable one_ne_zero x)
        ((cdTerm hu w hg i).differentiable one_ne_zero x)]
    rfl
  simp_rw [ha]
  rw [integral_finsetSum _ (fun i _ ↦ (h i).1.const_mul _)]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, (h i).2, mul_zero]

def vol (n : ℕ) : E n [⋀^Fin n]→L[ℝ] ℝ :=
  (B n).det.mkContinuous 1 (by
    intro v
    let : Fact (Module.finrank ℝ (E n) = n) := ⟨by simp [E]⟩
    have h := (B n).orientation.abs_volumeForm_apply_le v
    rw [Orientation.volumeForm_robust (B n).orientation (EuclideanSpace.basisFun (Fin n) ℝ) rfl] at h
    simpa [Real.norm_eq_abs] using h)
def slice (n : ℕ) : Form n := (vol (n+1)).curryLeft (B (n+1) 0)

lemma weight_slice {u : E (n+1) → ℝ} (hu : ContDiff ℝ 1 u) (x : E (n+1)) :
    weight u (slice n) x = fderiv ℝ u x (B (n+1) 0) := by
  unfold weight
  rw [extDeriv_apply ((hu.differentiable one_ne_zero x).smul_const _),
    Finset.sum_eq_single (0 : Fin (n+1))]
  · have hv : slice n (Fin.removeNth 0 (B (n+1))) = 1 := by
      rw [slice, ContinuousAlternatingMap.curryLeft_apply_apply, Fin.removeNth_zero]
      change vol (n+1) (Fin.cons ((B (n+1)) 0) (Fin.tail (B (n+1)))) = 1
      rw [Fin.cons_self_tail]
      exact (B (n+1)).det_self
    simp only [ContinuousAlternatingMap.smul_apply, hv, smul_eq_mul, mul_one]
    simp
  · intro i _ hi
    have hv : slice n (i.removeNth (B (n+1))) = 0 := by
      rw [slice, ContinuousAlternatingMap.curryLeft_apply_apply]
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      apply ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := j.succ) _ (Fin.succ_ne_zero j).symm
      simp [Fin.removeNth, hj]
    simp only [ContinuousAlternatingMap.smul_apply, hv, smul_eq_mul, mul_zero]
    simp
  · simp

open Metric
lemma testFn (n : ℕ) : ∃ u : E (n+1) → ℝ, ContDiff ℝ 1 u ∧
    (0 < ∫ x, weight u (slice n) x) ∧
    ∀ x, 4 ≤ ‖x‖ → weight u (slice n) x = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : ContDiffBump (0:E (n+1)) := ⟨1, 2, by norm_num, by norm_num⟩
  let p : E (n+1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e := B (n+1) 0
  have pe : p e = 1 := by simp [e,p]
  have en : ‖e‖ = 1 := by simp [e]
  let q := ContinuousLinearMap.id ℝ (E (n+1)) - p.smulRight e
  have qe : q e = 0 := by simp [q, pe]
  let U := fun z : ℝ ↦ ∫ t in (0:ℝ)..z, b t
  have dU (z) : HasDerivAt U (b z) z := intervalIntegral.integral_hasDerivAt_right
    (b.continuous.intervalIntegrable _ _) b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    b.continuous.continuousAt
  have hU : ContDiff ℝ 1 U := contDiff_one_iff_deriv.mpr
    ⟨fun z ↦ (dU z).differentiableAt, by rw [show deriv U = b from funext fun z ↦ (dU z).deriv]; exact b.continuous⟩
  let u := fun x ↦ U (p x) * c (q x)
  have hu : ContDiff ℝ 1 u := (hU.comp p.contDiff).mul (c.contDiff.comp q.contDiff)
  have hw (x) : weight u (slice n) x = b (p x) * c (q x) := by
    rw [weight_slice hu]
    have D := ((dU (p x)).comp_hasFDerivAt x p.hasFDerivAt).mul
      (((c.contDiff (n := 1)).differentiable one_ne_zero (q x)).hasFDerivAt.comp x q.hasFDerivAt)
    change fderiv ℝ ((U ∘ p) * (⇑c ∘ q)) x e = _
    rw [D.fderiv]
    simp [pe, qe, mul_comm]
  have hz (x) (hx : 4 ≤ ‖x‖) : weight u (slice n) x = 0 := by
    rw [hw]
    by_cases hp : 2 ≤ ‖p x‖
    · rw [b.zero_of_le_dist (by simpa [b] using hp), zero_mul]
    have hq : 2 ≤ ‖q x‖ := by
      have h := norm_add_le (q x) (p x • e)
      rw [show q x + p x • e = x from sub_add_cancel _ _, norm_smul, en] at h
      linarith
    rw [c.zero_of_le_dist (by simpa [c] using hq), mul_zero]
  refine ⟨u, hu, ?_, hz⟩
  have hcont : Continuous (weight u (slice n)) := by
    rw [funext hw]
    exact (b.continuous.comp p.continuous).mul (c.continuous.comp q.continuous)
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 4) ?_) ?_ (x := 0) ?_
  · intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_ge fun h ↦ hx (hz x h)
  · intro x
    rw [Pi.zero_apply, hw]
    exact mul_nonneg b.nonneg c.nonneg
  · rw [hw, map_zero, map_zero, b.eventuallyEq_one.eq_of_nhds, c.eventuallyEq_one.eq_of_nhds]
    norm_num

lemma fullRank {f : E (n+1) → E (n+1)} (hf : ContDiff ℝ 2 f)
    {C : ℝ} (hc : ∀ x, ‖f x - x‖ ≤ C) : ∃ x, J f x ≠ 0 := by
  obtain ⟨u, hu, hpos, hz⟩ := testFn n
  by_contra! h
  have c0 : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  let b : ContDiffBump (0:E (n+1)) := ⟨C+5,C+6, by linarith, by linarith⟩
  let g := fun x ↦ x + b x • (f x - x)
  have hg : ContDiff ℝ 2 g := contDiff_id.add (b.contDiff.smul (hf.sub contDiff_id))
  have H := localInv hu (slice n) contDiff_id hg (isCompact_closedBall 0 b.rOut)
    (by intro x hx; simp [g,b.zero_of_le_dist (le_of_not_ge hx)])
  have eq (x) : weight u (slice n) (g x) * J g x = 0 := by
    by_cases hx : x ∈ ball 0 b.rIn
    · have he : g =ᶠ[𝓝 x] f := by
        filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
        simp [g,hy]
      rw [show J g x = J f x from congrArg (fun L : E (n+1) →L[ℝ] E (n+1) ↦ L.toLinearMap.det) he.fderiv_eq, h, mul_zero]
    · rw [hz, zero_mul]
      have hm := norm_sub_norm_le x (g x)
      have hs : x - g x = -(b x • (f x - x)) := by simp [g]
      rw [hs, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg] at hm
      simp [mem_ball,b] at hx
      linarith [mul_le_of_le_one_left (norm_nonneg (f x - x)) (b.le_one (x := x)),hc x]
  have ji (x : E (n+1)) : J id x = 1 := by
    unfold J
    rw [fderiv_id]
    exact LinearMap.det_id
  simp only [eq, ji, id_eq, mul_one, sub_zero] at H
  exact hpos.ne' H
section Average
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def avg (a : E n × ℝ → V) (x : E n) := ∫ t in Icc (0:ℝ) 1, a (x,t)
def px (a : E n × ℝ → V) (z : E n × ℝ) :=
  (fderiv ℝ a z).comp (ContinuousLinearMap.inl ℝ (E n) ℝ)

lemma dAvg {a : E n × ℝ → V} (ha : ContDiff ℝ 1 a) (x : E n) :
    HasFDerivAt (avg a) (avg (px a) x) x := by
  have hp : Continuous (px a) := (ha.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hp.continuousOn
  have hv (y : E n) : Continuous fun t ↦ a (y,t) := ha.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Icc (0:ℝ) 1)) (F := fun y t ↦ a (y,t)) (F' := fun y t ↦ px a (y,t))
    (bound := fun _ ↦ C) (closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y ↦ (hv y).aestronglyMeasurable) ((hv x).integrableOn_Icc)
    ((hp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall fun t y _ ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hC (y,t) ⟨hy,ht⟩
  · exact (ha.differentiable one_ne_zero (y,t)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (𝕜 := ℝ) t y))

lemma avgTwo {a : E n × ℝ → V} (ha : ContDiff ℝ 2 a) : ContDiff ℝ 2 (avg a) := by
  have ha1 := ha.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have hp : ContDiff ℝ 1 (px a) :=
    (ha.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_comp contDiff_const
  have hpp : Continuous (px (px a)) :=
    (hp.continuous_fderiv one_ne_zero).clm_comp continuous_const
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (dAvg ha1 x).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (avg a) = avg (px a) from funext fun x ↦ (dAvg ha1 x).fderiv,
    contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (dAvg hp x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (avg (px a)) = avg (px (px a)) from funext fun x ↦ (dAvg hp x).fderiv]
  let : SecondCountableTopologyEither ℝ (E n →L[ℝ] E n →L[ℝ] V) := ⟨Or.inl inferInstance⟩
  exact continuous_parametric_integral_of_continuous (f := fun x t ↦ px (px a) (x,t)) hpp isCompact_Icc
end Average

lemma openReg {f : E n → E n} (hf : ContDiff ℝ 2 f) {x : E n} (hx : J f x ≠ 0) :
    ∃ s : Set (E n), IsOpen s ∧ x ∈ s ∧ InjOn f s := by
  let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hx).toContinuousLinearEquiv
  have h : HasFDerivAt f (e : E n →L[ℝ] E n) x := (hf.differentiable (by norm_num) x).hasFDerivAt
  have hh := hf.contDiffAt (x := x)
  let g := hh.toOpenPartialHomeomorph f h (by norm_num)
  exact ⟨g.source, g.open_source, hh.mem_toOpenPartialHomeomorph_source h (by norm_num), g.injOn⟩

lemma rigidAvg {a : E (n+1) × ℝ → E (n+1)} (ha : ContDiff ℝ 2 a)
    (h0 : ∀ x, a (x,0) = x) (h1 : ∀ x, a (x,1) = x)
    (hm : ∀ x s t, a (x,s+t) = a (a (x,s),t))
    (C : ℝ) (hc : ∀ x t, t ∈ Icc (0:ℝ) 1 → ‖a (x,t) - x‖ ≤ C) :
    ∀ x t, a (x,t) = x := by
  let f := avg a
  have hf : ContDiff ℝ 2 f := avgTwo ha
  have ac (x) : Continuous fun t : ℝ ↦ a (x,t) := ha.continuous.comp (continuous_const.prodMk continuous_id)
  have fe (x) : f x = ∫ t in (0:ℝ)..1, a (x,t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    rfl
  have bound (x) : ‖f x - x‖ ≤ C := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := 1) (f := fun t ↦ a (x,t) - x) (C := C)
      (fun t ht ↦ hc x t (Ioc_subset_Icc_self (by simpa [uIoc_of_le zero_le_one] using ht)))
    rw [intervalIntegral.integral_sub ((ac x).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)] at h
    simpa [fe] using h
  have inv (x) (s : ℝ) : f (a (x,s)) = f x := by
    have per : Function.Periodic (fun t ↦ a (x,t)) 1 := fun t ↦ by
      dsimp
      rw [hm, h1]
    rw [fe, fe]
    simp_rw [← hm x s]
    rw [intervalIntegral.integral_comp_add_left (fun t ↦ a (x,t))]
    simpa using per.intervalIntegral_add_eq s 0
  let R := {x | J f x ≠ 0}
  have fix : ∀ x ∈ R, ∀ t, a (x,t) = x := by
    intro x hx
    obtain ⟨s,ho,hs,hi⟩ := openReg hf hx
    let T := {t : ℝ | a (x,t) = x}
    have hT : T = (fun t : ℝ ↦ a (x,t)) ⁻¹' s := by
      ext t
      exact ⟨fun e ↦ show a (x,t) ∈ s from (show a (x,t) = x from e).symm ▸ hs,
        fun h ↦ hi h hs (inv x t)⟩
    have cl : IsClopen T := ⟨isClosed_eq (ac x) continuous_const, by rw [hT]; exact ho.preimage (ac x)⟩
    intro t; change t ∈ T; rw [cl.eq_univ ⟨0,h0 x⟩]; trivial
  have cont : Continuous (J f) := ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by norm_num))
  have ho : IsOpen R := isOpen_ne_fun cont continuous_const
  have hR : R = {x | J f x = 1} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ne_zero_of_eq_one hx⟩
    have he : f =ᶠ[𝓝 x] id := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simp [fe, fix y hy]
    change J f x = 1
    unfold J
    rw [he.fderiv_eq,fderiv_id]
    exact LinearMap.det_id
  have cl : IsClopen R := ⟨by rw [hR]; exact isClosed_eq cont continuous_const, ho⟩
  exact fun x ↦ fix x (by rw [cl.eq_univ (fullRank hf bound)]; trivial)


section Cover
variable {M : Type} [TopologicalSpace M] {p : E n → M}

structure Deck (p : E n → M) : Prop where
  cov : IsCoveringMap p
  sur : Function.Surjective p
  trans : ∀ x y, p x = p y → ∃ g : E n → E n, g x = y ∧ (∀ z, p (g z) = p z) ∧
    ContDiff ℝ ∞ g ∧ ∀ z, 0 < J g z

lemma Deck.chart (h : Deck p) (y : M) :
    ∃ e : OpenPartialHomeomorph M (E n), y ∈ e.source ∧ ⇑e.symm = p := by
  obtain ⟨x,rfl⟩ := h.sur y
  obtain ⟨e,he,hp⟩ := h.cov.isLocalHomeomorph x
  exact ⟨e.symm, hp.symm ▸ e.map_source he, hp.symm⟩

def Deck.cs (h : Deck p) : ChartedSpace (E n) M where
  atlas := {e | ⇑e.symm = p}
  chartAt y := (h.chart y).choose
  mem_chart_source y := (h.chart y).choose_spec.1
  chart_mem_atlas y := (h.chart y).choose_spec.2

lemma Deck.coord (h : Deck p) (e : OpenPartialHomeomorph M (E n)) (he : ⇑e.symm = p)
    {x : E n} (hx : p x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ p) x ∧ 0 < J (e ∘ p) x := by
  obtain ⟨g, hg, hp, hs, hj⟩ := h.trans x (e (p x)) (by simpa only [he] using (e.left_inv hx).symm)
  have eq : e ∘ p =ᶠ[𝓝 x] g := by
    filter_upwards [hs.continuous.continuousAt (e.open_target.mem_nhds (hg.symm ▸ e.map_source hx))] with y hy
    change e (p y) = g y
    rw [← hp y, ← he,e.right_inv hy]
  refine ⟨hs.contDiffAt.congr_of_eventuallyEq eq, ?_⟩
  unfold J
  rw [eq.fderiv_eq]
  exact hj x

lemma Deck.mani (h : Deck p) : letI := h.cs; IsManifold (𝓡 n) ∞ M := by
  let := h.cs
  apply isManifold_of_contDiffOn
  intro e e' he he' x hx
  change ⇑e.symm = p at he
  have ht : e.symm x ∈ e'.source := hx.1.2
  rw [he] at ht
  change ContDiffWithinAt ℝ ∞ (e' ∘ e.symm) _ x
  rw [he]
  exact (h.coord e' he' ht).1.contDiffWithinAt

def Deck.orient (h : Deck p) : letI := h.cs; letI := h.mani; OrientedAtlas n M := by
  let := h.cs
  let := h.mani
  refine ⟨atlas (E n) M, fun _ he ↦ IsManifold.subset_maximalAtlas he,
    fun x ↦ ⟨chartAt (E n) x,chart_mem_atlas _ _,mem_chart_source _ _⟩, ?_⟩
  intro e he e' he' x hx
  change ⇑e.symm = p at he
  rw [he]
  exact (h.coord e' he' (by rw [← he,e.left_inv hx.1]; exact hx.2)).2

lemma Deck.smooth (h : Deck p) : letI := h.cs; ContMDiff (𝓡 n) (𝓡 n) ∞ p := by
  let := h.cs
  let := h.mani
  intro x
  obtain ⟨e,he,hp⟩ := h.cov.isLocalHomeomorph x
  have hm : e.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    IsManifold.subset_maximalAtlas (show ⇑e.symm.symm = p from hp.symm)
  exact (contMDiffAt_symm_of_mem_maximalAtlas hm he).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hp)

lemma Deck.up {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : Deck p)
    {a : V → E n} (ha : Continuous a) (hs : letI := h.cs; ContMDiff 𝓘(ℝ,V) (𝓡 n) ∞ (p ∘ a)) :
    ContDiff ℝ ∞ a := by
  let := h.cs
  let := h.mani
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨e,he,hp⟩ := h.cov.isLocalHomeomorph (a x)
  have hm : e.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    IsManifold.subset_maximalAtlas (show ⇑e.symm.symm = p from hp.symm)
  have hx : (p ∘ a) x ∈ e.symm.source := by rw [hp]; exact e.map_source he
  rw [← contMDiffAt_iff_contDiffAt]
  apply ((contMDiffAt_of_mem_maximalAtlas hm hx).comp x (hs x)).congr_of_eventuallyEq
  filter_upwards [ha.continuousAt (e.open_source.mem_nhds he)] with y hy
  simp only [Function.comp_apply,hp,e.left_inv hy]
end Cover


set_option maxHeartbeats 800000 in
lemma noCircle {M : Type} [TopologicalSpace M] {p : E (n+1) → M} (h : Deck p)
    (central : ∀ a : E (n+1) × ℝ → E (n+1), Continuous a → (∀ x, a (x,0) = x) →
      (∀ x, p (a (x,1)) = p x) →
      (∀ g : E (n+1) → E (n+1), Continuous g → (∀ x, p (g x) = p x) →
        ∀ x t, a (g x,t) = g (a (x,t))) →
      (∀ x, a (x,1) = x) ∧ ∃ C : ℝ, ∀ x t, t ∈ Icc (0:ℝ) 1 → ‖a (x,t) - x‖ ≤ C) :
    let := h.cs; letI := h.mani; HasOnlyTrivialCircleAction (n+1) M := by
  let := h.cs
  let := h.mani
  change HasOnlyTrivialCircleAction (n+1) M
  intro act hs h0 hm z y
  let b := fun t : ℝ ↦ Circle.exp (t * (2 * Real.pi))
  have b0 : b 0 = 1 := by simp [b]
  have b1 : b 1 = 1 := by simp [b]
  let F := fun q : E (n+1) × ℝ ↦ act (b q.2,p q.1)
  have cd : ContMDiff 𝓘(ℝ,E (n+1) × ℝ) (𝓡 (n+1)) ∞ F :=
    hs.comp ((contMDiff_circleExp.comp (contDiff_snd.mul contDiff_const).contMDiff).prodMk
      (h.smooth.comp contDiff_fst.contMDiff))
  obtain ⟨a,⟨ha0,ha⟩,_⟩ := h.cov.existsUnique_continuousMap_lifts ⟨F,cd.continuous⟩
    (0,0) 0 (by change p 0 = act (b 0,p 0); rw [b0,h0])
  have ap (x t) : p (a (x,t)) = act (b t,p x) := congrFun ha (x,t)
  have az : (fun x ↦ a (x,0)) = id := h.cov.eq_of_comp_eq
    (a.continuous.comp (continuous_id.prodMk continuous_const)) continuous_id
    (by funext x; simp [ap,b0,h0]) 0 ha0
  have zero (x) : a (x,0) = x := congrFun az x
  have comm (g : E (n+1) → E (n+1)) (cg : Continuous g) (hg : ∀ x, p (g x) = p x) (x t) :
      a (g x,t) = g (a (x,t)) := by
    exact congrFun (h.cov.eq_of_comp_eq
      (g₁ := fun s : ℝ ↦ a (g x,s)) (g₂ := fun s ↦ g (a (x,s)))
      (by fun_prop) (by fun_prop) (by funext s; simp [hg,ap]) 0 (by simp [zero])) t
  obtain ⟨one,C,H⟩ := central a a.continuous zero (by intro x; rw [ap,b1,h0]) comm
  have add (x) (s t : ℝ) : a (x,s+t) = a (a (x,s),t) := by
    exact congrFun (h.cov.eq_of_comp_eq
      (g₁ := fun r : ℝ ↦ a (x,s+r)) (g₂ := fun r ↦ a (a (x,s),r))
      (by fun_prop) (by fun_prop) (by
        funext r
        simp only [Function.comp_apply,ap]
        rw [← hm]
        simp [b,add_mul,Circle.exp_add,mul_comm]) 0 (by simp [zero])) t
  have cda : ContDiff ℝ ∞ (⇑a) := h.up a.continuous (by rw [ha]; exact cd)
  obtain ⟨x,rfl⟩ := h.sur y
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  have he : b (t / (2 * Real.pi)) = Circle.exp t := by
    unfold b
    rw [div_mul_cancel₀ t (by positivity)]
  rw [← he, ← ap, rigidAvg (cda.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) zero one add C H]


namespace HW
abbrev V := E 3
abbrev L := Fin 3 → ℤ
def s (z : ℤ) : ℤ := if z%2 = 0 then 1 else -1
lemma ss (z) : s z * s z = 1 := by unfold s; split <;> norm_num
lemma sm (a b d : ℤ) : s (a + s d * b) = s a * s b := by
  unfold s
  split_ifs <;> omega
lemma si (z d : ℤ) : s (-(s d * z)) = s z := by
  unfold s
  split_ifs <;> omega

structure G where
  v : L
  even : (v 0 + v 1 + v 2)%2 = 0

lemma G.ext {a b : G} (h : a.v = b.v) : a = b := by
  cases a; cases b; cases h; rfl

lemma G.ext_v {a b : G} (h : ∀ i, a.v i = b.v i) : a = b :=
  G.ext (funext h)

def S (g : G) (i : Fin 3) := s (g.v (i+1))

instance : One G := ⟨⟨fun _ ↦ 0,by decide⟩⟩
instance : Mul G := ⟨fun g h ↦ ⟨fun i ↦ g.v i + S g i * h.v i, by
  have eg := g.even
  have eh := h.even
  dsimp [S,s]
  split_ifs <;> omega⟩⟩
instance : Inv G := ⟨fun g ↦ ⟨fun i ↦ -(S g i * g.v i), by
  have eg := g.even
  dsimp [S,s]
  split_ifs <;> omega⟩⟩
@[simp] lemma mval (g h : G) (i) : (g*h).v i = g.v i + S g i * h.v i := rfl
@[simp] lemma sval (g h : G) (i) : S (g*h) i = S g i * S h i := sm .. 
@[simp] lemma ival (g : G) (i) : (g⁻¹).v i = -(S g i * g.v i) := rfl
@[simp] lemma sis (g : G) (i) : S g⁻¹ i = S g i := si ..
@[simp] lemma ov (i) : (1:G).v i = 0 := rfl
@[simp] lemma os (i) : S 1 i = 1 := rfl

instance : Group G where
  one_mul g := G.ext_v fun i ↦ by simp
  mul_one g := G.ext_v fun i ↦ by simp
  mul_assoc a b c := G.ext_v fun i ↦ by simp; ring
  inv_mul_cancel g := G.ext_v fun i ↦ by simp

instance : SMul G V := ⟨fun g x ↦ WithLp.toLp 2 fun i ↦ (g.v i : ℝ) + S g i * x i⟩
@[simp] lemma act (g : G) (x : V) (i) : (g • x) i = (g.v i : ℝ) + S g i * x i := rfl

instance : MulAction G V where
  one_smul x := by ext i; simp
  mul_smul g h x := by ext i; simp; ring

lemma cd (g : G) : ContDiff ℝ ∞ (fun x : V ↦ g • x) := by
  apply contDiff_euclidean.mpr
  intro i
  simp only [act]
  exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff)
instance : ContinuousConstSMul G V := ⟨fun g ↦ (cd g).continuous⟩

lemma fixed (g : G) (x : V) (h : g • x = x) : g = 1 := by
  have aux (i : Fin 3) (hi : g.v (i+1)%2 = 0) : g.v i = 0 := by
    have eq := congrArg (fun y : V ↦ y i) h
    simpa [S,s,hi] using eq
  have a := aux 0
  have b := aux 1
  have c := aux 2
  change g.v 1 % 2 = 0 → g.v 0 = 0 at a
  change g.v 2 % 2 = 0 → g.v 1 = 0 at b
  change g.v 0 % 2 = 0 → g.v 2 = 0 at c
  have e := g.even
  apply G.ext_v; intro i
  rw [ov]
  fin_cases i
  · change g.v 0 = 0; omega
  · change g.v 1 = 0; omega
  · change g.v 2 = 0; omega

instance : IsCancelSMul G V := isCancelSMul_iff_eq_one_of_smul_eq.mpr fixed

lemma Sabs (g : G) (i) : |(S g i:ℝ)| = 1 := by
  unfold S s
  split <;> norm_num

instance : ProperlyDiscontinuousSMul G V := by
  rw [properlyDiscontinuousSMul_iff]
  intro K L hK hL
  obtain ⟨a,ha⟩ := hK.isBounded.exists_norm_le
  obtain ⟨b,hb⟩ := hL.isBounded.exists_norm_le
  obtain ⟨m,hm⟩ := exists_int_gt (a+b)
  apply Set.Finite.of_finite_image (f := G.v) _ (fun _ _ _ _ e ↦ G.ext e)
  apply (Set.finite_Icc (fun _ : Fin 3 ↦ -m) (fun _ ↦ m)).subset
  rintro _ ⟨g,⟨_,⟨x,hx,rfl⟩,hy⟩,rfl⟩
  have h (i : Fin 3) : -m ≤ g.v i ∧ g.v i ≤ m := by
    have H := (PiLp.norm_apply_le (g • x) i).trans (hb _ hy)
    have T := (PiLp.norm_apply_le x i).trans (ha x hx)
    rw [Real.norm_eq_abs, act] at H
    rw [Real.norm_eq_abs] at T
    have z := abs_sub ((g.v i:ℝ) + S g i * x i) (S g i * x i)
    rw [add_sub_cancel_right, abs_mul (S g i : ℝ), Sabs] at z
    have zh : |(g.v i:ℝ)| ≤ m := by linarith
    exact_mod_cast abs_le.mp zh
  exact ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩

abbrev M := Quotient (MulAction.orbitRel G V)
def p : V → M := Quotient.mk _
lemma same (x y : V) : p x = p y ↔ ∃ g : G, g • x = y :=
  eq_comm.trans (Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff))
lemma pg (g : G) (x : V) : p (g • x) = p x := ((same x _).mpr ⟨g,rfl⟩).symm


lemma detpos (g : G) (x : V) : 0 < J (fun y ↦ g • y) x := by
  let f := fun y : V ↦ g • y
  let D := (fderiv ℝ f x).toLinearMap
  have h (i j : Fin 3) : LinearMap.toMatrix (B 3) (B 3) D i j =
      (S g i : ℝ) * (if i = j then 1 else 0) := by
    let l : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have hf : HasFDerivAt f (fderiv ℝ f x) x := ((cd g).differentiable (by simp) x).hasFDerivAt
    have he : l ∘ f = fun y ↦ (g.v i : ℝ) + (S g i : ℝ) * l y := rfl
    have hD := l.hasFDerivAt.comp x hf
    rw [he] at hD
    have eq := hD.unique ((l.hasFDerivAt.const_mul (S g i : ℝ)).const_add (g.v i : ℝ))
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    change l (fderiv ℝ f x (B 3 j)) = _
    have hh := DFunLike.congr_fun eq (B 3 j)
    simpa [l,PiLp.single_apply,eq_comm] using hh
  change 0 < D.det
  rw [← LinearMap.det_toMatrix (B 3),Matrix.det_fin_three]
  have prod : S g 0 * S g 1 * S g 2 = 1 := by
    change s (g.v 1) * s (g.v 2) * s (g.v 0) = 1
    have he := g.even
    unfold s
    split_ifs <;> norm_num <;> omega
  have pr : (S g 0:ℝ) * S g 1 * S g 2 = 1 := by exact_mod_cast prod
  norm_num [h, pr,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]

lemma deck : Deck p where
  cov := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := V)).isCoveringMap
  sur := fun y ↦ Quotient.exists_rep y
  trans x y e := by
    obtain ⟨g,rfl⟩ := (same x y).mp e
    exact ⟨_,rfl,pg g,cd g,detpos g⟩

def tr (k : L) : G := ⟨fun i ↦ 2*k i, by omega⟩
@[simp] lemma St (k : L) (i) : S (tr k) i = 1 := by simp [S,s,tr]
@[simp] lemma tv (k : L) (i) : (tr k).v i = 2*k i := rfl

def box : Set V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ''
  Icc 0 (fun _ ↦ (2:ℝ))
lemma boxComp : IsCompact box := isCompact_Icc.image (ContinuousLinearEquiv.continuous _)
lemma reduce (x : V) : ∃ k, tr k • x ∈ box := by
  let k : L := fun i ↦ -⌊x i / 2⌋
  have h (i) : 0 ≤ (tr k • x) i ∧ (tr k • x) i ≤ 2 := by
    simp [k]
    constructor <;> linarith [Int.floor_le (x i / 2),Int.lt_floor_add_one (x i / 2)]
  exact ⟨k, (tr k • x).ofLp, ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,rfl⟩
instance : CompactSpace M := by
  have H : p '' box = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := deck.sur y
    obtain ⟨k,hk⟩ := reduce x
    exact ⟨_,hk,pg _ _⟩
  exact ⟨H ▸ boxComp.image deck.cov.continuous⟩

lemma center (g : G) (h : ∀ d : G, g*d = d*g) : g = 1 := by
  have a (d : G) (i : Fin 3) := congrArg (fun e : G ↦ e.v i) (h d)
  simp only [mval] at a
  have b (i : Fin 3) : S g i = 1 := by
    have u := a (tr fun _ ↦ 1) i
    simp at u
    omega
  have c (d : G) (i : Fin 3) (hi : S d i = -1) : g.v i = 0 := by
    have u := a d i
    rw [b,hi] at u
    omega
  apply G.ext_v; intro i
  rw [ov]
  fin_cases i
  · exact c ⟨![1,1,0],by decide⟩ 0 (by decide)
  · exact c ⟨![1,0,1],by decide⟩ 1 (by decide)
  · exact c ⟨![1,1,0],by decide⟩ 2 (by decide)

lemma trivialAction : letI := deck.cs; letI := deck.mani; HasOnlyTrivialCircleAction 3 M := by
  apply noCircle (n := 2) deck
  intro a ha h0 h1 comm
  change V × ℝ → V at a
  have co (g : G) (x : V) t : a (g • x,t) = g • (show V from a (x,t)) :=
    comm _ (cd g).continuous (pg g) x t
  constructor
  · obtain ⟨g,hg⟩ := (same 0 _).mp (h1 0).symm
    have eq : (fun x : V ↦ a (x,1)) = fun x ↦ g • x :=
      deck.cov.eq_of_comp_eq (by fun_prop) (cd g).continuous (by funext x; exact (h1 x).trans (pg g x).symm) 0 hg.symm
    have e (x : V) : a (x,1) = g • x := congrFun eq x
    have H : g = 1 := by
      apply center
      intro d
      apply IsCancelSMul.right_cancel _ _ (0:V)
      rw [mul_smul,mul_smul,← e,← e,co]
    simp [e,H]
  · have compact := boxComp.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
    obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn (ha.sub continuous_fst).continuousOn
    refine ⟨C,fun x t ht ↦ ?_⟩
    change V at x
    obtain ⟨k,hk⟩ := reduce x
    have e : a (tr k • x,t) - tr k • x = a (x,t) - x := by
      rw [co]
      ext i
      simp
    rw [← e]
    exact hC (tr k • x,t) ⟨hk,ht⟩


def triple (g : G) : G := ⟨fun i ↦ 3 * g.v i,by have := g.even; omega⟩
@[simp] lemma tripleS (g : G) (i) : S (triple g) i = S g i := by
  have p (z : ℤ) : s (3*z) = s z := by
    have h : (3*z)%2 = z%2 := by omega
    simp only [s,h]
  exact p _
@[simp] lemma tripleV (g : G) (i) : (triple g).v i = 3*g.v i := rfl

def D : V → V := fun x ↦ (3:ℝ) • x
lemma Dact (g : G) (x : V) : D (g • x) = triple g • D x := by
  ext i
  simp [D]
  ring

def F : M → M := Quotient.lift (fun x ↦ p (D x)) (by
  intro x y h
  obtain ⟨g,rfl⟩ := (same x y).mp (Quotient.sound h)
  rw [Dact,pg])
lemma Fp (x : V) : F (p x) = p (D x) := rfl

def r (y : V) (k : L) := (3:ℝ)⁻¹ • (tr k • y)
lemma Dr (y : V) (k : L) : D (r y k) = tr k • y := smul_inv_smul₀ (by norm_num : (3:ℝ) ≠ 0) _
lemma Di : Function.Injective D := by
  intro x y h
  have he := congrArg (fun z : V ↦ (3:ℝ)⁻¹ • z) h
  simpa [D, inv_smul_smul₀ (by norm_num : (3:ℝ) ≠ 0)] using he

abbrev T := Fin 3 → Fin 3
def num (k : T) : L := fun i ↦ (k i).val
def pt (y : V) (k : T) := p (r y (num k))

lemma pt_inj (y : V) : Function.Injective (pt y) := by
  intro k l e
  obtain ⟨g,hg⟩ := (same _ _).mp e
  have he := congrArg D hg
  rw [Dact, Dr, Dr, ← mul_smul] at he
  have hh := IsCancelSMul.right_cancel _ _ y he
  funext i
  apply Fin.ext
  have H := congrArg (fun a : G ↦ a.v i) hh
  have hS := congrArg (fun a : G ↦ S a i) hh
  simp only [sval,tripleS,St,mul_one] at hS
  simp only [mval,tripleV,tripleS,hS,tv,num,one_mul] at H
  omega

lemma fiber (x y : V) : F (p x) = p y ↔ ∃ k, pt y k = p x := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (same y (D x)).mp h.symm
    let m : L := fun i ↦ (g⁻¹).v i
    have he : g⁻¹ • x = r y m := by
      apply Di
      rw [Dr,Dact,← hg,← mul_smul]
      have e : triple g⁻¹ * g = tr m := by
        apply G.ext_v; intro i
        simp [m]
        ring
      rw [e]
    let k : T := fun i ↦ ⟨(m i % 3).toNat,by omega⟩
    let d : L := fun i ↦ m i / 3
    have eq : tr d • r y (num k) = r y m := by
      apply Di
      rw [Dact,Dr,Dr,← mul_smul]
      have eg : triple (tr d) * tr (num k) = tr m := by
        apply G.ext_v; intro i
        simp only [mval,tripleV,tv,tripleS,St,one_mul,num,k,d]
        omega
      rw [eg]
    exact ⟨k,by unfold pt; rw [← pg (tr d) (r y (num k)),eq,← he,pg]⟩
  · rintro ⟨k,hk⟩
    rw [← hk]
    unfold pt
    rw [Fp,Dr,pg]

lemma cdD : ContDiff ℝ ∞ D := ((3:ℝ) • ContinuousLinearMap.id ℝ V).contDiff
lemma smoothF : letI := deck.cs; ContMDiff (𝓡 3) (𝓡 3) ∞ F := by
  let := deck.cs
  let := deck.mani
  change ContMDiff (𝓡 3) (𝓡 3) ∞ F
  intro x
  obtain ⟨e,hx,he⟩ := deck.chart x
  have hm : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.subset_maximalAtlas he
  apply ((deck.smooth.comp cdD.contMDiff).contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas hm hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  change F z = p (D (e z))
  rw [← Fp, show p (e z) = z by simpa only [he] using e.left_inv hz]

lemma positiveF (x : M) :
    letI := deck.cs; letI := deck.mani; HasPositiveJacobian 3 M deck.orient F x := by
  let := deck.cs
  let := deck.mani
  obtain ⟨e,hx,he⟩ := deck.chart x
  obtain ⟨d,hy,hd⟩ := deck.chart (F x)
  refine ⟨e,he,d,hd,hx,hy,?_⟩
  have h : p (e x) = x := by simpa only [he] using e.left_inv hx
  have hh : p (D (e x)) ∈ d.source := by rw [← Fp,h]; exact hy
  obtain ⟨hc,hj⟩ := deck.coord d hd hh
  rw [he]
  change 0 < J ((d ∘ p) ∘ D) (e x)
  unfold J
  rw [fderiv_comp _ (hc.differentiableAt (by simp)) (cdD.differentiable (by simp) _),
    ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
  apply mul_pos hj
  have hd' : HasFDerivAt D ((3:ℝ) • ContinuousLinearMap.id ℝ V) (e x) :=
    (hasFDerivAt_id _).const_smul (3:ℝ)
  rw [hd'.fderiv]
  change 0 < LinearMap.det ((3:ℝ) • (LinearMap.id : V →ₗ[ℝ] V))
  rw [LinearMap.det_smul, LinearMap.det_id]
  positivity

set_option maxHeartbeats 800000 in
lemma flexible : letI := deck.cs; letI := deck.mani; ¬ IsInflexible 3 M deck.orient := by
  classical
  let := deck.cs
  let := deck.mani
  change ¬ IsInflexible 3 M deck.orient
  intro hi
  have hd : HasSmoothDegree 3 M deck.orient F 27 := by
    refine ⟨smoothF,⟨p 0,fun x _ ↦ Or.inl (positiveF x)⟩,?_⟩
    intro y _
    obtain ⟨z,rfl⟩ := deck.sur y
    refine ⟨Finset.univ.image (pt z),?_,?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := deck.sur x
      simp [fiber]
    · have H (x) : localSign 3 M deck.orient F x = 1 := by
        unfold localSign
        rw [if_pos (positiveF x)]
      simp only [H,Finset.sum_const, Finset.card_image_of_injective _ (pt_inj z)]
      norm_num [T, Fintype.card_fun]
  have := hi F smoothF 27 hd
  omega

end HW

lemma onlyFirst : (type_of% @OMA.S_mo_250386.main) ↔
    (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
        (A : OrientedAtlas n M), IsInflexible n M A → HasOnlyTrivialCircleAction n M) := by
  let := HW.deck.cs
  let := HW.deck.mani
  let : SecondCountableTopology HW.M := (HW.deck.cov.isQuotientMap HW.deck.sur).secondCountableTopology HW.deck.cov.isOpenMap
  refine ⟨?_,Or.inl⟩
  rintro (h|h)
  · exact h
  · exact (HW.flexible (h 3 HW.M HW.deck.orient HW.trivialAction)).elim

end Counter


namespace Counter

open Real in
lemma argument (z : Circle) :
    ∃ l : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞ l z ∧ ∀ y, Circle.exp (l y) = y := by
  let a : Circle → ℂ := fun y ↦ ↑(y * z⁻¹)
  have ca : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ a :=
    by
      let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
      have H : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := contMDiff_coe_sphere (E := ℂ) (n := 1)
      exact H.comp (contMDiff_mul_right (a := z⁻¹))
  have la : ContDiffAt ℝ ∞ Complex.log (a z) :=
    (Complex.contDiffAt_log (n := ∞) (by simp [a])).restrict_scalars ℝ
  let l := fun y ↦ (Complex.log (a y)).im + Complex.arg (z : ℂ)
  refine ⟨l, ?_, fun y ↦ ?_⟩
  · have t := (contMDiffAt_iff_contDiffAt.mpr la).comp z (ca z)
    exact (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z t).add contMDiffAt_const
  · simp only [l, a, Complex.log_im, Circle.exp_add, Circle.exp_arg]
    group

open Real in
lemma centralTranslation {M : Type} [TopologicalSpace M] {p : E n → M}
    (h : Deck p) (v : E n)
    (well : ∀ x y, p x = p y → ∀ t : ℝ, p (x + t • v) = p (y + t • v))
    (period : ∀ (x : E n) (m : ℤ), p (x + (m:ℝ) • v) = p x)
    (moves : ∃ (x : E n) (t : ℝ), p (x + t • v) ≠ p x) :
    letI := h.cs; letI := h.mani; ¬ HasOnlyTrivialCircleAction n M := by
  let := h.cs
  let := h.mani
  change ¬ HasOnlyTrivialCircleAction n M
  intro H
  let q := Function.surjInv h.sur
  have pq : ∀ x, p (q x) = x := Function.surjInv_eq h.sur
  let A := fun z : Circle × M ↦ p (q z.2 + (Complex.arg (z.1 : ℂ) / (2 * π)) • v)
  have ae (z : Circle) (t : ℝ) (ht : Circle.exp t = z) (x : E n) :
      A (z,p x) = p (x + (t/(2*π)) • v) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp ((Circle.exp_arg z).trans ht.symm)
    change p (q (p x) + (Complex.arg (z : ℂ) / (2 * π)) • v) = _
    rw [well _ _ (pq (p x)),hm,add_div,mul_div_cancel_right₀ _ (by positivity),
      add_smul,← add_assoc,period]
  have smooth : ContMDiff ((𝓡 1).prod (𝓡 n)) (𝓡 n) ∞ A := by
    rintro ⟨z,y⟩
    obtain ⟨l,hl,hle⟩ := argument z
    obtain ⟨e,hey,he⟩ := h.chart y
    have hm : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.subset_maximalAtlas he
    have ce := contMDiffAt_of_mem_maximalAtlas hm hey
    have c1 : ContMDiffAt ((𝓡 1).prod (𝓡 n)) 𝓘(ℝ,ℝ) ∞ (fun w ↦ l w.1 / (2*π)) (z,y) :=
      (contDiff_id.div_const (2*π)).contMDiff.contMDiffAt.comp (z,y) (hl.comp (z,y) contMDiffAt_fst)
    have c2 : ContMDiffAt ((𝓡 1).prod (𝓡 n)) (𝓡 n) ∞ (fun w ↦ e w.2) (z,y) :=
      ce.comp (z,y) contMDiffAt_snd
    apply (h.smooth.contMDiffAt.comp (z,y)
      (c2.add (c1.smul (contMDiffAt_const (c := v))))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (e.open_source.mem_nhds hey)] with w hw
    have eq := ae w.1 (l w.1) (hle w.1) (e w.2)
    rw [show p (e w.2) = w.2 by simpa only [he] using e.left_inv hw] at eq
    exact eq
  have iden (x) : A (1,x) = x := by
    obtain ⟨x,rfl⟩ := h.sur x
    simpa using ae 1 0 Circle.exp_zero x
  have law (z w : Circle) (x : M) : A (z*w,x) = A (z,A (w,x)) := by
    obtain ⟨x,rfl⟩ := h.sur x
    obtain ⟨s,rfl⟩ := Circle.exp_surjective z
    obtain ⟨t,rfl⟩ := Circle.exp_surjective w
    rw [ae _ _ (Circle.exp_add s t), ae _ t rfl, ae _ s rfl,add_div,add_smul,add_assoc,add_comm ((s / (2*π)) • v)]
  obtain ⟨x,t,ht⟩ := moves
  have eq := H A smooth iden law (Circle.exp (t*(2*π))) (p x)
  rw [ae _ _ rfl, mul_div_cancel_right₀ _ (by positivity)] at eq
  exact ht eq


lemma disproof_of_inflexible_cover {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] {p : E n → M} (h : Deck p) (v : E n) (hv : v ≠ 0)
    (well : ∀ x y, p x = p y → ∀ t : ℝ, p (x + t • v) = p (y + t • v))
    (period : ∀ (x : E n) (m : ℤ), p (x + (m:ℝ) • v) = p x)
    (hi : letI := h.cs; letI := h.mani; IsInflexible n M h.orient) :
    ¬ (type_of% @OMA.S_mo_250386.main) := by
  let := h.cs
  let := h.mani
  let : SecondCountableTopology M := (h.cov.isQuotientMap h.sur).secondCountableTopology h.cov.isOpenMap
  let : PathConnectedSpace M := h.sur.pathConnectedSpace h.cov.continuous
  intro main
  have hc := onlyFirst.mp main n M h.orient hi
  refine centralTranslation h v well period ?_ hc
  obtain ⟨U,ho,hU,hin⟩ := h.cov.isLocalHomeomorph.isLocallyInjective 0
  have H : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have mem : ∀ᶠ t : ℝ in 𝓝[>] 0, t • v ∈ U :=
    (H.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      (ho.mem_nhds (by simpa using hU))
  obtain ⟨t,ht,ht'⟩ := (mem.and self_mem_nhdsWithin).exists
  refine ⟨0,t,?_⟩
  rw [zero_add]
  exact fun he ↦ smul_ne_zero (ne_of_gt (show (0:ℝ) < t from ht')) hv (hin ht hU he)

end Counter


namespace Counter
namespace Favre

lemma basis_apply (i j : Fin 7) : B 7 i j = if i = j then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 7) ℝ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply, eq_comm]

/-! ## 1. Favre's 7-Dimensional Characteristically Nilpotent Lie Algebra -/

def br (x y : E 7) : E 7 := WithLp.toLp 2 fun i : Fin 7 ↦
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 1 - x 1 * y 0
  | 3 => x 0 * y 2 - x 2 * y 0
  | 4 => x 0 * y 3 - x 3 * y 0
  | 5 => x 0 * y 4 - x 4 * y 0 + x 1 * y 2 - x 2 * y 1
  | 6 => x 0 * y 5 - x 5 * y 0 + x 1 * y 3 - x 3 * y 1 + x 1 * y 4 - x 4 * y 1
          - (x 2 * y 3 - x 3 * y 2)
  | _ => 0

@[simp] lemma br_0 (x y : E 7) : br x y 0 = 0 := rfl
@[simp] lemma br_1 (x y : E 7) : br x y 1 = 0 := rfl
@[simp] lemma br_2 (x y : E 7) : br x y 2 = x 0 * y 1 - x 1 * y 0 := rfl
@[simp] lemma br_3 (x y : E 7) : br x y 3 = x 0 * y 2 - x 2 * y 0 := rfl
@[simp] lemma br_4 (x y : E 7) : br x y 4 = x 0 * y 3 - x 3 * y 0 := rfl
@[simp] lemma br_5 (x y : E 7) :
    br x y 5 = x 0 * y 4 - x 4 * y 0 + x 1 * y 2 - x 2 * y 1 := rfl
@[simp] lemma br_6 (x y : E 7) :
    br x y 6 = x 0 * y 5 - x 5 * y 0 + x 1 * y 3 - x 3 * y 1 + x 1 * y 4 - x 4 * y 1
      - (x 2 * y 3 - x 3 * y 2) := rfl

lemma br_add_left (x y z : E 7) : br (x + y) z = br x z + br y z := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_add_right (x y z : E 7) : br x (y + z) = br x y + br x z := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_smul_left (c : ℝ) (x y : E 7) : br (c • x) y = c • br x y := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_smul_right (c : ℝ) (x y : E 7) : br x (c • y) = c • br x y := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_zero_left (y : E 7) : br 0 y = 0 := by
  ext i; fin_cases i <;> simp [br]

lemma br_zero_right (x : E 7) : br x 0 = 0 := by
  ext i; fin_cases i <;> simp [br]

lemma br_neg_left (x y : E 7) : br (-x) y = -br x y := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_neg_right (x y : E 7) : br x (-y) = -br x y := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_self (x : E 7) : br x x = 0 := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_skew (x y : E 7) : br y x = -br x y := by
  ext i; fin_cases i <;> simp [br] <;> ring

lemma br_central_6 (x : E 7) (c : ℝ) : br x (c • B 7 6) = 0 := by
  ext i; fin_cases i <;> simp [br, basis_apply]

lemma br_central_6_left (x : E 7) (c : ℝ) : br (c • B 7 6) x = 0 := by
  rw [br_skew, br_central_6, neg_zero]

lemma br_coord_indep {i : Fin 7} {x₁ x₂ y₁ y₂ : E 7}
    (hx : ∀ j : Fin 7, j < i → x₁ j = x₂ j)
    (hy : ∀ j : Fin 7, j < i → y₁ j = y₂ j) :
    br x₁ y₁ i = br x₂ y₂ i := by
  fin_cases i
  · rfl
  · rfl
  · change x₁ 0 * y₁ 1 - x₁ 1 * y₁ 0 = x₂ 0 * y₂ 1 - x₂ 1 * y₂ 0
    rw [hx 0 (by decide), hx 1 (by decide), hy 0 (by decide), hy 1 (by decide)]
  · change x₁ 0 * y₁ 2 - x₁ 2 * y₁ 0 = x₂ 0 * y₂ 2 - x₂ 2 * y₂ 0
    rw [hx 0 (by decide), hx 2 (by decide), hy 0 (by decide), hy 2 (by decide)]
  · change x₁ 0 * y₁ 3 - x₁ 3 * y₁ 0 = x₂ 0 * y₂ 3 - x₂ 3 * y₂ 0
    rw [hx 0 (by decide), hx 3 (by decide), hy 0 (by decide), hy 3 (by decide)]
  · change x₁ 0 * y₁ 4 - x₁ 4 * y₁ 0 + x₁ 1 * y₁ 2 - x₁ 2 * y₁ 1 =
      x₂ 0 * y₂ 4 - x₂ 4 * y₂ 0 + x₂ 1 * y₂ 2 - x₂ 2 * y₂ 1
    rw [hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 4 (by decide),
      hy 0 (by decide), hy 1 (by decide), hy 2 (by decide), hy 4 (by decide)]
  · change x₁ 0 * y₁ 5 - x₁ 5 * y₁ 0 + x₁ 1 * y₁ 3 - x₁ 3 * y₁ 1 + x₁ 1 * y₁ 4 - x₁ 4 * y₁ 1
      - (x₁ 2 * y₁ 3 - x₁ 3 * y₁ 2) =
      x₂ 0 * y₂ 5 - x₂ 5 * y₂ 0 + x₂ 1 * y₂ 3 - x₂ 3 * y₂ 1 + x₂ 1 * y₂ 4 - x₂ 4 * y₂ 1
      - (x₂ 2 * y₂ 3 - x₂ 3 * y₂ 2)
    rw [hx 0 (by decide), hx 1 (by decide), hx 2 (by decide), hx 3 (by decide),
      hx 4 (by decide), hx 5 (by decide), hy 0 (by decide), hy 1 (by decide), hy 2 (by decide),
      hy 3 (by decide), hy 4 (by decide), hy 5 (by decide)]

lemma contDiff_br : ContDiff ℝ ∞ (fun p : E 7 × E 7 ↦ br p.1 p.2) := by
  apply contDiff_euclidean.mpr
  intro i
  have h1 (j : Fin 7) : ContDiff ℝ ∞ (fun p : E 7 × E 7 ↦ p.1 j) :=
    (EuclideanSpace.proj j : E 7 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have h2 (j : Fin 7) : ContDiff ℝ ∞ (fun p : E 7 × E 7 ↦ p.2 j) :=
    (EuclideanSpace.proj j : E 7 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ∞ fun p : E 7 × E 7 ↦ p.1 0 * p.2 1 - p.1 1 * p.2 0
    exact ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
  · change ContDiff ℝ ∞ fun p : E 7 × E 7 ↦ p.1 0 * p.2 2 - p.1 2 * p.2 0
    exact ((h1 0).mul (h2 2)).sub ((h1 2).mul (h2 0))
  · change ContDiff ℝ ∞ fun p : E 7 × E 7 ↦ p.1 0 * p.2 3 - p.1 3 * p.2 0
    exact ((h1 0).mul (h2 3)).sub ((h1 3).mul (h2 0))
  · change ContDiff ℝ ∞ fun p : E 7 × E 7 ↦
      p.1 0 * p.2 4 - p.1 4 * p.2 0 + p.1 1 * p.2 2 - p.1 2 * p.2 1
    exact (((h1 0).mul (h2 4)).sub ((h1 4).mul (h2 0))).add ((h1 1).mul (h2 2)) |>.sub ((h1 2).mul (h2 1))
  · change ContDiff ℝ ∞ fun p : E 7 × E 7 ↦
      p.1 0 * p.2 5 - p.1 5 * p.2 0 + p.1 1 * p.2 3 - p.1 3 * p.2 1 + p.1 1 * p.2 4 - p.1 4 * p.2 1
      - (p.1 2 * p.2 3 - p.1 3 * p.2 2)
    exact ((((((h1 0).mul (h2 5)).sub ((h1 5).mul (h2 0))).add ((h1 1).mul (h2 3))).sub
      ((h1 3).mul (h2 1))).add ((h1 1).mul (h2 4))).sub ((h1 4).mul (h2 1))
      |>.sub (((h1 2).mul (h2 3)).sub ((h1 3).mul (h2 2)))

/-! ### Filtration `W k` -/

def InW (k : ℕ) (x : E 7) : Prop :=
  match k with
  | 0 => True
  | 1 => True
  | m => ∀ i : Fin 7, i.val < m → x i = 0

lemma inW_mono {k l : ℕ} (h : k ≤ l) {x : E 7} (hx : InW l x) : InW k x := by
  cases k with
  | zero => trivial
  | succ k' =>
    cases k' with
    | zero => trivial
    | succ k'' =>
      cases l with
      | zero => omega
      | succ l' =>
        cases l' with
        | zero => omega
        | succ l'' =>
          intro i hi
          exact hx i (by omega)

lemma inW_zero (k : ℕ) : InW k 0 := by
  cases k with
  | zero => trivial
  | succ k' => cases k' with | zero => trivial | succ _ => intro i _; rfl

lemma inW_add {k : ℕ} {x y : E 7} (hx : InW k x) (hy : InW k y) : InW k (x + y) := by
  cases k with
  | zero => trivial
  | succ k' => cases k' with
    | zero => trivial
    | succ k'' => intro i hi; simp [hx i hi, hy i hi]

lemma inW_smul {k : ℕ} (c : ℝ) {x : E 7} (hx : InW k x) : InW k (c • x) := by
  cases k with
  | zero => trivial
  | succ k' => cases k' with
    | zero => trivial
    | succ k'' => intro i hi; simp [hx i hi]

lemma inW_seven {x : E 7} (hx : InW 7 x) : x = 0 := by
  ext i; exact hx i i.isLt

lemma br_inW {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x y : E 7}
    (hx : InW a x) (hy : InW b y) : InW (a + b) (br x y) := by
  have hab : 2 ≤ a + b := by omega
  suffices h : ∀ i : Fin 7, i.val < a + b → br x y i = 0 by
    rcases Nat.exists_eq_add_of_le hab with ⟨m, hm⟩
    rw [show a + b = (m + 1) + 1 by omega] at h ⊢
    exact h
  have hx0 : ∀ i : Fin 7, 2 ≤ a → i.val < a → x i = 0 := by
    intro i ha2 hi
    rcases Nat.exists_eq_add_of_le ha2 with ⟨m, hm⟩
    rw [show a = (m + 1) + 1 by omega] at hx hi
    exact hx i hi
  have hy0 : ∀ i : Fin 7, 2 ≤ b → i.val < b → y i = 0 := by
    intro i hb2 hi
    rcases Nat.exists_eq_add_of_le hb2 with ⟨m, hm⟩
    rw [show b = (m + 1) + 1 by omega] at hy hi
    exact hy i hi
  intro i hi
  fin_cases i
  · rfl
  · rfl
  · change x 0 * y 1 - x 1 * y 0 = 0
    change (2 : ℕ) < a + b at hi
    by_cases ha2 : 2 ≤ a
    · rw [hx0 0 ha2 (by omega), hx0 1 ha2 (by omega)]; ring
    · have hb2 : 2 ≤ b := by omega
      rw [hy0 0 hb2 (by omega), hy0 1 hb2 (by omega)]; ring
  · change x 0 * y 2 - x 2 * y 0 = 0
    change (3 : ℕ) < a + b at hi
    by_cases ha3 : 3 ≤ a
    · rw [hx0 0 (by omega) (by omega), hx0 2 (by omega) (by omega)]; ring
    · by_cases ha2 : 2 ≤ a
      · have hb2 : 2 ≤ b := by omega
        rw [hx0 0 ha2 (by omega), hy0 0 hb2 (by omega)]; ring
      · have hb3 : 3 ≤ b := by omega
        rw [hy0 0 (by omega) (by omega), hy0 2 (by omega) (by omega)]; ring
  · change x 0 * y 3 - x 3 * y 0 = 0
    change (4 : ℕ) < a + b at hi
    by_cases ha4 : 4 ≤ a
    · rw [hx0 0 (by omega) (by omega), hx0 3 (by omega) (by omega)]; ring
    · by_cases ha2 : 2 ≤ a
      · have hb2 : 2 ≤ b := by omega
        rw [hx0 0 ha2 (by omega), hy0 0 hb2 (by omega)]; ring
      · have hb4 : 4 ≤ b := by omega
        rw [hy0 0 (by omega) (by omega), hy0 3 (by omega) (by omega)]; ring
  · change x 0 * y 4 - x 4 * y 0 + x 1 * y 2 - x 2 * y 1 = 0
    change (5 : ℕ) < a + b at hi
    by_cases ha5 : 5 ≤ a
    · rw [hx0 0 (by omega) (by omega), hx0 1 (by omega) (by omega),
        hx0 2 (by omega) (by omega), hx0 4 (by omega) (by omega)]; ring
    · by_cases ha3 : 3 ≤ a
      · have hb2 : 2 ≤ b := by omega
        rw [hx0 0 (by omega) (by omega), hx0 1 (by omega) (by omega),
          hx0 2 (by omega) (by omega), hy0 0 hb2 (by omega), hy0 1 hb2 (by omega)]; ring
      · by_cases ha2 : 2 ≤ a
        · have hb3 : 3 ≤ b := by omega
          rw [hx0 0 ha2 (by omega), hx0 1 ha2 (by omega), hy0 0 (by omega) (by omega),
            hy0 1 (by omega) (by omega), hy0 2 (by omega) (by omega)]; ring
        · have hb5 : 5 ≤ b := by omega
          rw [hy0 0 (by omega) (by omega), hy0 1 (by omega) (by omega),
            hy0 2 (by omega) (by omega), hy0 4 (by omega) (by omega)]; ring
  · change x 0 * y 5 - x 5 * y 0 + x 1 * y 3 - x 3 * y 1 + x 1 * y 4 - x 4 * y 1
      - (x 2 * y 3 - x 3 * y 2) = 0
    change (6 : ℕ) < a + b at hi
    by_cases ha6 : 6 ≤ a
    · rw [hx0 0 (by omega) (by omega), hx0 1 (by omega) (by omega),
        hx0 2 (by omega) (by omega), hx0 3 (by omega) (by omega),
        hx0 4 (by omega) (by omega), hx0 5 (by omega) (by omega)]; ring
    · by_cases ha4 : 4 ≤ a
      · have hb2 : 2 ≤ b := by omega
        rw [hx0 0 (by omega) (by omega), hx0 1 (by omega) (by omega),
          hx0 2 (by omega) (by omega), hx0 3 (by omega) (by omega),
          hy0 0 hb2 (by omega), hy0 1 hb2 (by omega)]; ring
      · by_cases ha3 : 3 ≤ a
        · have hb4 : 4 ≤ b := by omega
          rw [hx0 0 (by omega) (by omega), hx0 1 (by omega) (by omega),
            hx0 2 (by omega) (by omega), hy0 0 (by omega) (by omega),
            hy0 1 (by omega) (by omega), hy0 2 (by omega) (by omega),
            hy0 3 (by omega) (by omega)]; ring
        · by_cases ha2 : 2 ≤ a
          · have hb4 : 4 ≤ b := by omega
            rw [hx0 0 ha2 (by omega), hx0 1 ha2 (by omega), hy0 0 (by omega) (by omega),
              hy0 1 (by omega) (by omega), hy0 2 (by omega) (by omega),
              hy0 3 (by omega) (by omega)]; ring
          · have hb6 : 6 ≤ b := by omega
            rw [hy0 0 (by omega) (by omega), hy0 1 (by omega) (by omega),
              hy0 2 (by omega) (by omega), hy0 3 (by omega) (by omega),
              hy0 4 (by omega) (by omega), hy0 5 (by omega) (by omega)]; ring

/-! ### Automorphism Determinant Theorem (`L.det = 0 ∨ L.det = 1`) -/

lemma br_basis_01 : br (B 7 0) (B 7 1) = B 7 2 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_02 : br (B 7 0) (B 7 2) = B 7 3 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_03 : br (B 7 0) (B 7 3) = B 7 4 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_04 : br (B 7 0) (B 7 4) = B 7 5 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_05 : br (B 7 0) (B 7 5) = B 7 6 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_12 : br (B 7 1) (B 7 2) = B 7 5 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_14 : br (B 7 1) (B 7 4) = B 7 6 := by
  ext i; fin_cases i <;> simp [br, basis_apply]
lemma br_basis_ge1_5 (j : Fin 7) (hj : 1 ≤ j.val) : br (B 7 j) (B 7 5) = 0 := by
  fin_cases j
  · exfalso; simp at hj
  all_goals (ext i; fin_cases i <;> simp [br, basis_apply])

set_option maxHeartbeats 800000 in
lemma aut_det (L : E 7 →ₗ[ℝ] E 7) (hL : ∀ x y, L (br x y) = br (L x) (L y)) :
    L.det = 0 ∨ L.det = 1 := by
  by_cases hdet : L.det = 0
  · exact Or.inl hdet
  right
  have hinj : Function.Injective L := (L.equivOfDetNeZero hdet).injective
  have h2 : ∀ j : Fin 7, 2 ≤ j.val → InW 2 (L (B 7 j)) := by
    intro j hj
    have hbr : ∃ k : Fin 7, br (B 7 0) (B 7 k) = B 7 j := by
      fin_cases j
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exact ⟨1, br_basis_01⟩
      · exact ⟨2, br_basis_02⟩
      · exact ⟨3, br_basis_03⟩
      · exact ⟨4, br_basis_04⟩
      · exact ⟨5, br_basis_05⟩
    rcases hbr with ⟨k, hk⟩
    rw [← hk, hL]
    exact br_inW (a := 1) (b := 1) le_rfl le_rfl trivial trivial
  have h3 : ∀ j : Fin 7, 3 ≤ j.val → InW 3 (L (B 7 j)) := by
    intro j hj
    have hbr : ∃ k : Fin 7, 2 ≤ k.val ∧ br (B 7 0) (B 7 k) = B 7 j := by
      fin_cases j
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exact ⟨2, by decide, br_basis_02⟩
      · exact ⟨3, by decide, br_basis_03⟩
      · exact ⟨4, by decide, br_basis_04⟩
      · exact ⟨5, by decide, br_basis_05⟩
    rcases hbr with ⟨k, hk2, hk⟩
    rw [← hk, hL]
    exact br_inW (a := 1) (b := 2) le_rfl (by omega) trivial (h2 k hk2)
  have h4 : ∀ j : Fin 7, 4 ≤ j.val → InW 4 (L (B 7 j)) := by
    intro j hj
    have hbr : ∃ k : Fin 7, 3 ≤ k.val ∧ br (B 7 0) (B 7 k) = B 7 j := by
      fin_cases j
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exact ⟨3, by decide, br_basis_03⟩
      · exact ⟨4, by decide, br_basis_04⟩
      · exact ⟨5, by decide, br_basis_05⟩
    rcases hbr with ⟨k, hk3, hk⟩
    rw [← hk, hL]
    exact br_inW (a := 1) (b := 3) le_rfl (by omega) trivial (h3 k hk3)
  have h5 : ∀ j : Fin 7, 5 ≤ j.val → InW 5 (L (B 7 j)) := by
    intro j hj
    have hbr : ∃ k : Fin 7, 4 ≤ k.val ∧ br (B 7 0) (B 7 k) = B 7 j := by
      fin_cases j
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exfalso; simp at hj
      · exact ⟨4, by decide, br_basis_04⟩
      · exact ⟨5, by decide, br_basis_05⟩
    rcases hbr with ⟨k, hk4, hk⟩
    rw [← hk, hL]
    exact br_inW (a := 1) (b := 4) le_rfl (by omega) trivial (h4 k hk4)
  have h6 : InW 6 (L (B 7 6)) := by
    rw [← br_basis_05, hL]
    exact br_inW (a := 1) (b := 5) le_rfl (by omega) trivial (h5 5 (by decide))
  have h55 : L (B 7 5) 5 ≠ 0 := by
    intro hz
    set c5 := L (B 7 5) 6
    set c6 := L (B 7 6) 6
    have hL5 : L (B 7 5) = c5 • B 7 6 := by
      ext i; fin_cases i
      · change L (B 7 5) 0 = c5 * B 7 6 0
        rw [h5 5 (by decide) 0 (by decide), basis_apply]; simp
      · change L (B 7 5) 1 = c5 * B 7 6 1
        rw [h5 5 (by decide) 1 (by decide), basis_apply]; simp
      · change L (B 7 5) 2 = c5 * B 7 6 2
        rw [h5 5 (by decide) 2 (by decide), basis_apply]; simp
      · change L (B 7 5) 3 = c5 * B 7 6 3
        rw [h5 5 (by decide) 3 (by decide), basis_apply]; simp
      · change L (B 7 5) 4 = c5 * B 7 6 4
        rw [h5 5 (by decide) 4 (by decide), basis_apply]; simp
      · change L (B 7 5) 5 = c5 * B 7 6 5
        rw [hz, basis_apply]; simp
      · change c5 = c5 * B 7 6 6
        rw [basis_apply]; simp
    have hL6 : L (B 7 6) = c6 • B 7 6 := by
      ext i; fin_cases i
      · change L (B 7 6) 0 = c6 * B 7 6 0
        rw [h6 0 (by decide), basis_apply]; simp
      · change L (B 7 6) 1 = c6 * B 7 6 1
        rw [h6 1 (by decide), basis_apply]; simp
      · change L (B 7 6) 2 = c6 * B 7 6 2
        rw [h6 2 (by decide), basis_apply]; simp
      · change L (B 7 6) 3 = c6 * B 7 6 3
        rw [h6 3 (by decide), basis_apply]; simp
      · change L (B 7 6) 4 = c6 * B 7 6 4
        rw [h6 4 (by decide), basis_apply]; simp
      · change L (B 7 6) 5 = c6 * B 7 6 5
        rw [h6 5 (by decide), basis_apply]; simp
      · change c6 = c6 * B 7 6 6
        rw [basis_apply]; simp
    have hdep : L (c6 • B 7 5) = L (c5 • B 7 6) := by
      rw [map_smul, map_smul, hL5, hL6, smul_smul, smul_smul, mul_comm]
    have heq := hinj hdep
    have h5eq : c6 * B 7 5 5 = c5 * B 7 6 5 := congrArg (fun v : E 7 ↦ v 5) heq
    have h66 : c6 = 0 := by
      rw [basis_apply, basis_apply] at h5eq
      simp only [↓reduceIte, mul_one, show (6 : Fin 7) ≠ 5 by decide, mul_zero] at h5eq
      exact h5eq
    rw [h66, zero_smul] at hL6
    have hb6 : B 7 6 = 0 := hinj (by rw [hL6, map_zero])
    have h1 : B 7 6 6 = 0 := congrArg (fun v : E 7 ↦ v 6) hb6
    rw [basis_apply] at h1; norm_num at h1
  have h1 : ∀ j : Fin 7, 1 ≤ j.val → L (B 7 j) 0 = 0 := by
    intro j hj
    have hz : br (L (B 7 j)) (L (B 7 5)) 6 = 0 := by
      rw [← hL, br_basis_ge1_5 j hj, map_zero]; rfl
    simp only [br_6, h5 5 (by decide) 0 (by decide), h5 5 (by decide) 1 (by decide),
      h5 5 (by decide) 2 (by decide), h5 5 (by decide) 3 (by decide),
      h5 5 (by decide) 4 (by decide)] at hz
    have hmul : L (B 7 j) 0 * L (B 7 5) 5 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right h55
  let A := LinearMap.toMatrix (B 7) (B 7) L
  have hA (i j : Fin 7) : A i j = L (B 7 j) i := by
    simp [A, LinearMap.toMatrix_apply, B, EuclideanSpace.basisFun_repr]
  have hlow : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    rw [hA]
    fin_cases j
    · exfalso; exact not_lt_of_ge (Nat.zero_le _) hij'
    · have hi0 : i = 0 := by
        have hlt : i.val < 1 := hij'
        exact Fin.ext (by omega)
      subst hi0; exact h1 1 (by decide)
    · exact h2 2 (by decide) i hij'
    · exact h3 3 (by decide) i hij'
    · exact h4 4 (by decide) i hij'
    · exact h5 5 (by decide) i hij'
    · exact h6 i hij'
  have hdetA : L.det = ∏ i : Fin 7, L (B 7 i) i := by
    rw [← LinearMap.det_toMatrix (B 7), show LinearMap.toMatrix (B 7) (B 7) L = A from rfl,
      Matrix.det_of_isLowerTriangular A hlow]
    simp [hA]
  let a : Fin 7 → ℝ := fun i ↦ L (B 7 i) i
  have hanz : ∀ i : Fin 7, a i ≠ 0 := by
    intro i hi
    apply hdet
    rw [hdetA]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have hupper : ∀ i j : Fin 7, i < j → L (B 7 j) i = 0 := by
    intro i j hij
    rw [← hA]
    exact hlow (OrderDual.toDual_lt_toDual.mpr hij)
  have e2 : a 2 = a 0 * a 1 := by
    have h := congrArg (fun v : E 7 ↦ v 2) (by rw [← br_basis_01, hL] : L (B 7 2) = br (L (B 7 0)) (L (B 7 1)))
    dsimp only [a]; rw [br_2, hupper 0 1 (by decide)] at h; linarith
  have e3 : a 3 = a 0 * a 2 := by
    have h := congrArg (fun v : E 7 ↦ v 3) (by rw [← br_basis_02, hL] : L (B 7 3) = br (L (B 7 0)) (L (B 7 2)))
    dsimp only [a]; rw [br_3, hupper 0 2 (by decide)] at h; linarith
  have e4 : a 4 = a 0 * a 3 := by
    have h := congrArg (fun v : E 7 ↦ v 4) (by rw [← br_basis_03, hL] : L (B 7 4) = br (L (B 7 0)) (L (B 7 3)))
    dsimp only [a]; rw [br_4, hupper 0 3 (by decide)] at h; linarith
  have e5 : a 5 = a 0 * a 4 := by
    have h := congrArg (fun v : E 7 ↦ v 5) (by rw [← br_basis_04, hL] : L (B 7 5) = br (L (B 7 0)) (L (B 7 4)))
    dsimp only [a]; rw [br_5, hupper 0 4 (by decide), hupper 1 4 (by decide), hupper 2 4 (by decide)] at h; linarith
  have e6 : a 6 = a 0 * a 5 := by
    have h := congrArg (fun v : E 7 ↦ v 6) (by rw [← br_basis_05, hL] : L (B 7 6) = br (L (B 7 0)) (L (B 7 5)))
    dsimp only [a]; rw [br_6, hupper 0 5 (by decide), hupper 1 5 (by decide), hupper 2 5 (by decide),
      hupper 3 5 (by decide), hupper 4 5 (by decide)] at h; linarith
  have e12 : a 5 = a 1 * a 2 := by
    have h := congrArg (fun v : E 7 ↦ v 5) (by rw [← br_basis_12, hL] : L (B 7 5) = br (L (B 7 1)) (L (B 7 2)))
    dsimp only [a]; rw [br_5, hupper 0 1 (by decide), hupper 0 2 (by decide), hupper 1 2 (by decide)] at h; linarith
  have e14 : a 6 = a 1 * a 4 := by
    have h := congrArg (fun v : E 7 ↦ v 6) (by rw [← br_basis_14, hL] : L (B 7 6) = br (L (B 7 1)) (L (B 7 4)))
    dsimp only [a]; rw [br_6, hupper 0 1 (by decide), hupper 0 4 (by decide), hupper 1 4 (by decide),
      hupper 2 4 (by decide), hupper 3 4 (by decide)] at h; linarith
  have ha1_sq : a 1 = a 0 ^ 2 := by
    have h : (a 1 - a 0 ^ 2) * a 4 = 0 := by linear_combination e14.symm + e6 + a 0 * e5
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hanz 4))
  have ha1_cube : a 1 = a 0 ^ 3 := by
    have h : (a 1 - a 0 ^ 3) * (a 0 * a 1) = 0 := by
      linear_combination e12.symm + e5 + a 0 * e4 + a 0 ^ 2 * e3 + (a 0 ^ 3 - a 1) * e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (mul_ne_zero (hanz 0) (hanz 1)))
  have ha0 : a 0 = 1 := by
    have h : (a 0 - 1) * a 0 ^ 2 = 0 := by linear_combination ha1_cube.symm + ha1_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (hanz 0)))
  have ha1 : a 1 = 1 := by rw [ha1_sq, ha0]; norm_num
  have ha2 : a 2 = 1 := by rw [e2, ha0, ha1]; norm_num
  have ha3 : a 3 = 1 := by rw [e3, ha0, ha2]; norm_num
  have ha4 : a 4 = 1 := by rw [e4, ha0, ha3]; norm_num
  have ha5 : a 5 = 1 := by rw [e5, ha0, ha4]; norm_num
  have ha6 : a 6 = 1 := by rw [e6, ha0, ha5]; norm_num
  rw [hdetA, Fin.prod_univ_seven]
  change a 0 * a 1 * a 2 * a 3 * a 4 * a 5 * a 6 = 1
  rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6]
  norm_num

/-! ## 2. Exact BCH Group Law & Faithful 8×8 Matrix Embedding -/

def bchRaw (x y : E 7) : E 7 :=
  let b1 := br x y
  let bx := br x b1
  let by_ := br y b1
  let bxx := br x bx
  let byx := br y bx
  let byy := br y by_
  let bxxx := br x bxx
  let byxx := br y bxx
  let bxyx := br x byx
  let byyx := br y byx
  let bxyy := br x byy
  let byyy := br y byy
  x + y
    + (1 / 2 : ℝ) • b1
    + (1 / 12 : ℝ) • bx
    - (1 / 12 : ℝ) • by_
    - (1 / 24 : ℝ) • byx
    - (1 / 720 : ℝ) • bxxx
    + (1 / 360 : ℝ) • byxx
    - (1 / 120 : ℝ) • bxyx
    + (1 / 120 : ℝ) • byyx
    - (1 / 360 : ℝ) • bxyy
    + (1 / 720 : ℝ) • byyy
    + (1 / 1440 : ℝ) • br y bxxx
    + (1 / 360 : ℝ) • br y byxx
    + (1 / 1440 : ℝ) • br y byyx

def bch (x y : E 7) : E 7 :=
  Classical.choose (⟨bchRaw x y, rfl⟩ : ∃ z : E 7, z = bchRaw x y)

lemma bch_eq_raw (x y : E 7) : bch x y = bchRaw x y :=
  Classical.choose_spec (⟨bchRaw x y, rfl⟩ : ∃ z : E 7, z = bchRaw x y)

lemma bch_zero_left (y : E 7) : bch 0 y = y := by
  rw [bch_eq_raw]
  simp only [bchRaw, br_zero_left, br_zero_right, smul_zero, zero_add, add_zero, sub_zero]

lemma bch_zero_right (x : E 7) : bch x 0 = x := by
  rw [bch_eq_raw]
  simp only [bchRaw, br_zero_right, smul_zero, add_zero, sub_zero]

lemma bch_smul_self (a b : ℝ) (x : E 7) : bch (a • x) (b • x) = (a + b) • x := by
  rw [bch_eq_raw]
  have h : br (a • x) (b • x) = 0 := by rw [br_smul_left, br_smul_right, br_self, smul_zero, smul_zero]
  simp only [bchRaw, h, br_zero_right, smul_zero, add_zero, sub_zero, add_smul]

lemma bch_neg_self (x : E 7) : bch (-x) x = 0 := by
  simpa using bch_smul_self (-1) 1 x

lemma bch_self_neg (x : E 7) : bch x (-x) = 0 := by
  simpa using bch_smul_self 1 (-1) x

lemma bch_central_6_right (x : E 7) (c : ℝ) : bch x (c • B 7 6) = x + c • B 7 6 := by
  rw [bch_eq_raw]
  simp only [bchRaw, br_central_6, br_zero_right, smul_zero, add_zero, sub_zero]

lemma bch_central_6_left (x : E 7) (c : ℝ) : bch (c • B 7 6) x = c • B 7 6 + x := by
  rw [bch_eq_raw]
  simp only [bchRaw, br_central_6_left, br_zero_right, smul_zero, add_zero, sub_zero]

lemma map_bch (L : E 7 →ₗ[ℝ] E 7) (hL : ∀ x y, L (br x y) = br (L x) (L y)) (x y : E 7) :
    L (bch x y) = bch (L x) (L y) := by
  rw [bch_eq_raw, bch_eq_raw]
  simp only [bchRaw, map_add, map_sub, map_smul, hL]

lemma contDiff_bch : ContDiff ℝ ∞ (fun p : E 7 × E 7 ↦ bch p.1 p.2) := by
  have hfn : (fun p : E 7 × E 7 ↦ bch p.1 p.2) = fun p ↦ bchRaw p.1 p.2 := funext fun p ↦ bch_eq_raw p.1 p.2
  rw [hfn]
  have hb {f g : E 7 × E 7 → E 7} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p ↦ br (f p) (g p)) := contDiff_br.comp (hf.prodMk hg)
  have h1 : ContDiff ℝ ∞ (Prod.fst : E 7 × E 7 → E 7) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (Prod.snd : E 7 × E 7 → E 7) := contDiff_snd
  have hb1 := hb h1 h2
  have hbx := hb h1 hb1
  have hby := hb h2 hb1
  have hbxx := hb h1 hbx
  have hbyx := hb h2 hbx
  have hbyy := hb h2 hby
  have hbxxx := hb h1 hbxx
  have hbyxx := hb h2 hbxx
  have hbxyx := hb h1 hbyx
  have hbyyx := hb h2 hbyx
  have hbxyy := hb h1 hbyy
  have hbyyy := hb h2 hbyy
  unfold bchRaw
  exact (((((((((((((h1.add h2).add (hb1.const_smul _)).add (hbx.const_smul _)).sub
    (hby.const_smul _)).sub (hbyx.const_smul _)).sub (hbxxx.const_smul _)).add
    (hbyxx.const_smul _)).sub (hbxyx.const_smul _)).add (hbyyx.const_smul _)).sub
    (hbxyy.const_smul _)).add (hbyyy.const_smul _)).add ((hb h2 hbxxx).const_smul _)).add
    ((hb h2 hbyxx).const_smul _)).add ((hb h2 hbyyx).const_smul _)

lemma bch_coord_indep {i : Fin 7} {x₁ x₂ y₁ y₂ : E 7}
    (hx : ∀ j : Fin 7, j < i → x₁ j = x₂ j)
    (hy : ∀ j : Fin 7, j < i → y₁ j = y₂ j) :
    bch x₁ y₁ i - x₁ i - y₁ i = bch x₂ y₂ i - x₂ i - y₂ i := by
  have step : ∀ {u₁ u₂ v₁ v₂ : E 7},
      (∀ j : Fin 7, j < i → u₁ j = u₂ j) →
      (∀ j : Fin 7, j < i → v₁ j = v₂ j) →
      ∀ j : Fin 7, j ≤ i → br u₁ v₁ j = br u₂ v₂ j := by
    intro u₁ u₂ v₁ v₂ hu hv j hj
    exact br_coord_indep (fun k hk ↦ hu k (lt_of_lt_of_le hk hj)) (fun k hk ↦ hv k (lt_of_lt_of_le hk hj))
  have hb1 : ∀ j ≤ i, br x₁ y₁ j = br x₂ y₂ j := step hx hy
  have hbx : ∀ j ≤ i, br x₁ (br x₁ y₁) j = br x₂ (br x₂ y₂) j :=
    step hx (fun j hj ↦ hb1 j (le_of_lt hj))
  have hby : ∀ j ≤ i, br y₁ (br x₁ y₁) j = br y₂ (br x₂ y₂) j :=
    step hy (fun j hj ↦ hb1 j (le_of_lt hj))
  have hbxx : ∀ j ≤ i, br x₁ (br x₁ (br x₁ y₁)) j = br x₂ (br x₂ (br x₂ y₂)) j :=
    step hx (fun j hj ↦ hbx j (le_of_lt hj))
  have hbyx : ∀ j ≤ i, br y₁ (br x₁ (br x₁ y₁)) j = br y₂ (br x₂ (br x₂ y₂)) j :=
    step hy (fun j hj ↦ hbx j (le_of_lt hj))
  have hbyy : ∀ j ≤ i, br y₁ (br y₁ (br x₁ y₁)) j = br y₂ (br y₂ (br x₂ y₂)) j :=
    step hy (fun j hj ↦ hby j (le_of_lt hj))
  have hbxxx : ∀ j ≤ i, br x₁ (br x₁ (br x₁ (br x₁ y₁))) j = br x₂ (br x₂ (br x₂ (br x₂ y₂))) j :=
    step hx (fun j hj ↦ hbxx j (le_of_lt hj))
  have hbyxx : ∀ j ≤ i, br y₁ (br x₁ (br x₁ (br x₁ y₁))) j = br y₂ (br x₂ (br x₂ (br x₂ y₂))) j :=
    step hy (fun j hj ↦ hbxx j (le_of_lt hj))
  have hbxyx : ∀ j ≤ i, br x₁ (br y₁ (br x₁ (br x₁ y₁))) j = br x₂ (br y₂ (br x₂ (br x₂ y₂))) j :=
    step hx (fun j hj ↦ hbyx j (le_of_lt hj))
  have hbyyx : ∀ j ≤ i, br y₁ (br y₁ (br x₁ (br x₁ y₁))) j = br y₂ (br y₂ (br x₂ (br x₂ y₂))) j :=
    step hy (fun j hj ↦ hbyx j (le_of_lt hj))
  have hbxyy : ∀ j ≤ i, br x₁ (br y₁ (br y₁ (br x₁ y₁))) j = br x₂ (br y₂ (br y₂ (br x₂ y₂))) j :=
    step hx (fun j hj ↦ hbyy j (le_of_lt hj))
  have hbyyy : ∀ j ≤ i, br y₁ (br y₁ (br y₁ (br x₁ y₁))) j = br y₂ (br y₂ (br y₂ (br x₂ y₂))) j :=
    step hy (fun j hj ↦ hbyy j (le_of_lt hj))
  have hyxxx : br y₁ (br x₁ (br x₁ (br x₁ (br x₁ y₁)))) i = br y₂ (br x₂ (br x₂ (br x₂ (br x₂ y₂)))) i :=
    step hy (fun j hj ↦ hbxxx j (le_of_lt hj)) i le_rfl
  have hyyxx : br y₁ (br y₁ (br x₁ (br x₁ (br x₁ y₁)))) i = br y₂ (br y₂ (br x₂ (br x₂ (br x₂ y₂)))) i :=
    step hy (fun j hj ↦ hbyxx j (le_of_lt hj)) i le_rfl
  have hyyyx : br y₁ (br y₁ (br y₁ (br x₁ (br x₁ y₁)))) i = br y₂ (br y₂ (br y₂ (br x₂ (br x₂ y₂)))) i :=
    step hy (fun j hj ↦ hbyyx j (le_of_lt hj)) i le_rfl
  rw [bch_eq_raw, bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hb1 i le_rfl, hbx i le_rfl, hby i le_rfl, hbyx i le_rfl, hbxxx i le_rfl, hbyxx i le_rfl,
    hbxyx i le_rfl, hbyyx i le_rfl, hbxyy i le_rfl, hbyyy i le_rfl, hyxxx, hyyxx, hyyyx]
  ring

/-! ### Explicit 8×8 Matrix Representation -/

def EmatVal (a0 a1 a2 a3 a4 a5 a6 : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => -a1
  | 2, 1 => a0
  | 2, 2 => 1
  | 3, 0 => -a0*a1/2 - a2
  | 3, 1 => a0^2/2
  | 3, 2 => a0
  | 3, 3 => 1
  | 4, 0 => -a0^2*a1/6 - a0*a2/2 - a3
  | 4, 1 => a0^3/6
  | 4, 2 => a0^2/2
  | 4, 3 => a0
  | 4, 4 => 1
  | 5, 0 => -a0^3*a1/24 - a0^2*a2/6 - a0*a3/2 - a1^2/2 - a4
  | 5, 1 => a0^4/24 + a0*a1/2 - a2
  | 5, 2 => a0^3/6 + a1
  | 5, 3 => a0^2/2
  | 5, 4 => a0
  | 5, 5 => 1
  | 6, 0 => -a0^4*a1/120 - a0^3*a2/24 - a0^2*a1^2/24 - a0^2*a3/6
      - a0*a1^2/3 - a0*a4/2 - a1*a2/2 - a1*a3 + a2^2/2 - a5
  | 6, 1 => a0^5/120 + a0^3*a1/24 + a0^2*a1/3 - a0^2*a2/6
      - a0*a2/2 + a0*a3/2 - a3 - a4
  | 6, 2 => a0^4/24 + a0^2*a1/6 + a0*a1 - a0*a2/2 + a3
  | 6, 3 => a0^3/6 + a0*a1/2 + a1 - a2
  | 6, 4 => a0^2/2 + a1
  | 6, 5 => a0
  | 6, 6 => 1
  | 7, 0 => a0^5*a1/720 + a0^4*a2/120 + a0^3*a1^2/40 + a0^3*a3/24
      + a0^2*a1^2/12 + a0^2*a1*a2/24 + a0^2*a4/6 + a0*a1*a2/3
      + 2*a0*a1*a3/3 - a0*a2^2/3 + a0*a5/2 + a1^3/3 - a1*a3/2
      + 3*a1*a4/2 + a2^2/2 - a2*a3/2 + a6
  | 7, 1 => -a0^6/720 - a0^4*a1/40 - a0^3*a1/12 + a0^3*a2/12
      - a0^2*a3/6 - a0*a1^2/3 + a0*a3 + a1*a2 + 2*a5
  | 7, 2 => -a0^5/120 - a0^3*a1/8 - a0^2*a1/3 + a0^2*a2/3
      - a0*a2/2 - a0*a3/2 - a1^2 + a3 - a4
  | 7, 3 => -a0^4/24 - a0^2*a1/2 - a0*a1/2 + a0*a2 - a2
  | 7, 4 => -a0^3/6 - 3*a0*a1/2 + a2
  | 7, 5 => -a0^2/2 - 2*a1
  | 7, 6 => -a0
  | 7, 7 => 1
  | _, _ => 0

def Emat (x : E 7) : Matrix (Fin 8) (Fin 8) ℝ := fun i j ↦
  EmatVal (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) i.val j.val

private lemma fin8_vals :
    ((0 : Fin 8) : ℕ) = 0 ∧ ((1 : Fin 8) : ℕ) = 1 ∧ ((2 : Fin 8) : ℕ) = 2 ∧
    ((3 : Fin 8) : ℕ) = 3 ∧ ((4 : Fin 8) : ℕ) = 4 ∧ ((5 : Fin 8) : ℕ) = 5 ∧
    ((6 : Fin 8) : ℕ) = 6 ∧ ((7 : Fin 8) : ℕ) = 7 := by decide

lemma Emat_inj : Function.Injective Emat := by
  intro x y h
  have h21 : Emat x 2 1 = Emat y 2 1 := congrFun (congrFun h 2) 1
  have h20 : Emat x 2 0 = Emat y 2 0 := congrFun (congrFun h 2) 0
  have h30 : Emat x 3 0 = Emat y 3 0 := congrFun (congrFun h 3) 0
  have h40 : Emat x 4 0 = Emat y 4 0 := congrFun (congrFun h 4) 0
  have h50 : Emat x 5 0 = Emat y 5 0 := congrFun (congrFun h 5) 0
  have h60 : Emat x 6 0 = Emat y 6 0 := congrFun (congrFun h 6) 0
  have h70 : Emat x 7 0 = Emat y 7 0 := congrFun (congrFun h 7) 0
  simp only [Emat, fin8_vals, EmatVal] at h21 h20 h30 h40 h50 h60 h70
  have e0 : x 0 = y 0 := h21
  have e1 : x 1 = y 1 := by linarith
  have e2 : x 2 = y 2 := by rw [e0, e1] at h30; linarith
  have e3 : x 3 = y 3 := by rw [e0, e1, e2] at h40; linarith
  have e4 : x 4 = y 4 := by rw [e0, e1, e2, e3] at h50; linarith
  have e5 : x 5 = y 5 := by rw [e0, e1, e2, e3, e4] at h60; linarith
  have e6 : x 6 = y 6 := by rw [e0, e1, e2, e3, e4, e5] at h70; linarith
  ext i; fin_cases i <;> assumption

lemma bch_0 (x y : E 7) : bch x y 0 = x 0 + y 0 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, br_0,
    mul_zero, add_zero, sub_zero]
lemma bch_1 (x y : E 7) : bch x y 1 = x 1 + y 1 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, br_1,
    mul_zero, add_zero, sub_zero]
lemma bch_2 (x y : E 7) : bch x y 2 = x 0 * y 1 / 2 - x 1 * y 0 / 2 + x 2 + y 2 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, br_0, br_1, br_2,
    mul_zero, add_zero, sub_zero]; ring
lemma bch_3 (x y : E 7) :
    bch x y 3 = x 0 ^ 2 * y 1 / 12 - x 0 * x 1 * y 0 / 12 - x 0 * y 0 * y 1 / 12
      + x 0 * y 2 / 2 + x 1 * y 0 ^ 2 / 12 - x 2 * y 0 / 2 + x 3 + y 3 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, br_0, br_1, br_2, br_3,
    mul_zero, add_zero, sub_zero]; ring
lemma bch_4 (x y : E 7) :
    bch x y 4 = -x 0 ^ 2 * y 0 * y 1 / 24 + x 0 ^ 2 * y 2 / 12 + x 0 * x 1 * y 0 ^ 2 / 24
      - x 0 * x 2 * y 0 / 12 - x 0 * y 0 * y 2 / 12 + x 0 * y 3 / 2 + x 2 * y 0 ^ 2 / 12
      - x 3 * y 0 / 2 + x 4 + y 4 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, br_0, br_1, br_2, br_3, br_4,
    mul_zero, add_zero, sub_zero]; ring
set_option maxHeartbeats 800000 in
lemma bch_5 (x y : E 7) :
    bch x y 5 = -x 0 ^ 4 * y 1 / 720 + x 0 ^ 3 * x 1 * y 0 / 720 - x 0 ^ 3 * y 0 * y 1 / 180
      + x 0 ^ 2 * x 1 * y 0 ^ 2 / 180 + x 0 ^ 2 * y 0 ^ 2 * y 1 / 180 - x 0 ^ 2 * y 0 * y 2 / 24
      + x 0 ^ 2 * y 3 / 12 - x 0 * x 1 * y 0 ^ 3 / 180 + x 0 * x 1 * y 1 / 12
      + x 0 * x 2 * y 0 ^ 2 / 24 - x 0 * x 3 * y 0 / 12 + x 0 * y 0 ^ 3 * y 1 / 720
      - x 0 * y 0 * y 3 / 12 - x 0 * y 1 ^ 2 / 12 + x 0 * y 4 / 2 - x 1 ^ 2 * y 0 / 12
      - x 1 * y 0 ^ 4 / 720 + x 1 * y 0 * y 1 / 12 + x 1 * y 2 / 2 - x 2 * y 1 / 2
      + x 3 * y 0 ^ 2 / 12 - x 4 * y 0 / 2 + x 5 + y 5 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    br_0, br_1, br_2, br_3, br_4, br_5, mul_zero, add_zero, sub_zero]
  set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4; set a5 := x 5
  set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; set b5 := y 5
  ring
set_option maxHeartbeats 1200000 in
lemma bch_6 (x y : E 7) :
    bch x y 6 = x 0 ^ 4 * y 0 * y 1 / 1440 - x 0 ^ 4 * y 2 / 720 - x 0 ^ 3 * x 1 * y 0 ^ 2 / 1440
      - x 0 ^ 3 * x 1 * y 1 / 720 + x 0 ^ 3 * x 2 * y 0 / 720 + x 0 ^ 3 * y 0 ^ 2 * y 1 / 360
      - x 0 ^ 3 * y 0 * y 2 / 180 + x 0 ^ 3 * y 1 ^ 2 / 360 + x 0 ^ 2 * x 1 ^ 2 * y 0 / 720
      - x 0 ^ 2 * x 1 * y 0 ^ 3 / 360 - x 0 ^ 2 * x 1 * y 0 * y 1 / 90 + x 0 ^ 2 * x 2 * y 0 ^ 2 / 180
      + x 0 ^ 2 * y 0 ^ 3 * y 1 / 1440 + x 0 ^ 2 * y 0 ^ 2 * y 2 / 180 + x 0 ^ 2 * y 0 * y 1 ^ 2 / 120
      - x 0 ^ 2 * y 0 * y 3 / 24 - x 0 ^ 2 * y 1 ^ 2 / 24 + x 0 ^ 2 * y 4 / 12
      + x 0 * x 1 ^ 2 * y 0 ^ 2 / 120 - x 0 * x 1 * y 0 ^ 4 / 1440 - x 0 * x 1 * y 0 ^ 2 * y 1 / 90
      - x 0 * x 1 * y 0 * y 2 / 24 + x 0 * x 1 * y 2 / 6 + x 0 * x 1 * y 3 / 12
      - x 0 * x 2 * y 0 ^ 3 / 180 + x 0 * x 2 * y 0 * y 1 / 24 - x 0 * x 2 * y 1 / 12
      - x 0 * x 2 * y 2 / 12 + x 0 * x 3 * y 0 ^ 2 / 24 + x 0 * x 3 * y 1 / 12
      - x 0 * x 4 * y 0 / 12 + x 0 * y 0 ^ 3 * y 2 / 720 + x 0 * y 0 ^ 2 * y 1 ^ 2 / 720
      - x 0 * y 0 * y 4 / 12 - x 0 * y 1 * y 2 / 12 - x 0 * y 1 * y 3 / 6 + x 0 * y 2 ^ 2 / 12
      + x 0 * y 5 / 2 + x 1 ^ 2 * y 0 ^ 3 / 360 + x 1 ^ 2 * y 0 ^ 2 / 24 - x 1 * x 2 * y 0 / 12
      - x 1 * x 3 * y 0 / 6 - x 1 * y 0 ^ 3 * y 1 / 720 - x 1 * y 0 * y 2 / 12
      + x 1 * y 0 * y 3 / 12 + x 1 * y 3 / 2 + x 1 * y 4 / 2 + x 2 ^ 2 * y 0 / 12
      - x 2 * y 0 ^ 4 / 720 + x 2 * y 0 * y 1 / 6 - x 2 * y 0 * y 2 / 12 - x 2 * y 3 / 2
      + x 3 * y 0 * y 1 / 12 - x 3 * y 1 / 2 + x 3 * y 2 / 2 + x 4 * y 0 ^ 2 / 12
      - x 4 * y 1 / 2 - x 5 * y 0 / 2 + x 6 + y 6 := by
  rw [bch_eq_raw]
  simp only [bchRaw, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    br_0, br_1, br_2, br_3, br_4, br_5, br_6, mul_zero, add_zero, sub_zero]
  set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4; set a5 := x 5; set a6 := x 6
  set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; set b5 := y 5; set b6 := y 6
  ring

lemma Emat_lt (x : E 7) (i j : Fin 8) (h : i < j) : Emat x i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl

lemma Emat_diag (x : E 7) (i : Fin 8) : Emat x i i = 1 := by
  fin_cases i <;> rfl

lemma Emat_mul_lt (x y : E 7) (i j : Fin 8) (h : i < j) :
    (Emat x * Emat y) i j = Emat (bch x y) i j := by
  rw [Emat_lt _ i j h, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hik : i < k
  · rw [Emat_lt x i k hik, zero_mul]
  · rw [Emat_lt y k j (lt_of_le_of_lt (not_lt.mp hik) h), mul_zero]

lemma Emat_mul_diag (x y : E 7) (i : Fin 8) :
    (Emat x * Emat y) i i = Emat (bch x y) i i := by
  rw [Emat_diag _ i, Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Emat_diag, Emat_diag, mul_one]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [Emat_lt y k i hlt, mul_zero]
    · rw [Emat_lt x i k hgt, zero_mul]
  · intro h; exact (h (Finset.mem_univ i)).elim

set_option maxHeartbeats 1200000 in
lemma Emat_mul_04 (x y : E 7) (i j : Fin 8) (hi : i.val ≤ 4) (hji : j < i) :
    (Emat x * Emat y) i j = Emat (bch x y) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hi (by decide)
    | exact absurd hji (by decide)
    | (simp only [Emat, fin8_vals, EmatVal, bch_0, bch_1, bch_2, bch_3, bch_4]; ring)

set_option maxHeartbeats 1600000 in
lemma Emat_mul_5 (x y : E 7) (j : Fin 8) (hj : j < 5) :
    (Emat x * Emat y) 5 j = Emat (bch x y) 5 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases j <;>
    first
    | exact absurd hj (by decide)
    | (simp only [Emat, fin8_vals, EmatVal, bch_0, bch_1, bch_2, bch_3, bch_4, bch_5];
       set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4;
       set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; ring)

set_option maxHeartbeats 1600000 in
lemma Emat_mul_6 (x y : E 7) (j : Fin 8) (hj : j < 6) :
    (Emat x * Emat y) 6 j = Emat (bch x y) 6 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases j <;>
    first
    | exact absurd hj (by decide)
    | (simp only [Emat, fin8_vals, EmatVal, bch_0, bch_1, bch_2, bch_3, bch_4, bch_5];
       set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4; set a5 := x 5;
       set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; set b5 := y 5; ring)

set_option maxHeartbeats 1600000 in
lemma Emat_mul_7_gt0 (x y : E 7) (j : Fin 8) (hj1 : 1 ≤ j.val) (hj7 : j < 7) :
    (Emat x * Emat y) 7 j = Emat (bch x y) 7 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  fin_cases j <;>
    first
    | exact absurd hj1 (by decide)
    | exact absurd hj7 (by decide)
    | (simp only [Emat, fin8_vals, EmatVal, bch_0, bch_1, bch_2, bch_3, bch_4, bch_5];
       set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4; set a5 := x 5;
       set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; set b5 := y 5; ring)

set_option maxHeartbeats 2400000 in
lemma Emat_mul_7_0 (x y : E 7) :
    (Emat x * Emat y) 7 0 = Emat (bch x y) 7 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_eight]
  simp only [Emat, fin8_vals, EmatVal, bch_0, bch_1, bch_2, bch_3, bch_4, bch_5, bch_6]
  set a0 := x 0; set a1 := x 1; set a2 := x 2; set a3 := x 3; set a4 := x 4; set a5 := x 5; set a6 := x 6
  set b0 := y 0; set b1 := y 1; set b2 := y 2; set b3 := y 3; set b4 := y 4; set b5 := y 5; set b6 := y 6
  ring

lemma Emat_mul (x y : E 7) : Emat x * Emat y = Emat (bch x y) := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Emat_mul_lt x y i j hij
  · exact Emat_mul_diag x y i
  · by_cases hi4 : i.val ≤ 4
    · exact Emat_mul_04 x y i j hi4 hji
    · by_cases hi5 : i.val = 5
      · have hi : i = 5 := Fin.ext hi5; subst hi; exact Emat_mul_5 x y j hji
      · by_cases hi6 : i.val = 6
        · have hi : i = 6 := Fin.ext hi6; subst hi; exact Emat_mul_6 x y j hji
        · have hi : i = 7 := Fin.ext (by omega); subst hi
          by_cases hj0 : j.val = 0
          · have hj : j = 0 := Fin.ext hj0; subst hj; exact Emat_mul_7_0 x y
          · exact Emat_mul_7_gt0 x y j (by omega) hji

lemma bch_assoc (x y z : E 7) : bch (bch x y) z = bch x (bch y z) := by
  apply Emat_inj
  rw [← Emat_mul, ← Emat_mul, ← Emat_mul, ← Emat_mul, Matrix.mul_assoc]

/-! ## 3. Commutator-to-Bracket Recovery -/

def comm (u v : E 7) : E 7 := bch (bch u v) (bch (-u) (-v))

structure WPoly (f : ℝ → E 7) where
  c1 : E 7
  c2 : E 7
  c3 : E 7
  c4 : E 7
  c5 : E 7
  c6 : E 7
  h2 : InW 2 c2
  h3 : InW 3 c3
  h4 : InW 4 c4
  h5 : InW 5 c5
  h6 : InW 6 c6
  eq : ∀ t : ℝ, f t = t • c1 + t ^ 2 • c2 + t ^ 3 • c3 + t ^ 4 • c4 + t ^ 5 • c5 + t ^ 6 • c6

def brWPoly {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) : WPoly (fun t ↦ br (f t) (g t)) := by
  have z : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → 7 ≤ a + b → ∀ {u v : E 7},
      InW a u → InW b v → br u v = 0 := fun _ _ ha hb hab _ _ hu hv ↦
    inW_seven (inW_mono hab (br_inW ha hb hu hv))
  let c2 := br hf.c1 hg.c1
  let c3 := br hf.c1 hg.c2 + br hf.c2 hg.c1
  let c4 := br hf.c1 hg.c3 + br hf.c2 hg.c2 + br hf.c3 hg.c1
  let c5 := br hf.c1 hg.c4 + br hf.c2 hg.c3 + br hf.c3 hg.c2 + br hf.c4 hg.c1
  let c6 := br hf.c1 hg.c5 + br hf.c2 hg.c4 + br hf.c3 hg.c3 + br hf.c4 hg.c2 + br hf.c5 hg.c1
  refine ⟨0, c2, c3, c4, c5, c6, ?_, ?_, ?_, ?_, ?_, fun t ↦ ?_⟩
  · exact br_inW (a := 1) (b := 1) le_rfl le_rfl trivial trivial
  · exact inW_add (br_inW (a := 1) (b := 2) le_rfl (by omega) trivial hg.h2)
      (br_inW (a := 2) (b := 1) (by omega) le_rfl hf.h2 trivial)
  · exact inW_add (inW_add (br_inW (a := 1) (b := 3) le_rfl (by omega) trivial hg.h3)
      (br_inW (a := 2) (b := 2) (by omega) (by omega) hf.h2 hg.h2))
      (br_inW (a := 3) (b := 1) (by omega) le_rfl hf.h3 trivial)
  · exact inW_add (inW_add (inW_add
      (br_inW (a := 1) (b := 4) le_rfl (by omega) trivial hg.h4)
      (br_inW (a := 2) (b := 3) (by omega) (by omega) hf.h2 hg.h3))
      (br_inW (a := 3) (b := 2) (by omega) (by omega) hf.h3 hg.h2))
      (br_inW (a := 4) (b := 1) (by omega) le_rfl hf.h4 trivial)
  · exact inW_add (inW_add (inW_add (inW_add
      (br_inW (a := 1) (b := 5) le_rfl (by omega) trivial hg.h5)
      (br_inW (a := 2) (b := 4) (by omega) (by omega) hf.h2 hg.h4))
      (br_inW (a := 3) (b := 3) (by omega) (by omega) hf.h3 hg.h3))
      (br_inW (a := 4) (b := 2) (by omega) (by omega) hf.h4 hg.h2))
      (br_inW (a := 5) (b := 1) (by omega) le_rfl hf.h5 trivial)
  · rw [hf.eq t, hg.eq t]
    simp only [br_add_left, br_add_right, br_smul_left, br_smul_right, smul_smul,
      z 1 6 le_rfl (by omega) (by omega) trivial hg.h6,
      z 2 5 (by omega) (by omega) (by omega) hf.h2 hg.h5,
      z 2 6 (by omega) (by omega) (by omega) hf.h2 hg.h6,
      z 3 4 (by omega) (by omega) (by omega) hf.h3 hg.h4,
      z 3 5 (by omega) (by omega) (by omega) hf.h3 hg.h5,
      z 3 6 (by omega) (by omega) (by omega) hf.h3 hg.h6,
      z 4 3 (by omega) (by omega) (by omega) hf.h4 hg.h3,
      z 4 4 (by omega) (by omega) (by omega) hf.h4 hg.h4,
      z 4 5 (by omega) (by omega) (by omega) hf.h4 hg.h5,
      z 4 6 (by omega) (by omega) (by omega) hf.h4 hg.h6,
      z 5 2 (by omega) (by omega) (by omega) hf.h5 hg.h2,
      z 5 3 (by omega) (by omega) (by omega) hf.h5 hg.h3,
      z 5 4 (by omega) (by omega) (by omega) hf.h5 hg.h4,
      z 5 5 (by omega) (by omega) (by omega) hf.h5 hg.h5,
      z 5 6 (by omega) (by omega) (by omega) hf.h5 hg.h6,
      z 6 1 (by omega) le_rfl (by omega) hf.h6 trivial,
      z 6 2 (by omega) (by omega) (by omega) hf.h6 hg.h2,
      z 6 3 (by omega) (by omega) (by omega) hf.h6 hg.h3,
      z 6 4 (by omega) (by omega) (by omega) hf.h6 hg.h4,
      z 6 5 (by omega) (by omega) (by omega) hf.h6 hg.h5,
      z 6 6 (by omega) (by omega) (by omega) hf.h6 hg.h6,
      smul_zero, add_zero, zero_add]
    ext i
    simp only [c2, c3, c4, c5, c6, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

def addWPoly {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) : WPoly (fun t ↦ f t + g t) where
  c1 := hf.c1 + hg.c1
  c2 := hf.c2 + hg.c2
  c3 := hf.c3 + hg.c3
  c4 := hf.c4 + hg.c4
  c5 := hf.c5 + hg.c5
  c6 := hf.c6 + hg.c6
  h2 := inW_add hf.h2 hg.h2
  h3 := inW_add hf.h3 hg.h3
  h4 := inW_add hf.h4 hg.h4
  h5 := inW_add hf.h5 hg.h5
  h6 := inW_add hf.h6 hg.h6
  eq t := by rw [hf.eq t, hg.eq t]; simp only [smul_add]; abel

def subWPoly {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) : WPoly (fun t ↦ f t - g t) where
  c1 := hf.c1 - hg.c1
  c2 := hf.c2 - hg.c2
  c3 := hf.c3 - hg.c3
  c4 := hf.c4 - hg.c4
  c5 := hf.c5 - hg.c5
  c6 := hf.c6 - hg.c6
  h2 := by rw [sub_eq_add_neg]; exact inW_add hf.h2 (by simpa using inW_smul (-1) hg.h2)
  h3 := by rw [sub_eq_add_neg]; exact inW_add hf.h3 (by simpa using inW_smul (-1) hg.h3)
  h4 := by rw [sub_eq_add_neg]; exact inW_add hf.h4 (by simpa using inW_smul (-1) hg.h4)
  h5 := by rw [sub_eq_add_neg]; exact inW_add hf.h5 (by simpa using inW_smul (-1) hg.h5)
  h6 := by rw [sub_eq_add_neg]; exact inW_add hf.h6 (by simpa using inW_smul (-1) hg.h6)
  eq t := by rw [hf.eq t, hg.eq t]; simp only [smul_sub]; abel

def smulWPoly (c : ℝ) {f : ℝ → E 7} (hf : WPoly f) : WPoly (fun t ↦ c • f t) where
  c1 := c • hf.c1
  c2 := c • hf.c2
  c3 := c • hf.c3
  c4 := c • hf.c4
  c5 := c • hf.c5
  c6 := c • hf.c6
  h2 := inW_smul c hf.h2
  h3 := inW_smul c hf.h3
  h4 := inW_smul c hf.h4
  h5 := inW_smul c hf.h5
  h6 := inW_smul c hf.h6
  eq t := by rw [hf.eq t]; simp only [smul_add, smul_comm c]

def bchWPoly {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) : WPoly (fun t ↦ bch (f t) (g t)) :=
  let b1 := brWPoly hf hg
  let bx := brWPoly hf b1
  let by_ := brWPoly hg b1
  let bxx := brWPoly hf bx
  let byx := brWPoly hg bx
  let byy := brWPoly hg by_
  let bxxx := brWPoly hf bxx
  let byxx := brWPoly hg bxx
  let bxyx := brWPoly hf byx
  let byyx := brWPoly hg byx
  let bxyy := brWPoly hf byy
  let byyy := brWPoly hg byy
  let raw := addWPoly (addWPoly (addWPoly (addWPoly (subWPoly (addWPoly (subWPoly (addWPoly (subWPoly
    (subWPoly (subWPoly (addWPoly (addWPoly (addWPoly hf hg) (smulWPoly (1 / 2) b1))
      (smulWPoly (1 / 12) bx)) (smulWPoly (1 / 12) by_)) (smulWPoly (1 / 24) byx))
      (smulWPoly (1 / 720) bxxx)) (smulWPoly (1 / 360) byxx)) (smulWPoly (1 / 120) bxyx))
      (smulWPoly (1 / 120) byyx)) (smulWPoly (1 / 360) bxyy)) (smulWPoly (1 / 720) byyy))
      (smulWPoly (1 / 1440) (brWPoly hg bxxx))) (smulWPoly (1 / 360) (brWPoly hg byxx)))
      (smulWPoly (1 / 1440) (brWPoly hg byyx))
  { c1 := raw.c1, c2 := raw.c2, c3 := raw.c3, c4 := raw.c4, c5 := raw.c5, c6 := raw.c6,
    h2 := raw.h2, h3 := raw.h3, h4 := raw.h4, h5 := raw.h5, h6 := raw.h6,
    eq := fun t ↦ (bch_eq_raw (f t) (g t)).trans (raw.eq t) }

lemma bchWPoly_c1 {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) :
    (bchWPoly hf hg).c1 = hf.c1 + hg.c1 := by
  simp [bchWPoly, addWPoly, subWPoly, smulWPoly, brWPoly]

lemma bchWPoly_c2 {f g : ℝ → E 7} (hf : WPoly f) (hg : WPoly g) :
    (bchWPoly hf hg).c2 = hf.c2 + hg.c2 + (1 / 2 : ℝ) • br hf.c1 hg.c1 := by
  simp [bchWPoly, addWPoly, subWPoly, smulWPoly, brWPoly, br_zero_right]

lemma comm_recovery (u v : E 7) :
    let s : ℝ → E 7 := fun m ↦ comm (m • u) (m • v) + comm ((-m) • u) ((-m) • v)
    br u v = (3 / 4 : ℝ) • s 1 - (3 / 40 : ℝ) • s 2 + (1 / 180 : ℝ) • s 3 := by
  let linW (x : E 7) : WPoly (fun t : ℝ ↦ t • x) :=
    ⟨x, 0, 0, 0, 0, 0, inW_zero 2, inW_zero 3, inW_zero 4, inW_zero 5, inW_zero 6,
      fun t ↦ by simp⟩
  let p := bchWPoly (linW u) (linW v)
  let q := bchWPoly (linW (-u)) (linW (-v))
  let r := bchWPoly p q
  have h1 : r.c1 = 0 := by
    simp only [r, p, q, bchWPoly_c1, linW]; abel
  have h2 : r.c2 = br u v := by
    simp only [r, p, q, bchWPoly_c2, bchWPoly_c1, linW, add_zero, zero_add]
    have hneg : br (-u) (-v) = br u v := by rw [br_neg_left, br_neg_right, neg_neg]
    have hself : br (u + v) (-u + -v) = 0 := by
      rw [show -u + -v = -(u + v) by abel, br_neg_right, br_self, neg_zero]
    rw [hneg, hself, smul_zero, add_zero, ← add_smul]
    norm_num
  have hreq (t : ℝ) : comm (t • u) (t • v) =
      t ^ 2 • br u v + t ^ 3 • r.c3 + t ^ 4 • r.c4 + t ^ 5 • r.c5 + t ^ 6 • r.c6 := by
    have eq := r.eq t
    rw [h1, h2, smul_zero, zero_add] at eq
    simpa [comm, smul_neg] using eq
  dsimp only
  rw [hreq 1, hreq (-1), hreq 2, hreq (-2), hreq 3, hreq (-3)]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## 4. Lattice `Γ`, Malcev Extension, Fundamental Domain `Q`, Jacobians = 1 -/

def IsIntMult (m : ℕ) (x : E 7) : Prop :=
  ∀ i : Fin 7, ∃ k : ℤ, x i = (m : ℝ) * (k : ℝ)

lemma isIntMult_zero (m : ℕ) : IsIntMult m 0 :=
  fun _ ↦ ⟨0, by simp⟩

lemma isIntMult_neg {m : ℕ} {x : E 7} (hx : IsIntMult m x) : IsIntMult m (-x) := fun i ↦ by
  obtain ⟨k, hk⟩ := hx i
  exact ⟨-k, by simp [hk]⟩

lemma isIntMult_add {m : ℕ} {x y : E 7} (hx : IsIntMult m x) (hy : IsIntMult m y) :
    IsIntMult m (x + y) := fun i ↦ by
  obtain ⟨k, hk⟩ := hx i
  obtain ⟨l, hl⟩ := hy i
  exact ⟨k + l, by simp [hk, hl]; ring⟩

lemma isIntMult_sub {m : ℕ} {x y : E 7} (hx : IsIntMult m x) (hy : IsIntMult m y) :
    IsIntMult m (x - y) := by
  rw [sub_eq_add_neg]; exact isIntMult_add hx (isIntMult_neg hy)

lemma isIntMult_br {m n : ℕ} {x y : E 7} (hx : IsIntMult m x) (hy : IsIntMult n y) :
    IsIntMult (m * n) (br x y) := by
  intro i
  choose kx hkx using hx
  choose ky hky using hy
  fin_cases i
  · exact ⟨0, by simp [br]⟩
  · exact ⟨0, by simp [br]⟩
  · exact ⟨kx 0 * ky 1 - kx 1 * ky 0, by change x 0 * y 1 - x 1 * y 0 = _; rw [hkx, hkx, hky, hky]; push_cast; ring⟩
  · exact ⟨kx 0 * ky 2 - kx 2 * ky 0, by change x 0 * y 2 - x 2 * y 0 = _; rw [hkx, hkx, hky, hky]; push_cast; ring⟩
  · exact ⟨kx 0 * ky 3 - kx 3 * ky 0, by change x 0 * y 3 - x 3 * y 0 = _; rw [hkx, hkx, hky, hky]; push_cast; ring⟩
  · exact ⟨kx 0 * ky 4 - kx 4 * ky 0 + kx 1 * ky 2 - kx 2 * ky 1, by
      change x 0 * y 4 - x 4 * y 0 + x 1 * y 2 - x 2 * y 1 = _
      rw [hkx, hkx, hkx, hkx, hky, hky, hky, hky]; push_cast; ring⟩
  · exact ⟨kx 0 * ky 5 - kx 5 * ky 0 + kx 1 * ky 3 - kx 3 * ky 1 + kx 1 * ky 4 - kx 4 * ky 1
      - (kx 2 * ky 3 - kx 3 * ky 2), by
      change x 0 * y 5 - x 5 * y 0 + x 1 * y 3 - x 3 * y 1 + x 1 * y 4 - x 4 * y 1
        - (x 2 * y 3 - x 3 * y 2) = _
      rw [hkx, hkx, hkx, hkx, hkx, hkx, hky, hky, hky, hky, hky, hky]; push_cast; ring⟩

lemma isIntMult_div {m d q : ℕ} {x : E 7} (h : m = d * (30 * q)) (hd : d ≠ 0) (hx : IsIntMult m x) :
    IsIntMult 30 ((1 / (d : ℝ)) • x) := fun i ↦ by
  obtain ⟨k, hk⟩ := hx i
  refine ⟨(q : ℤ) * k, ?_⟩
  simp only [PiLp.smul_apply, smul_eq_mul, hk, h]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  field_simp [hd']

def IsLat (x : E 7) : Prop := IsIntMult 30 x

lemma isLat_bch {x y : E 7} (hx : IsLat x) (hy : IsLat y) : IsLat (bch x y) := by
  have hb1 : IsIntMult (30 * 30) (br x y) := isIntMult_br hx hy
  have hbx : IsIntMult (30 * (30 * 30)) (br x (br x y)) := isIntMult_br hx hb1
  have hby : IsIntMult (30 * (30 * 30)) (br y (br x y)) := isIntMult_br hy hb1
  have hbxx : IsIntMult (30 * (30 * (30 * 30))) (br x (br x (br x y))) := isIntMult_br hx hbx
  have hbyx : IsIntMult (30 * (30 * (30 * 30))) (br y (br x (br x y))) := isIntMult_br hy hbx
  have hbyy : IsIntMult (30 * (30 * (30 * 30))) (br y (br y (br x y))) := isIntMult_br hy hby
  have hbxxx := isIntMult_br hx hbxx
  have hbyxx := isIntMult_br hy hbxx
  have hbxyx := isIntMult_br hx hbyx
  have hbyyx := isIntMult_br hy hbyx
  have hbxyy := isIntMult_br hx hbyy
  have hbyyy := isIntMult_br hy hbyy
  have hyxxx := isIntMult_br hy hbxxx
  have hyyxx := isIntMult_br hy hbyxx
  have hyyyx := isIntMult_br hy hbyyx
  rw [bch_eq_raw]; unfold bchRaw
  exact isIntMult_add
    (isIntMult_add
      (isIntMult_add
        (isIntMult_add
          (isIntMult_sub
            (isIntMult_add
              (isIntMult_sub
                (isIntMult_add
                  (isIntMult_sub
                    (isIntMult_sub
                      (isIntMult_sub
                        (isIntMult_add
                          (isIntMult_add (isIntMult_add hx hy)
                            (isIntMult_div (d := 2) (q := 15) (by norm_num) (by norm_num) hb1))
                          (isIntMult_div (d := 12) (q := 75) (by norm_num) (by norm_num) hbx))
                        (isIntMult_div (d := 12) (q := 75) (by norm_num) (by norm_num) hby))
                      (isIntMult_div (d := 24) (q := 1125) (by norm_num) (by norm_num) hbyx))
                    (isIntMult_div (d := 720) (q := 1125) (by norm_num) (by norm_num) hbxxx))
                  (isIntMult_div (d := 360) (q := 2250) (by norm_num) (by norm_num) hbyxx))
                (isIntMult_div (d := 120) (q := 6750) (by norm_num) (by norm_num) hbxyx))
              (isIntMult_div (d := 120) (q := 6750) (by norm_num) (by norm_num) hbyyx))
            (isIntMult_div (d := 360) (q := 2250) (by norm_num) (by norm_num) hbxyy))
          (isIntMult_div (d := 720) (q := 1125) (by norm_num) (by norm_num) hbyyy))
        (isIntMult_div (d := 1440) (q := 16875) (by norm_num) (by norm_num) hyxxx))
      (isIntMult_div (d := 360) (q := 67500) (by norm_num) (by norm_num) hyyxx))
    (isIntMult_div (d := 1440) (q := 16875) (by norm_num) (by norm_num) hyyyx)

abbrev Γ := {x : E 7 // IsLat x}

instance : One Γ := ⟨⟨0, isIntMult_zero 30⟩⟩
instance : Mul Γ := ⟨fun a b ↦ ⟨bch a.1 b.1, isLat_bch a.2 b.2⟩⟩
instance : Inv Γ := ⟨fun a ↦ ⟨-a.1, isIntMult_neg a.2⟩⟩

@[simp] lemma gam_one_val : (1 : Γ).1 = 0 := rfl
@[simp] lemma gam_mul_val (a b : Γ) : (a * b).1 = bch a.1 b.1 := rfl
@[simp] lemma gam_inv_val (a : Γ) : a⁻¹.1 = -a.1 := rfl

instance : Group Γ where
  mul_assoc a b c := Subtype.ext (bch_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (bch_zero_left a.1)
  mul_one a := Subtype.ext (bch_zero_right a.1)
  inv_mul_cancel a := Subtype.ext (bch_neg_self a.1)

lemma gam_zpow_val (a : Γ) (m : ℤ) : (a ^ m).1 = (m : ℝ) • a.1 := by
  have hnat (n : ℕ) : (a ^ n).1 = (n : ℝ) • a.1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, gam_mul_val, ih]
      have h := bch_smul_self (k : ℝ) 1 a.1
      rw [one_smul] at h
      rw [h]; push_cast; rfl
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, gam_inv_val, hnat (n + 1)]
    push_cast; rw [← neg_smul]

def gen (i : Fin 7) : Γ := ⟨(30 : ℝ) • B 7 i, fun j ↦ by
  by_cases h : i = j
  · subst h; exact ⟨1, by simp [basis_apply]⟩
  · exact ⟨0, by simp [basis_apply, h]⟩⟩

/-! ### Malcev Extension Theorem -/

set_option maxHeartbeats 800000 in
lemma malcev_ext (φ : Γ →* Γ) :
    ∃ L : E 7 →ₗ[ℝ] E 7,
      (∀ x y, L (br x y) = br (L x) (L y)) ∧
      (∀ γ : Γ, L γ.1 = (φ γ).1) ∧
      (L.det = 0 ∨ L.det = 1) ∧
      (L.det = 1 → ∀ γ : Γ, ∃ δ : Γ, L δ.1 = γ.1) := by
  let L : E 7 →ₗ[ℝ] E 7 := (B 7).constr ℝ (fun i ↦ (1 / 30 : ℝ) • (φ (gen i)).1)
  have hLgen (i : Fin 7) : L (gen i).1 = (φ (gen i)).1 := by
    change L ((30 : ℝ) • B 7 i) = (φ (gen i)).1
    rw [map_smul, Module.Basis.constr_basis, smul_smul]
    norm_num
  let InV (k : ℕ) (x : E 7) : Prop := ∀ j : Fin 7, j.val < k → x j = 0
  have hbrV {k : ℕ} {x y : E 7} (hx : InV k x) (hy : InV k y) : InV (k + 1) (br x y) := by
    intro j hj
    have hz : br x y j = br 0 0 j := by
      apply br_coord_indep
      · intro r hr; simp [hx r (by omega)]
      · intro r hr; simp [hy r (by omega)]
    rw [hz, br_zero_left]; rfl
  have hbchV {k : ℕ} {x y : E 7} (hx : InV k x) (hy : InV k y) : InV k (bch x y) := by
    intro j hj
    have h := bch_coord_indep (i := j) (x₁ := x) (x₂ := 0) (y₁ := y) (y₂ := 0)
      (fun r hr ↦ by simp [hx r (by omega)]) (fun r hr ↦ by simp [hy r (by omega)])
    rw [bch_zero_left] at h
    have hx0 := hx j hj
    have hy0 := hy j hj
    simp only [PiLp.zero_apply, sub_zero] at h
    linarith
  have hcommV {k : ℕ} {x y : E 7} (hx : InV k x) (hy : InV k y) : InV (k + 1) (comm x y) := by
    intro j hj
    by_cases hjk : j.val < k
    · exact hbchV (hbchV hx hy) (hbchV (fun r hr ↦ by simp [hx r hr]) (fun r hr ↦ by simp [hy r hr])) j hjk
    · have hjeq : j.val = k := by omega
      have h1 := bch_coord_indep (i := j) (x₁ := x) (x₂ := 0) (y₁ := y) (y₂ := 0)
        (fun r hr ↦ by simp [hx r (by omega)]) (fun r hr ↦ by simp [hy r (by omega)])
      have h2 := bch_coord_indep (i := j) (x₁ := -x) (x₂ := 0) (y₁ := -y) (y₂ := 0)
        (fun r hr ↦ by simp [hx r (by omega)]) (fun r hr ↦ by simp [hy r (by omega)])
      have h3 := bch_coord_indep (i := j) (x₁ := bch x y) (x₂ := 0) (y₁ := bch (-x) (-y)) (y₂ := 0)
        (fun r hr ↦ by
          have hrk : r.val < k := by omega
          exact hbchV hx hy r hrk)
        (fun r hr ↦ by
          have hrk : r.val < k := by omega
          exact hbchV (fun s hs ↦ by simp [hx s hs]) (fun s hs ↦ by simp [hy s hs]) r hrk)
      rw [bch_zero_left] at h1 h2 h3
      simp only [PiLp.zero_apply, PiLp.neg_apply, sub_zero] at h1 h2 h3
      change bch (bch x y) (bch (-x) (-y)) j = 0
      linarith
  have hind : ∀ d : ℕ, d ≤ 7 →
      (∀ x y : E 7, InV (7 - d) x → InV (7 - d) y → L (br x y) = br (L x) (L y)) ∧
      (∀ γ : Γ, InV (7 - d) γ.1 → L γ.1 = (φ γ).1) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨fun x y hx hy ↦ ?_, fun γ hγ ↦ ?_⟩
      · have hx0 : x = 0 := by ext i; exact hx i i.isLt
        have hy0 : y = 0 := by ext i; exact hy i i.isLt
        simp [hx0, hy0, br_zero_left]
      · have hγ0 : γ = 1 := Subtype.ext (by ext i; exact hγ i i.isLt)
        simp [hγ0]
    | succ d ih =>
      obtain ⟨ih_br, ih_phi⟩ := ih (by omega)
      set k : ℕ := 7 - (d + 1) with hk_def
      have hk_lt : k < 7 := by omega
      have hk_succ : 7 - d = k + 1 := by omega
      rw [hk_succ] at ih_br ih_phi
      let fk : Fin 7 := ⟨k, hk_lt⟩
      have hfk_val : fk.val = k := rfl
      have hbr_gen : ∀ fi : Fin 7, k < fi.val →
          L (br (gen fk).1 (gen fi).1) = br (L (gen fk).1) (L (gen fi).1) := by
        intro fi hfi
        have hcomm_eq (m : ℤ) : L (comm ((m : ℝ) • (gen fk).1) ((m : ℝ) • (gen fi).1)) =
            comm ((m : ℝ) • L (gen fk).1) ((m : ℝ) • L (gen fi).1) := by
          let g1 : Γ := gen fk ^ m
          let g2 : Γ := gen fi ^ m
          let gc : Γ := (g1 * g2) * (g1⁻¹ * g2⁻¹)
          have hgc_val : gc.1 = comm ((m : ℝ) • (gen fk).1) ((m : ℝ) • (gen fi).1) := by
            simp only [gc, g1, g2, comm, gam_mul_val, gam_inv_val, gam_zpow_val]
          have hgc_V : InV (k + 1) gc.1 := by
            rw [hgc_val]
            apply hcommV
            · intro j hj
              have hne : fk ≠ j := fun h ↦ by rw [← h, hfk_val] at hj; omega
              simp [gen, basis_apply, hne]
            · intro j hj
              have hne : fi ≠ j := fun h ↦ by rw [← h] at hj; omega
              simp [gen, basis_apply, hne]
          rw [← hgc_val, ih_phi gc hgc_V]
          have hφc : φ gc = (φ (gen fk) ^ m * φ (gen fi) ^ m) * ((φ (gen fk) ^ m)⁻¹ * (φ (gen fi) ^ m)⁻¹) := by
            simp only [gc, g1, g2, map_mul, map_inv, map_zpow]
          rw [hφc]
          simp only [comm, gam_mul_val, gam_inv_val, gam_zpow_val, hLgen]
        have hrec1 := comm_recovery (gen fk).1 (gen fi).1
        have hrec2 := comm_recovery (L (gen fk).1) (L (gen fi).1)
        dsimp only at hrec1 hrec2
        rw [hrec1, hrec2]
        simp only [map_add, map_sub, map_smul]
        have heq1 := hcomm_eq 1
        have heqm1 := hcomm_eq (-1)
        have heq2 := hcomm_eq 2
        have heqm2 := hcomm_eq (-2)
        have heq3 := hcomm_eq 3
        have heqm3 := hcomm_eq (-3)
        push_cast at heq1 heqm1 heq2 heqm2 heq3 heqm3
        rw [heq1, heqm1, heq2, heqm2, heq3, heqm3]
      have hbr_k : ∀ x y : E 7, InV k x → InV k y → L (br x y) = br (L x) (L y) := by
        have hdecomp (z : E 7) (hz : InV k z) :
            z = (z fk / 30) • (gen fk).1 + (z - (z fk / 30) • (gen fk).1) ∧
            InV (k + 1) (z - (z fk / 30) • (gen fk).1) := by
          refine ⟨by abel, fun j hj ↦ ?_⟩
          by_cases hjk : j.val < k
          · have hne : fk ≠ j := fun h ↦ by rw [← h, hfk_val] at hjk; omega
            simp [hz j hjk, gen, basis_apply, hne]
          · have hjeq : j = fk := Fin.ext (by rw [hfk_val]; omega)
            subst hjeq
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gen, basis_apply, ↓reduceIte]
            ring
        have hbr_fk_V (w : E 7) (hw : InV (k + 1) w) :
            L (br (gen fk).1 w) = br (L (gen fk).1) (L w) := by
          have hw_sum : w = ∑ i : Fin 7, (if k < i.val then (w i / 30) • (gen i).1 else 0) := by
            ext j
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            rw [Finset.sum_eq_single j]
            · split_ifs with hkj
              · simp only [PiLp.smul_apply, smul_eq_mul, gen, basis_apply, ↓reduceIte]; ring
              · exact hw j (by omega)
            · intro i _ hij
              split_ifs
              · simp only [PiLp.smul_apply, smul_eq_mul, gen, basis_apply, hij, ↓reduceIte]; ring
              · rfl
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hw_sum]
          have hsum_br : ∀ s : Finset (Fin 7),
              L (br (gen fk).1 (∑ i ∈ s, if k < i.val then (w i / 30) • (gen i).1 else 0)) =
              br (L (gen fk).1) (L (∑ i ∈ s, if k < i.val then (w i / 30) • (gen i).1 else 0)) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp [br_zero_right]
            | cons a s' ha ihs =>
              simp only [Finset.sum_cons]
              rw [br_add_right, map_add, map_add, br_add_right, ihs]
              congr 1
              split_ifs with hka
              · rw [br_smul_right, map_smul, map_smul, br_smul_right, hbr_gen a hka]
              · simp [br_zero_right]
          exact hsum_br Finset.univ
        intro x y hx hy
        obtain ⟨hx_eq, hx'⟩ := hdecomp x hx
        obtain ⟨hy_eq, hy'⟩ := hdecomp y hy
        set x' := x - (x fk / 30) • (gen fk).1
        set y' := y - (y fk / 30) • (gen fk).1
        conv_lhs => rw [hx_eq, hy_eq]
        conv_rhs => rw [hx_eq, hy_eq]
        simp only [br_add_left, br_add_right, br_smul_left, br_smul_right, br_self,
          map_add, map_smul, smul_zero, add_zero, zero_add]
        rw [hbr_fk_V y' hy', br_skew (gen fk).1 x', br_skew (L (gen fk).1) (L x'),
          map_neg, hbr_fk_V x' hx', ih_br x' y' hx' hy']
      have hbch_k (x y : E 7) (hx : InV k x) (hy : InV k y) :
          L (bch x y) = bch (L x) (L y) := by
        have hstep {u v : E 7} (hu : InV k u) (hv : InV k v) :
            InV k (br u v) ∧ L (br u v) = br (L u) (L v) :=
          ⟨fun j hj ↦ hbrV hu hv j (by omega), hbr_k u v hu hv⟩
        obtain ⟨hb1, lb1⟩ := hstep hx hy
        obtain ⟨hbx, lbx⟩ := hstep hx hb1
        obtain ⟨hby, lby⟩ := hstep hy hb1
        obtain ⟨hbxx, lbxx⟩ := hstep hx hbx
        obtain ⟨hbyx, lbyx⟩ := hstep hy hbx
        obtain ⟨hbyy, lbyy⟩ := hstep hy hby
        obtain ⟨hbxxx, lbxxx⟩ := hstep hx hbxx
        obtain ⟨hbyxx, lbyxx⟩ := hstep hy hbxx
        obtain ⟨_, lbxyx⟩ := hstep hx hbyx
        obtain ⟨hbyyx, lbyyx⟩ := hstep hy hbyx
        obtain ⟨_, lbxyy⟩ := hstep hx hbyy
        obtain ⟨_, lbyyy⟩ := hstep hy hbyy
        obtain ⟨_, lbyxxx⟩ := hstep hy hbxxx
        obtain ⟨_, lbyyxx⟩ := hstep hy hbyxx
        obtain ⟨_, lbyyyx⟩ := hstep hy hbyyx
        rw [bch_eq_raw, bch_eq_raw]
        simp only [bchRaw, map_add, map_sub, map_smul]
        rw [lbyyyx, lbyyxx, lbyxxx, lbyyy, lbxyy, lbyyx, lbxyx, lbyxx, lbxxx, lbyy, lbyx, lbxx, lby, lbx, lb1]
      refine ⟨hbr_k, fun γ hγ ↦ ?_⟩
      obtain ⟨m, hm⟩ := γ.2 fk
      let g0 : Γ := gen fk ^ m
      let w : Γ := g0⁻¹ * γ
      have hg0_V : InV k g0.1 := by
        intro j hj
        have hne : fk ≠ j := fun h ↦ by rw [← h, hfk_val] at hj; omega
        simp [g0, gam_zpow_val, gen, basis_apply, hne]
      have hw_V : InV (k + 1) w.1 := by
        intro j hj
        by_cases hjk : j.val < k
        · exact hbchV (fun r hr ↦ by simp [hg0_V r hr]) hγ j hjk
        · have hjeq : j = fk := Fin.ext (by rw [hfk_val]; omega)
          subst hjeq
          have h := bch_coord_indep (i := fk) (x₁ := -g0.1) (x₂ := 0) (y₁ := γ.1) (y₂ := 0)
            (fun r hr ↦ by simp [hg0_V r (by rw [← hfk_val]; exact hr)])
            (fun r hr ↦ by simp [hγ r (by rw [← hfk_val]; exact hr)])
          rw [bch_zero_left] at h
          simp only [PiLp.zero_apply, PiLp.neg_apply, sub_zero] at h
          change bch (-g0.1) γ.1 fk = 0
          have hg0k : g0.1 fk = 30 * (m : ℝ) := by
            simp only [g0, gam_zpow_val, PiLp.smul_apply, smul_eq_mul, gen, basis_apply, ↓reduceIte]; ring
          push_cast at hm
          linarith
      have hγ_eq : γ = g0 * w := by simp [w]
      rw [hγ_eq, gam_mul_val, map_mul, gam_mul_val]
      change L (bch g0.1 w.1) = bch (φ g0).1 (φ w).1
      rw [hbch_k g0.1 w.1 hg0_V (fun j hj ↦ hw_V j (by omega))]
      rw [ih_phi w hw_V]
      congr 1
      simp only [g0, map_zpow, gam_zpow_val, map_smul, hLgen]
  obtain ⟨hbr_all, hphi_all⟩ := hind 7 le_rfl
  have hLbr : ∀ x y, L (br x y) = br (L x) (L y) :=
    fun x y ↦ hbr_all x y (fun j hj ↦ by omega) (fun j hj ↦ by omega)
  have hLphi : ∀ γ : Γ, L γ.1 = (φ γ).1 :=
    fun γ ↦ hphi_all γ (fun j hj ↦ by omega)
  have hdet := aut_det L hLbr
  refine ⟨L, hLbr, hLphi, hdet, fun hdet1 γ ↦ ?_⟩
  have hAint (i j : Fin 7) : ∃ k : ℤ, L (B 7 j) i = (k : ℝ) := by
    obtain ⟨k, hk⟩ := (φ (gen j)).2 i
    refine ⟨k, ?_⟩
    have h1 : L (B 7 j) = (1 / 30 : ℝ) • (φ (gen j)).1 := by
      change ((B 7).constr ℝ fun t ↦ (1 / 30 : ℝ) • (φ (gen t)).1) (B 7 j) = _
      rw [Module.Basis.constr_basis]
    rw [h1]
    simp only [PiLp.smul_apply, smul_eq_mul, hk]
    push_cast; ring
  choose Az hAz using hAint
  let A : Matrix (Fin 7) (Fin 7) ℤ := fun i j ↦ Az i j
  have hAcast : A.map (Int.cast : ℤ → ℝ) = LinearMap.toMatrix (B 7) (B 7) L := by
    ext i j
    change (Az i j : ℝ) = LinearMap.toMatrix (B 7) (B 7) L i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    exact (hAz i j).symm
  have hAdet : A.det = 1 := by
    have h : ((Int.castRingHom ℝ) A.det) = 1 := by
      rw [RingHom.map_det]
      change (A.map (Int.cast : ℤ → ℝ)).det = 1
      rw [hAcast, LinearMap.det_toMatrix, hdet1]
    simpa using h
  let Bz : Matrix (Fin 7) (Fin 7) ℤ := A.adjugate
  have hAB : A * Bz = 1 := by
    rw [Matrix.mul_adjugate, hAdet, one_smul]
  choose γz hγz using γ.2
  let δz : Fin 7 → ℤ := Bz.mulVec γz
  let δv : E 7 := WithLp.toLp 2 fun i ↦ 30 * (δz i : ℝ)
  have hδlat : IsLat δv := fun i ↦ ⟨δz i, rfl⟩
  refine ⟨⟨δv, hδlat⟩, ?_⟩
  change L δv = γ.1
  have hδsum : δv = ∑ j : Fin 7, (30 * (δz j : ℝ)) • B 7 j := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [δv, basis_apply]
    · intro j _ hji; simp [basis_apply, hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hδsum, map_sum]
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, hAz, hγz]
  have hmul : ∑ j : Fin 7, (Az i j : ℝ) * (δz j : ℝ) = (γz i : ℝ) := by
    have hZ : ∑ j : Fin 7, A i j * δz j = γz i := by
      change (A.mulVec (Bz.mulVec γz)) i = γz i
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    exact_mod_cast hZ
  push_cast
  calc
    ∑ x : Fin 7, 30 * (δz x : ℝ) * (Az i x : ℝ)
        = 30 * ∑ x : Fin 7, (Az i x : ℝ) * (δz x : ℝ) := by rw [Finset.mul_sum]; congr 1; ext x; ring
    _ = 30 * (γz i : ℝ) := by rw [hmul]

/-! ## 5. Fundamental Domain `Q`, Proper Discontinuity, Jacobians = 1 -/

instance : SMul Γ (E 7) := ⟨fun γ x ↦ bch γ.1 x⟩
@[simp] lemma gam_smul_def (γ : Γ) (x : E 7) : γ • x = bch γ.1 x := rfl

instance : MulAction Γ (E 7) where
  one_smul x := bch_zero_left x
  mul_smul a b x := bch_assoc a.1 b.1 x

lemma contDiff_leftMul (a : E 7) : ContDiff ℝ ∞ (fun x : E 7 ↦ bch a x) := by
  have h : (fun x : E 7 ↦ bch a x) = (fun p : E 7 × E 7 ↦ bch p.1 p.2) ∘ (fun x : E 7 ↦ (a, x)) := rfl
  rw [h]
  exact contDiff_bch.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_rightMul (b : E 7) : ContDiff ℝ ∞ (fun x : E 7 ↦ bch x b) := by
  have h : (fun x : E 7 ↦ bch x b) = (fun p : E 7 × E 7 ↦ bch p.1 p.2) ∘ (fun x : E 7 ↦ (x, b)) := rfl
  rw [h]
  exact contDiff_bch.comp (contDiff_id.prodMk contDiff_const)

instance : ContinuousConstSMul Γ (E 7) := ⟨fun γ ↦ (contDiff_leftMul γ.1).continuous⟩

instance : IsCancelSMul Γ (E 7) := isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x h ↦ by
  apply Subtype.ext
  have h1 := congrArg (fun z ↦ bch z (-x)) h
  dsimp only [gam_smul_def] at h1
  rw [bch_assoc, bch_self_neg, bch_zero_right] at h1
  exact h1

instance : ProperlyDiscontinuousSMul Γ (E 7) := by
  rw [properlyDiscontinuousSMul_iff]
  intro K L hK hL
  have hF : Continuous (fun p : E 7 × E 7 ↦ bch p.1 (-p.2)) := by
    have h : (fun p : E 7 × E 7 ↦ bch p.1 (-p.2)) =
        (fun p : E 7 × E 7 ↦ bch p.1 p.2) ∘ (fun p : E 7 × E 7 ↦ (p.1, -p.2)) := rfl
    rw [h]
    exact contDiff_bch.continuous.comp (continuous_fst.prodMk continuous_snd.neg)
  have hcomp : IsCompact ((fun p : E 7 × E 7 ↦ bch p.1 (-p.2)) '' (L ×ˢ K)) :=
    (hL.prod hK).image hF
  obtain ⟨R, hR⟩ := hcomp.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_int_gt (R / 30)
  let coords : Γ → (Fin 7 → ℤ) := fun γ i ↦ (γ.2 i).choose
  have hcinj : Function.Injective coords := by
    intro a b hab
    apply Subtype.ext; ext i
    have ha := (a.2 i).choose_spec
    have hb := (b.2 i).choose_spec
    have hi : coords a i = coords b i := congrFun hab i
    dsimp only [coords] at hi
    rw [ha, hb, hi]
  apply Set.Finite.of_finite_image (f := coords) _ (fun a _ b _ h ↦ hcinj h)
  apply (Set.finite_Icc (fun _ : Fin 7 ↦ -m) (fun _ ↦ m)).subset
  rintro _ ⟨γ, ⟨_, ⟨x, hx, rfl⟩, hy⟩, rfl⟩
  have hγ_mem : γ.1 ∈ (fun p : E 7 × E 7 ↦ bch p.1 (-p.2)) '' (L ×ˢ K) := by
    refine ⟨(γ • x, x), ⟨hy, hx⟩, ?_⟩
    dsimp only [gam_smul_def]
    rw [bch_assoc, bch_self_neg, bch_zero_right]
  have hnorm : ‖γ.1‖ ≤ R := hR _ hγ_mem
  have hcoord (i : Fin 7) : -m ≤ coords γ i ∧ coords γ i ≤ m := by
    have h1 := (PiLp.norm_apply_le γ.1 i).trans hnorm
    have hspec : γ.1 i = 30 * (coords γ i : ℝ) := by
      have h := (γ.2 i).choose_spec; push_cast at h; exact h
    rw [Real.norm_eq_abs, hspec, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 30)] at h1
    have h2 : |(coords γ i : ℝ)| ≤ m := by linarith
    exact_mod_cast abs_le.mp h2
  exact ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩

lemma det_leftMul (a x : E 7) : J (fun y ↦ bch a y) x = 1 := by
  let f := fun y : E 7 ↦ bch a y
  let D := (fderiv ℝ f x).toLinearMap
  have hcol (i j : Fin 7) (hij : i ≤ j) :
      LinearMap.toMatrix (B 7) (B 7) D i j = if i = j then 1 else 0 := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    let g : ℝ → ℝ := fun t ↦ bch a (x + t • B 7 j) i
    let proj_i : E 7 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hA : HasFDerivAt g ((proj_i.comp (fderiv ℝ f x)).comp
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j))) (0 : ℝ) := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ x + t • B 7 j)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j)) (0 : ℝ) :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const (B 7 j)).const_add x
      have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • B 7 j) := by
        simpa using ((contDiff_leftMul a).differentiable (by simp) x).hasFDerivAt
      exact (proj_i.hasFDerivAt.comp _ h2).comp (0 : ℝ) h1
    have hg : g = fun t : ℝ ↦ bch a x i + t * (if i = j then 1 else 0) := by
      funext t
      have hind := bch_coord_indep (i := i) (x₁ := a) (x₂ := a) (y₁ := x + t • B 7 j) (y₂ := x)
        (fun _ _ ↦ rfl) (fun r hr ↦ by
          have hrj : j ≠ r := fun h ↦ by subst h; exact not_lt_of_ge hij hr
          simp [hrj])
      have hadd : (x + t • B 7 j) i = x i + t * (if i = j then 1 else 0) := by
        simp [basis_apply, eq_comm]
      dsimp only [g]; linarith
    set c : ℝ := if i = j then 1 else 0
    have hB : HasFDerivAt g (c • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) := by
      rw [hg]
      have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul c).const_add (bch a x i)
      have heq_f : (fun t : ℝ ↦ bch a x i + t * c) = fun t : ℝ ↦ bch a x i + c * t := by
        funext t; ring
      rw [heq_f]; exact h
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) (hA.unique hB)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      one_smul, mul_one] at heq
    exact heq
  change D.det = 1
  rw [← LinearMap.det_toMatrix (B 7)]
  have hlow : (LinearMap.toMatrix (B 7) (B 7) D).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    exact (hcol i j (le_of_lt hij')).trans (if_neg (ne_of_lt hij'))
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  apply Finset.prod_eq_one
  intro i _
  exact (hcol i i le_rfl).trans (if_pos rfl)

lemma det_rightMul (b x : E 7) : J (fun y ↦ bch y b) x = 1 := by
  let f := fun y : E 7 ↦ bch y b
  let D := (fderiv ℝ f x).toLinearMap
  have hcol (i j : Fin 7) (hij : i ≤ j) :
      LinearMap.toMatrix (B 7) (B 7) D i j = if i = j then 1 else 0 := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    let g : ℝ → ℝ := fun t ↦ bch (x + t • B 7 j) b i
    let proj_i : E 7 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hA : HasFDerivAt g ((proj_i.comp (fderiv ℝ f x)).comp
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j))) (0 : ℝ) := by
      have h1 : HasFDerivAt (fun t : ℝ ↦ x + t • B 7 j)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j)) (0 : ℝ) :=
        ((hasFDerivAt_id (0 : ℝ)).smul_const (B 7 j)).const_add x
      have h2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • B 7 j) := by
        simpa using ((contDiff_rightMul b).differentiable (by simp) x).hasFDerivAt
      exact (proj_i.hasFDerivAt.comp _ h2).comp (0 : ℝ) h1
    have hg : g = fun t : ℝ ↦ bch x b i + t * (if i = j then 1 else 0) := by
      funext t
      have hind := bch_coord_indep (i := i) (x₁ := x + t • B 7 j) (x₂ := x) (y₁ := b) (y₂ := b)
        (fun r hr ↦ by
          have hrj : j ≠ r := fun h ↦ by subst h; exact not_lt_of_ge hij hr
          simp [hrj]) (fun _ _ ↦ rfl)
      have hadd : (x + t • B 7 j) i = x i + t * (if i = j then 1 else 0) := by
        simp [basis_apply, eq_comm]
      dsimp only [g]; linarith
    set c : ℝ := if i = j then 1 else 0
    have hB : HasFDerivAt g (c • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) := by
      rw [hg]
      have h := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul c).const_add (bch x b i)
      have heq_f : (fun t : ℝ ↦ bch x b i + t * c) = fun t : ℝ ↦ bch x b i + c * t := by
        funext t; ring
      rw [heq_f]; exact h
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) (hA.unique hB)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      one_smul, mul_one] at heq
    exact heq
  change D.det = 1
  rw [← LinearMap.det_toMatrix (B 7)]
  have hlow : (LinearMap.toMatrix (B 7) (B 7) D).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    exact (hcol i j (le_of_lt hij')).trans (if_neg (ne_of_lt hij'))
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  apply Finset.prod_eq_one
  intro i _
  exact (hcol i i le_rfl).trans (if_pos rfl)

def Q : Set (E 7) := {x : E 7 | ∀ i : Fin 7, x i ∈ Ico (0 : ℝ) 30}

lemma existsUnique_in_Q (x : E 7) : ∃! γ : Γ, γ • x ∈ Q := by
  have hstep : ∀ k : ℕ, k ≤ 7 →
      ∃ γ : Γ, ∀ i : Fin 7, i.val < k → (γ • x) i ∈ Ico (0 : ℝ) 30 := by
    intro k hk
    induction k with
    | zero => exact ⟨1, fun i hi ↦ by omega⟩
    | succ k ih =>
      obtain ⟨γ, hγ⟩ := ih (by omega)
      let fk : Fin 7 := ⟨k, by omega⟩
      have hfk_val : fk.val = k := rfl
      let y := γ • x
      let m : ℤ := -⌊y fk / 30⌋
      let δ : Γ := gen fk ^ m
      refine ⟨δ * γ, fun i hi ↦ ?_⟩
      have hδ0 : ∀ r : Fin 7, r < fk → δ.1 r = 0 := fun r hr ↦ by
        simp [δ, gam_zpow_val, gen, basis_apply, show fk ≠ r from ne_of_gt hr]
      by_cases hik : i.val < k
      · have hifk : i < fk := by show i.val < fk.val; rw [hfk_val]; exact hik
        have hind := bch_coord_indep (i := i) (x₁ := δ.1) (x₂ := 0) (y₁ := y) (y₂ := y)
          (fun r hr ↦ by simp [hδ0 r (lt_trans hr hifk)]) (fun _ _ ↦ rfl)
        rw [bch_zero_left] at hind
        have hδi : δ.1 i = 0 := hδ0 i hifk
        have heq : ((δ * γ) • x) i = y i := by
          rw [mul_smul, gam_smul_def]; change bch δ.1 y i = y i; simp only [PiLp.zero_apply, sub_zero] at hind; linarith
        rw [heq]; exact hγ i hik
      · have hifk : i = fk := Fin.ext (by rw [hfk_val]; omega)
        subst hifk
        have hind := bch_coord_indep (i := fk) (x₁ := δ.1) (x₂ := 0) (y₁ := y) (y₂ := y)
          (fun r hr ↦ by simp [hδ0 r hr]) (fun _ _ ↦ rfl)
        rw [bch_zero_left] at hind
        have hδk : δ.1 fk = 30 * (m : ℝ) := by
          simp only [δ, gam_zpow_val, PiLp.smul_apply, smul_eq_mul, gen, basis_apply, ↓reduceIte]; ring
        have heq : ((δ * γ) • x) fk = y fk + 30 * (m : ℝ) := by
          rw [mul_smul, gam_smul_def]; change bch δ.1 y fk = _; simp only [PiLp.zero_apply, sub_zero] at hind; linarith
        rw [heq]
        have hfl := Int.floor_le (y fk / 30)
        have hlt := Int.lt_floor_add_one (y fk / 30)
        simp only [m, Int.cast_neg]
        exact ⟨by linarith, by linarith⟩
  obtain ⟨γ, hγ⟩ := hstep 7 le_rfl
  refine ⟨γ, fun i ↦ hγ i i.isLt, fun δ hδ ↦ ?_⟩
  have huniq : ∀ k : ℕ, k ≤ 7 → ∀ i : Fin 7, i.val < k → δ.1 i = γ.1 i := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.val < k
      · exact ih (by omega) i hik
      · have hind := bch_coord_indep (i := i) (x₁ := δ.1) (x₂ := γ.1) (y₁ := x) (y₂ := x)
          (fun r hr ↦ ih (by omega) r (by omega)) (fun _ _ ↦ rfl)
        obtain ⟨a, ha⟩ := δ.2 i
        obtain ⟨b, hb⟩ := γ.2 i
        push_cast at ha hb
        have h1 := hδ i
        have h2 := hγ i i.isLt
        dsimp only [gam_smul_def] at h1 h2
        have hdiff : 30 * ((a : ℝ) - (b : ℝ)) = bch δ.1 x i - bch γ.1 x i := by linarith
        have hlt1 : (a : ℝ) - (b : ℝ) < 1 := by linarith [h1.2, h2.1]
        have hgt1 : (-1 : ℝ) < (a : ℝ) - (b : ℝ) := by linarith [h1.1, h2.2]
        have hab : a = b := by
          have hlt' : a - b < 1 := by exact_mod_cast hlt1
          have hgt' : -1 < a - b := by exact_mod_cast hgt1
          omega
        rw [ha, hb, hab]
  exact Subtype.ext (by ext i; exact huniq 7 le_rfl i i.isLt)


/-! ## 6. Quotient Nilmanifold `M = Γ \ E 7` and Covering `Deck p` -/

abbrev M := Quotient (MulAction.orbitRel Γ (E 7))
def p : E 7 → M := Quotient.mk _

lemma same (x y : E 7) : p x = p y ↔ ∃ γ : Γ, γ • x = y :=
  eq_comm.trans (Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff))

lemma pg (γ : Γ) (x : E 7) : p (γ • x) = p x := ((same x _).mpr ⟨γ, rfl⟩).symm

def Qbar : Set (E 7) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm '' Icc 0 (fun _ ↦ (30 : ℝ))

lemma Qbar_compact : IsCompact Qbar :=
  isCompact_Icc.image (ContinuousLinearEquiv.continuous _)

lemma mem_Qbar_iff (x : E 7) : x ∈ Qbar ↔ ∀ i : Fin 7, x i ∈ Icc (0 : ℝ) 30 := by
  constructor
  · rintro ⟨v, ⟨hv0, hv30⟩, rfl⟩ i
    exact ⟨hv0 i, hv30 i⟩
  · intro hx
    exact ⟨x.ofLp, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩

lemma Q_subset_Qbar : Q ⊆ Qbar := fun x hx ↦
  (mem_Qbar_iff x).mpr fun i ↦ Ico_subset_Icc_self (hx i)

lemma Q_measurable : MeasurableSet Q := by
  have h : Q = ⋂ i : Fin 7, (fun x : E 7 ↦ x i) ⁻¹' Ico (0 : ℝ) 30 := by
    ext x; simp [Q]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj i : E 7 →L[ℝ] ℝ).continuous.measurable

instance : CompactSpace M := by
  have H : p '' Qbar = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨γ, hγ, _⟩ := existsUnique_in_Q x
    exact ⟨γ • x, Q_subset_Qbar hγ, pg γ x⟩
  exact ⟨H ▸ Qbar_compact.image (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := E 7)).isCoveringMap.continuous⟩

lemma deck : Deck p where
  cov := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := E 7)).isCoveringMap
  sur := fun y ↦ Quotient.exists_rep y
  trans x y e := by
    obtain ⟨γ, rfl⟩ := (same x y).mp e
    exact ⟨fun z ↦ γ • z, rfl, pg γ, contDiff_leftMul γ.1, fun z ↦ by
      change 0 < J (fun w ↦ bch γ.1 w) z
      rw [det_leftMul]; norm_num⟩

/-! ## 7. Fundamental Domain Integration Lemmas -/

lemma integrableOn_Q_of_continuous {h : E 7 → ℝ} (hc : Continuous h) :
    IntegrableOn h Q :=
  (hc.continuousOn.integrableOn_compact Qbar_compact).mono_set Q_subset_Qbar

lemma bch_neg_eq (x y : E 7) : -(bch x y) = bch (-y) (-x) := by
  have h1 : bch (bch x y) (bch (-y) (-x)) = 0 := by
    rw [bch_assoc, ← bch_assoc y (-y) (-x), bch_self_neg, bch_zero_left, bch_self_neg]
  have h2 := congrArg (fun z ↦ bch (-(bch x y)) z) h1
  rw [← bch_assoc, bch_neg_self, bch_zero_left, bch_zero_right] at h2
  exact h2.symm

lemma integral_Q_comp_eq (T : E 7 ≃ₜ E 7) (hT : ContDiff ℝ ∞ T)
    (hJ : ∀ x, |J T x| = 1)
    (σ : Γ ≃* Γ) (heq : ∀ (γ : Γ) (x : E 7), T (γ • x) = σ γ • T x)
    {h : E 7 → ℝ} (hc : Continuous h) (hinv : ∀ (γ : Γ) (x : E 7), h (γ • x) = h x) :
    (∫ x in Q, h (T x)) = ∫ x in Q, h x := by
  have hsymm_eq (γ : Γ) (y : E 7) : T.symm (γ • y) = σ.symm γ • T.symm y := by
    apply T.injective
    rw [T.apply_symm_apply, heq, σ.apply_symm_apply, T.apply_symm_apply]
  have hcompT : IsCompact (T '' Qbar) := Qbar_compact.image T.continuous
  have hfin : {γ : Γ | ((fun x ↦ γ • x) '' (T '' Qbar) ∩ Qbar).Nonempty}.Finite :=
    properlyDiscontinuousSMul_iff.mp inferInstance hcompT Qbar_compact
  let F : Finset Γ := hfin.toFinset
  let A : Γ → Set (E 7) := fun γ ↦ Q ∩ (fun x ↦ γ • T x) ⁻¹' Q
  let Bset : Γ → Set (E 7) := fun γ ↦ Q ∩ (fun y ↦ (σ.symm γ)⁻¹ • T.symm y) ⁻¹' Q
  have hA_meas (γ : Γ) : MeasurableSet (A γ) :=
    Q_measurable.inter (Q_measurable.preimage ((contDiff_leftMul γ.1).continuous.comp T.continuous).measurable)
  have hB_meas (γ : Γ) : MeasurableSet (Bset γ) :=
    Q_measurable.inter (Q_measurable.preimage ((contDiff_leftMul ((σ.symm γ)⁻¹).1).continuous.comp T.symm.continuous).measurable)
  have himg (γ : Γ) : (fun x ↦ γ • T x) '' A γ = Bset γ := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxQ, hγTx⟩, rfl⟩
      refine ⟨hγTx, ?_⟩
      change (σ.symm γ)⁻¹ • T.symm (γ • T x) ∈ Q
      rw [hsymm_eq, T.symm_apply_apply, ← mul_smul, inv_mul_cancel, one_smul]
      exact hxQ
    · rintro ⟨hyQ, hxQ⟩
      let x := (σ.symm γ)⁻¹ • T.symm y
      refine ⟨x, ⟨hxQ, ?_⟩, ?_⟩
      · change γ • T ((σ.symm γ)⁻¹ • T.symm y) ∈ Q
        rw [heq, map_inv, σ.apply_symm_apply, T.apply_symm_apply, ← mul_smul, mul_inv_cancel, one_smul]
        exact hyQ
      · change γ • T ((σ.symm γ)⁻¹ • T.symm y) = y
        rw [heq, map_inv, σ.apply_symm_apply, T.apply_symm_apply, ← mul_smul, mul_inv_cancel, one_smul]
  have hA_disj : Set.PairwiseDisjoint (F : Set Γ) A := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((existsUnique_in_Q (T x)).unique hx₁.2 hx₂.2)
  have hB_disj : Set.PairwiseDisjoint (F : Set Γ) Bset := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have heq' : (σ.symm γ₁)⁻¹ = (σ.symm γ₂)⁻¹ :=
      (existsUnique_in_Q (T.symm y)).unique hy₁.2 hy₂.2
    exact hne (σ.symm.injective (inv_injective heq'))
  have hA_union : (⋃ γ ∈ F, A γ) = Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, _, ⟨_, rfl⟩, hx⟩; exact hx.1
    · intro hxQ
      obtain ⟨γ, hγQ, _⟩ := existsUnique_in_Q (T x)
      have hγF : γ ∈ F := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨γ • T x, ⟨⟨T x, ⟨x, Q_subset_Qbar hxQ, rfl⟩, rfl⟩, Q_subset_Qbar hγQ⟩⟩
      exact Set.mem_biUnion hγF ⟨hxQ, hγQ⟩
  have hB_union : (⋃ γ ∈ F, Bset γ) = Q := by
    ext y
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, _, ⟨_, rfl⟩, hy⟩; exact hy.1
    · intro hyQ
      obtain ⟨δ, hδQ, _⟩ := existsUnique_in_Q (T.symm y)
      let γ : Γ := (σ δ)⁻¹
      have hσγ : (σ.symm γ)⁻¹ = δ := by simp [γ]
      have hγF : γ ∈ F := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨y, ⟨⟨T (δ • T.symm y), ⟨δ • T.symm y, Q_subset_Qbar hδQ, rfl⟩, ?_⟩, Q_subset_Qbar hyQ⟩⟩
        dsimp only
        rw [heq, T.apply_symm_apply, ← mul_smul]
        simp [γ]
      exact Set.mem_biUnion hγF ⟨hyQ, by change (σ.symm γ)⁻¹ • T.symm y ∈ Q; rw [hσγ]; exact hδQ⟩
  have hpiece (γ : Γ) : (∫ y in Bset γ, h y) = ∫ x in A γ, h (T x) := by
    rw [← himg γ]
    let Φ := fun x : E 7 ↦ γ • T x
    have hΦ_diff : ∀ x ∈ A γ, HasFDerivWithinAt Φ (fderiv ℝ Φ x) (A γ) x := fun x _ ↦
      (((contDiff_leftMul γ.1).comp hT).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    have hΦ_inj : Set.InjOn Φ (A γ) := fun x₁ _ x₂ _ h12 ↦
      T.injective (IsCancelSMul.left_cancel γ (T x₁) (T x₂) h12)
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume (hA_meas γ) hΦ_diff hΦ_inj h]
    apply MeasureTheory.setIntegral_congr_fun (hA_meas γ)
    intro x _
    have hdet : |(fderiv ℝ Φ x).det| = 1 := by
      have hcomp : fderiv ℝ Φ x = (fderiv ℝ (fun w ↦ bch γ.1 w) (T x)).comp (fderiv ℝ T x) :=
        fderiv_comp x ((contDiff_leftMul γ.1).differentiable (by simp) (T x))
          (hT.differentiable (by simp) x)
      rw [hcomp, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      change |J (fun w ↦ bch γ.1 w) (T x) * J T x| = 1
      rw [det_leftMul, one_mul, hJ x]
    dsimp only
    rw [hdet, one_smul]
    exact hinv γ (T x)
  calc
    (∫ x in Q, h (T x)) = ∫ x in (⋃ γ ∈ F, A γ), h (T x) := by rw [hA_union]
    _ = ∑ γ ∈ F, ∫ x in A γ, h (T x) :=
      MeasureTheory.integral_biUnion_finset F (fun γ _ ↦ hA_meas γ) hA_disj
        (fun γ _ ↦ (integrableOn_Q_of_continuous (hc.comp T.continuous)).mono_set Set.inter_subset_left)
    _ = ∑ γ ∈ F, ∫ y in Bset γ, h y := Finset.sum_congr rfl fun γ _ ↦ (hpiece γ).symm
    _ = ∫ y in (⋃ γ ∈ F, Bset γ), h y :=
      (MeasureTheory.integral_biUnion_finset F (fun γ _ ↦ hB_meas γ) hB_disj
        (fun γ _ ↦ (integrableOn_Q_of_continuous hc).mono_set Set.inter_subset_left)).symm
    _ = ∫ y in Q, h y := by rw [hB_union]

lemma integral_Q_sub_open {U : Set (E 7)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hinj : Set.InjOn p U) {g : E 7 → ℝ} (hgc : Continuous g)
    (hginv : ∀ (γ : Γ) (x : E 7), g (γ • x) = g x) :
    (∫ x in Q ∩ p ⁻¹' (p '' U), g x) = ∫ x in U, g x := by
  have hcompU : IsCompact (closure U) := hUb.isCompact_closure
  have hfin : {γ : Γ | ((fun x ↦ γ • x) '' closure U ∩ Qbar).Nonempty}.Finite :=
    properlyDiscontinuousSMul_iff.mp inferInstance hcompU Qbar_compact
  let F : Finset Γ := hfin.toFinset
  let A : Γ → Set (E 7) := fun γ ↦ U ∩ (fun x ↦ γ • x) ⁻¹' Q
  let Bset : Γ → Set (E 7) := fun γ ↦ Q ∩ (fun y ↦ γ⁻¹ • y) ⁻¹' U
  have hA_meas (γ : Γ) : MeasurableSet (A γ) :=
    hUo.measurableSet.inter (Q_measurable.preimage (contDiff_leftMul γ.1).continuous.measurable)
  have hB_meas (γ : Γ) : MeasurableSet (Bset γ) :=
    Q_measurable.inter (hUo.measurableSet.preimage (contDiff_leftMul γ⁻¹.1).continuous.measurable)
  have himg (γ : Γ) : (fun x ↦ γ • x) '' A γ = Bset γ := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxU, hγxQ⟩, rfl⟩
      refine ⟨hγxQ, ?_⟩
      change γ⁻¹ • (γ • x) ∈ U
      rw [← mul_smul, inv_mul_cancel, one_smul]; exact hxU
    · rintro ⟨hyQ, hU⟩
      refine ⟨γ⁻¹ • y, ⟨hU, ?_⟩, ?_⟩
      · change γ • (γ⁻¹ • y) ∈ Q
        rw [← mul_smul, mul_inv_cancel, one_smul]; exact hyQ
      · change γ • (γ⁻¹ • y) = y
        rw [← mul_smul, mul_inv_cancel, one_smul]
  have hA_disj : Set.PairwiseDisjoint (F : Set Γ) A := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((existsUnique_in_Q x).unique hx₁.2 hx₂.2)
  have hB_disj : Set.PairwiseDisjoint (F : Set Γ) Bset := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hp : p (γ₁⁻¹ • y) = p (γ₂⁻¹ • y) := by rw [pg, pg]
    have heq : γ₁⁻¹ • y = γ₂⁻¹ • y := hinj hy₁.2 hy₂.2 hp
    exact hne (inv_injective (IsCancelSMul.right_cancel γ₁⁻¹ γ₂⁻¹ y heq))
  have hA_union : (⋃ γ ∈ F, A γ) = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, _, ⟨_, rfl⟩, hx⟩; exact hx.1
    · intro hxU
      obtain ⟨γ, hγQ, _⟩ := existsUnique_in_Q x
      have hγF : γ ∈ F := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨γ • x, ⟨⟨x, subset_closure hxU, rfl⟩, Q_subset_Qbar hγQ⟩⟩
      exact Set.mem_biUnion hγF ⟨hxU, hγQ⟩
  have hB_union : (⋃ γ ∈ F, Bset γ) = Q ∩ p ⁻¹' (p '' U) := by
    ext y
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, _, ⟨_, rfl⟩, hyQ, hyU⟩
      exact ⟨hyQ, ⟨γ⁻¹ • y, hyU, pg γ⁻¹ y⟩⟩
    · rintro ⟨hyQ, ⟨u, huU, hpu⟩⟩
      obtain ⟨γ, hγ⟩ := (same u y).mp hpu
      have hγinv : γ⁻¹ • y = u := by rw [← hγ, ← mul_smul, inv_mul_cancel, one_smul]
      have hγF : γ ∈ F := by
        rw [Set.Finite.mem_toFinset]
        exact ⟨y, ⟨⟨u, subset_closure huU, hγ⟩, Q_subset_Qbar hyQ⟩⟩
      exact Set.mem_biUnion hγF ⟨hyQ, by change γ⁻¹ • y ∈ U; rw [hγinv]; exact huU⟩
  have hpiece (γ : Γ) : (∫ y in Bset γ, g y) = ∫ x in A γ, g x := by
    rw [← himg γ]
    have hdiff : ∀ x ∈ A γ, HasFDerivWithinAt (fun z ↦ γ • z) (fderiv ℝ (fun z ↦ γ • z) x) (A γ) x :=
      fun x _ ↦ ((contDiff_leftMul γ.1).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    have hγinj : Set.InjOn (fun z : E 7 ↦ γ • z) (A γ) :=
      fun x₁ _ x₂ _ h12 ↦ IsCancelSMul.left_cancel γ x₁ x₂ h12
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume (hA_meas γ) hdiff hγinj g]
    apply MeasureTheory.setIntegral_congr_fun (hA_meas γ)
    intro x _
    have hdet : |(fderiv ℝ (fun z : E 7 ↦ γ • z) x).det| = 1 := by
      change |J (fun z ↦ bch γ.1 z) x| = 1
      rw [det_leftMul]; norm_num
    dsimp only
    rw [hdet, one_smul, hginv]
  have hintU : IntegrableOn g U :=
    (hgc.continuousOn.integrableOn_compact hcompU).mono_set subset_closure
  calc
    (∫ x in Q ∩ p ⁻¹' (p '' U), g x) = ∫ x in (⋃ γ ∈ F, Bset γ), g x := by rw [hB_union]
    _ = ∑ γ ∈ F, ∫ x in Bset γ, g x :=
      MeasureTheory.integral_biUnion_finset F (fun γ _ ↦ hB_meas γ) hB_disj
        (fun γ _ ↦ (integrableOn_Q_of_continuous hgc).mono_set Set.inter_subset_left)
    _ = ∑ γ ∈ F, ∫ x in A γ, g x := Finset.sum_congr rfl fun γ _ ↦ hpiece γ
    _ = ∫ x in (⋃ γ ∈ F, A γ), g x :=
      (MeasureTheory.integral_biUnion_finset F (fun γ _ ↦ hA_meas γ) hA_disj
        (fun γ _ ↦ hintU.mono_set Set.inter_subset_left)).symm
    _ = ∫ x in U, g x := by rw [hA_union]

/-! ## 8. Left-Invariant Vector Fields `X j`, Divergence-Free Property, and Directional Integral = 0 -/

def dL (x : E 7) : E 7 →L[ℝ] E 7 :=
  (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (x, 0)).comp (ContinuousLinearMap.inr ℝ (E 7) (E 7))

def X (j : Fin 7) (x : E 7) : E 7 := dL x (B 7 j)

lemma dL_eq_fderiv (x : E 7) : dL x = fderiv ℝ (fun y ↦ bch x y) 0 := by
  have h1 : HasFDerivAt (fun y : E 7 ↦ (x, y)) (ContinuousLinearMap.inr ℝ (E 7) (E 7)) 0 :=
    (hasFDerivAt_const x (0 : E 7)).prodMk (hasFDerivAt_id (0 : E 7))
  have h2 : HasFDerivAt (fun q : E 7 × E 7 ↦ bch q.1 q.2)
      (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (x, 0)) (x, 0) :=
    (contDiff_bch.differentiable (by simp) (x, 0)).hasFDerivAt
  exact (h2.comp (0 : E 7) h1).fderiv.symm

lemma contDiff_dL : ContDiff ℝ ∞ dL := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2)) :=
    contDiff_bch.fderiv_right (by simp)
  exact (hfd.comp (contDiff_id.prodMk contDiff_const)).clm_comp contDiff_const

lemma contDiff_X (j : Fin 7) : ContDiff ℝ ∞ (X j) :=
  contDiff_dL.clm_apply contDiff_const

lemma dL_det (x : E 7) : (dL x).toLinearMap.det = 1 := by
  rw [dL_eq_fderiv]; exact det_leftMul x 0

lemma dL_gam (γ : Γ) (x : E 7) :
    dL (γ • x) = (fderiv ℝ (fun z ↦ bch γ.1 z) x).comp (dL x) := by
  rw [dL_eq_fderiv, dL_eq_fderiv]
  have hfun : (fun y ↦ bch (γ • x) y) = (fun z ↦ bch γ.1 z) ∘ (fun y ↦ bch x y) := by
    funext y; exact bch_assoc γ.1 x y
  rw [hfun]
  have h1 := ((contDiff_leftMul γ.1).differentiable (by simp) (bch x 0)).hasFDerivAt
  have h2 := ((contDiff_leftMul x).differentiable (by simp) 0).hasFDerivAt
  have h3 := (h1.comp 0 h2).fderiv
  rw [bch_zero_right] at h3
  exact h3

lemma div_X_eq_zero (i j : Fin 7) (x : E 7) :
    fderiv ℝ (fun z ↦ X j z i) x (B 7 i) = 0 := by
  let proj_i : E 7 →L[ℝ] ℝ := EuclideanSpace.proj i
  have hconst (t : ℝ) : X j (x + t • B 7 i) i = X j x i := by
    have hD (z : E 7) : HasFDerivAt (fun s : ℝ ↦ proj_i (bch z (s • B 7 j)))
        ((proj_i.comp (dL z)).comp (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j))) (0 : ℝ) := by
      have h1 : HasFDerivAt (fun s : ℝ ↦ s • B 7 j)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 j)) (0 : ℝ) :=
        (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (B 7 j)
      have h2 : HasFDerivAt (fun y : E 7 ↦ bch z y) (dL z) ((0 : ℝ) • B 7 j) := by
        rw [zero_smul, dL_eq_fderiv]
        exact ((contDiff_leftMul z).differentiable (by simp) 0).hasFDerivAt
      exact proj_i.hasFDerivAt.comp (0 : ℝ) (h2.comp (0 : ℝ) h1)
    have hshift : (fun s : ℝ ↦ proj_i (bch (x + t • B 7 i) (s • B 7 j))) =
        fun s : ℝ ↦ proj_i (bch x (s • B 7 j)) + t := by
      funext s
      have hind := bch_coord_indep (i := i) (x₁ := x + t • B 7 i) (x₂ := x)
        (y₁ := s • B 7 j) (y₂ := s • B 7 j)
        (fun r hr ↦ by simp [show i ≠ r from ne_of_gt hr]) (fun _ _ ↦ rfl)
      have hadd : (x + t • B 7 i) i = x i + t := by simp [basis_apply]
      change bch (x + t • B 7 i) (s • B 7 j) i = bch x (s • B 7 j) i + t
      linarith
    have hD1 := hD (x + t • B 7 i)
    have hD2 := (hD x).add_const t
    rw [← hshift] at hD2
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) (hD1.unique hD2)
    simpa [X, proj_i] using heq
  have h1 : HasFDerivAt (fun t : ℝ ↦ x + t • B 7 i)
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B 7 i)) (0 : ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (B 7 i)).const_add x
  have h2 : HasFDerivAt (fun z : E 7 ↦ proj_i (X j z))
      (fderiv ℝ (fun z : E 7 ↦ proj_i (X j z)) x) (x + (0 : ℝ) • B 7 i) := by
    rw [zero_smul, add_zero]
    exact ((proj_i.contDiff.comp (contDiff_X j)).differentiable (by simp) x).hasFDerivAt
  have hA := h2.comp (0 : ℝ) h1
  have hB : HasFDerivAt (fun t : ℝ ↦ proj_i (X j (x + t • B 7 i))) (0 : ℝ →L[ℝ] ℝ) (0 : ℝ) := by
    have : (fun t : ℝ ↦ proj_i (X j (x + t • B 7 i))) = fun _ ↦ proj_i (X j x) := funext hconst
    rw [this]; exact hasFDerivAt_const _ _
  have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L (1 : ℝ)) (hA.unique hB)
  simpa [proj_i] using heq

set_option maxHeartbeats 800000 in
lemma integral_Q_deriv_X_eq_zero {h : E 7 → ℝ} (hh : ContDiff ℝ 1 h)
    (hinv : ∀ (γ : Γ) (x : E 7), h (γ • x) = h x) (j : Fin 7) :
    (∫ x in Q, fderiv ℝ h x (X j x)) = 0 := by
  let F : ℝ → E 7 → ℝ := fun s x ↦ h (bch x (s • B 7 j))
  let F' : ℝ → E 7 → ℝ := fun s x ↦
    fderiv ℝ h (bch x (s • B 7 j)) (fderiv ℝ (fun t : ℝ ↦ bch x (t • B 7 j)) s 1)
  have hconst (s : ℝ) : (∫ x in Q, F s x) = ∫ x in Q, h x := by
    let T : E 7 ≃ₜ E 7 := {
      toFun := fun x ↦ bch x (s • B 7 j)
      invFun := fun x ↦ bch x ((-s) • B 7 j)
      left_inv := fun x ↦ by dsimp only; rw [bch_assoc, bch_smul_self, add_neg_cancel, zero_smul, bch_zero_right]
      right_inv := fun x ↦ by dsimp only; rw [bch_assoc, bch_smul_self, neg_add_cancel, zero_smul, bch_zero_right]
      continuous_toFun := (contDiff_rightMul _).continuous
      continuous_invFun := (contDiff_rightMul _).continuous
    }
    exact integral_Q_comp_eq T (contDiff_rightMul _)
      (fun x ↦ by change |J (fun y ↦ bch y (s • B 7 j)) x| = 1; rw [det_rightMul]; norm_num)
      (MulEquiv.refl Γ) (fun γ x ↦ by dsimp only [T]; exact bch_assoc γ.1 x (s • B 7 j)) hh.continuous hinv
  have hF'_cont : Continuous (fun p : E 7 × ℝ ↦
      fderiv ℝ h (bch p.1 (p.2 • B 7 j))
        ((fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (p.1, p.2 • B 7 j)) (0, B 7 j))) := by
    have h1 : Continuous (fun p : E 7 × ℝ ↦ bch p.1 (p.2 • B 7 j)) := by
      have hpair : (fun p : E 7 × ℝ ↦ bch p.1 (p.2 • B 7 j)) =
          (fun q : E 7 × E 7 ↦ bch q.1 q.2) ∘ fun p : E 7 × ℝ ↦ (p.1, p.2 • B 7 j) := rfl
      rw [hpair]
      exact contDiff_bch.continuous.comp (continuous_fst.prodMk (continuous_snd.smul continuous_const))
    have h2 : Continuous (fun p : E 7 × ℝ ↦ fderiv ℝ h (bch p.1 (p.2 • B 7 j))) :=
      (hh.continuous_fderiv one_ne_zero).comp h1
    have h3 : Continuous (fun p : E 7 × ℝ ↦
        (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (p.1, p.2 • B 7 j)) (0, B 7 j)) := by
      have hpair3 : (fun p : E 7 × ℝ ↦ fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (p.1, p.2 • B 7 j)) =
          (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2)) ∘ fun p : E 7 × ℝ ↦ (p.1, p.2 • B 7 j) := rfl
      have hc3 : Continuous (fun p : E 7 × ℝ ↦ fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (p.1, p.2 • B 7 j)) := by
        rw [hpair3]
        exact (contDiff_bch.continuous_fderiv (by simp)).comp
          (continuous_fst.prodMk (continuous_snd.smul continuous_const))
      exact hc3.clm_apply continuous_const
    exact h2.clm_apply h3
  obtain ⟨C, hC⟩ := (Qbar_compact.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  have hderiv_pt (x : E 7) (s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ F t x)
        (fderiv ℝ h (bch x (s • B 7 j))
          ((fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (x, s • B 7 j)) (0, B 7 j))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (x, t • B 7 j)) (0, B 7 j) s :=
      (hasDerivAt_const s x).prodMk (by simpa using (hasDerivAt_id s).smul_const (B 7 j))
    have h2 : HasFDerivAt (fun q : E 7 × E 7 ↦ bch q.1 q.2)
        (fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (x, s • B 7 j)) (x, s • B 7 j) :=
      (contDiff_bch.differentiable (by simp) _).hasFDerivAt
    have h3 : HasFDerivAt h (fderiv ℝ h (bch x (s • B 7 j))) (bch x (s • B 7 j)) :=
      (hh.differentiable one_ne_zero _).hasFDerivAt
    have h12 := h2.comp_hasDerivAt s h1
    have h123 := h3.comp_hasDerivAt s h12
    exact h123
  let G' : ℝ → E 7 → ℝ := fun s x ↦
    fderiv ℝ h (bch x (s • B 7 j))
      ((fderiv ℝ (fun q : E 7 × E 7 ↦ bch q.1 q.2) (x, s • B 7 j)) (0, B 7 j))
  have hvol : MeasureTheory.volume Q < ⊤ :=
    (measure_mono Q_subset_Qbar).trans_lt Qbar_compact.measure_lt_top
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Q) (F := F) (F' := G') (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1)
    (bound := fun _ ↦ C)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun s ↦ (hh.continuous.comp (contDiff_rightMul _).continuous).aestronglyMeasurable)
    (by
      have h0 : F 0 = h := funext fun x ↦ by simp [F, bch_zero_right]
      rw [h0]; exact integrableOn_Q_of_continuous hh.continuous)
    ((hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem Q_measurable] with x hx s hs
      exact hC (x, s) ⟨Q_subset_Qbar hx, Ioo_subset_Icc_self hs⟩)
    (integrableOn_const (hs := hvol.ne))
    (by
      filter_upwards [ae_restrict_mem Q_measurable] with x _ s _
      exact hderiv_pt x s)
  have hD0 : HasDerivAt (fun s : ℝ ↦ ∫ x in Q, F s x) 0 (0 : ℝ) := by
    have : (fun s : ℝ ↦ ∫ x in Q, F s x) = fun _ ↦ ∫ x in Q, h x := funext hconst
    rw [this]; exact hasDerivAt_const _ _
  have heq := hD.2.unique hD0
  have hG0 (x : E 7) : G' 0 x = fderiv ℝ h x (X j x) := by
    simp only [G', zero_smul, bch_zero_right, X, dL]
    rfl
  simpa only [hG0] using heq

/-! ## 9. Cartan Divergence & Homotopy Invariance of `∫_Q ρ̃(H_t) J H_t` -/

lemma alt8_eq_zero (α : E 7 [⋀^Fin 8]→L[ℝ] ℝ) : α = 0 := by
  ext v
  change α v = 0
  have hnd : ¬ LinearIndependent ℝ v := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp [E] at hcard
  rw [Fintype.not_linearIndependent_iff] at hnd
  obtain ⟨c, hsum, i, hi⟩ := hnd
  have hvi : v i = ∑ j ∈ Finset.univ.erase i, (-(c j / c i)) • v j := by
    have h1 : c i • v i + ∑ j ∈ Finset.univ.erase i, c j • v j = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun j ↦ c j • v j) (Finset.mem_univ i)]; exact hsum
    have h2 : c i • v i = -(∑ j ∈ Finset.univ.erase i, c j • v j) := eq_neg_of_add_eq_zero_left h1
    have h3 := congrArg (fun z : E 7 ↦ (c i)⁻¹ • z) h2
    rw [inv_smul_smul₀ hi, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h3
    rw [h3]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, ← neg_smul]; congr 1; ring
  have hv_eq : v = Function.update v i (v i) := (Function.update_eq_self i v).symm
  rw [hv_eq, hvi]
  change α.toAlternatingMap (Function.update v i (∑ j ∈ Finset.univ.erase i, (-(c j / c i)) • v j)) = 0
  rw [α.toAlternatingMap.map_update_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [α.toAlternatingMap.map_update_smul]
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hz : α (Function.update v i (v j)) = 0 :=
    α.map_eq_zero_of_eq _ (by simp [Function.update_of_ne hne]) hne.symm
  change -(c j / c i) * α (Function.update v i (v j)) = 0
  rw [hz, mul_zero]

lemma contDiff_matrix_det {k : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : Z → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun z ↦ M z i j)) :
    ContDiff ℝ ∞ (fun z ↦ (M z).det) := by
  have h : (fun z ↦ (M z).det) = fun z ↦ ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M z (σ i) i := by
    funext z; rw [Matrix.det_apply]
    apply Finset.sum_congr rfl; intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin k), ContDiff ℝ ∞ (fun z ↦ ∏ i ∈ s, M z (σ i) i) := fun s ↦
    Finset.induction_on s contDiff_const fun a t ha ih ↦ by
      have heq : (fun z ↦ ∏ i ∈ insert a t, M z (σ i) i) = fun z ↦ M z (σ a) a * ∏ i ∈ t, M z (σ i) i := by
        funext z; exact Finset.prod_insert ha
      rw [heq]; exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiff_matrix_adjugate {k : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : Z → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ (fun z ↦ M z i j)) (i j : Fin k) :
    ContDiff ℝ ∞ (fun z ↦ (M z).adjugate i j) := by
  have h : (fun z ↦ (M z).adjugate i j) = fun z ↦ ((M z).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext z; exact Matrix.adjugate_apply (M z) i j
  rw [h]
  apply contDiff_matrix_det
  intro r c
  by_cases hr : r = j
  · subst hr
    have hconst : (fun z ↦ ((M z).updateRow r (Pi.single i (1 : ℝ))) r c) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin k → ℝ) c := by
      funext z; simp [Matrix.updateRow_self]
    rw [hconst]; exact contDiff_const
  · have hsame : (fun z ↦ ((M z).updateRow j (Pi.single i (1 : ℝ))) r c) = fun z ↦ M z r c := by
      funext z; simp [Matrix.updateRow_ne hr]
    rw [hsame]; exact hM r c

lemma vol7_removeNth_eq_adjugate (A : E 7 →ₗ[ℝ] E 7) (w : E 7) (i : Fin 7) :
    (-1 : ℝ) ^ i.val * vol 7 (fun j : Fin 7 ↦
      if h : j.val < 6 then A (B 7 (i.succAbove ⟨j.val, h⟩)) else w) =
    ((LinearMap.toMatrix (B 7) (B 7) A).adjugate.mulVec (fun r ↦ w r)) i := by
  let M : Matrix (Fin 7) (Fin 7) ℝ := LinearMap.toMatrix (B 7) (B 7) A
  have hM (r c : Fin 7) : M r c = A (B 7 c) r := by
    simp [M, LinearMap.toMatrix_apply, B, EuclideanSpace.basisFun_repr]
  let σ : Equiv.Perm (Fin 7) := match i.val with
    | 0 => Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6
    | 1 => Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6
    | 2 => Equiv.swap 2 3 * Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6
    | 3 => Equiv.swap 3 4 * Equiv.swap 4 5 * Equiv.swap 5 6
    | 4 => Equiv.swap 4 5 * Equiv.swap 5 6
    | 5 => Equiv.swap 5 6
    | _ => 1
  have hσ_app (j : Fin 7) : σ j = if h : j.val < 6 then i.succAbove ⟨j.val, h⟩ else i := by
    fin_cases i <;> fin_cases j <;> decide
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℝ) = (-1 : ℝ) ^ i.val := by
    have sw : ∀ a b : Fin 7, a ≠ b → Equiv.Perm.sign (Equiv.swap a b) = -1 := fun _ _ h ↦ Equiv.Perm.sign_swap h
    fin_cases i <;>
      (simp [σ, map_mul, sw 0 1 (by decide), sw 1 2 (by decide), sw 2 3 (by decide),
        sw 3 4 (by decide), sw 4 5 (by decide), sw 5 6 (by decide)] <;> norm_num)
  let v : Fin 7 → E 7 := Function.update (fun c ↦ A (B 7 c)) i w
  have hcomp : (fun j : Fin 7 ↦ if h : j.val < 6 then A (B 7 (i.succAbove ⟨j.val, h⟩)) else w) =
      v ∘ σ := by
    funext j
    simp only [Function.comp_apply, hσ_app, v]
    by_cases hj : j.val < 6
    · simp only [hj, ↓reduceDIte]
      rw [Function.update_of_ne (Fin.succAbove_ne i ⟨j.val, hj⟩)]
    · simp only [hj, ↓reduceDIte, Function.update_self]
  rw [hcomp]
  have hperm : vol 7 (v ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * vol 7 v := by
    have h := (B 7).det.map_perm v σ
    change (B 7).det (v ∘ σ) = _
    rw [h, Units.smul_def, zsmul_eq_mul]; rfl
  rw [hperm, hsign, ← mul_assoc, ← pow_add, show i.val + i.val = 2 * i.val by omega,
    pow_mul, neg_one_sq, one_pow, one_mul]
  -- Now vol 7 v = (M.updateCol i w).det = (M.adjugate.mulVec w) i!
  have hvol_det : vol 7 v = (M.updateCol i (fun r ↦ w r)).det := by
    change (B 7).det v = _
    rw [Module.Basis.det_apply]
    congr 1
    ext r c
    change (v c) r = (M.updateCol i (fun r ↦ w r)) r c
    by_cases hc : c = i
    · subst hc; simp [v, Matrix.updateCol_self]
    · simp [v, hc, Matrix.updateCol_ne, hM]
  rw [hvol_det, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]

lemma toMatrix_mulVec_apply (T : E 7 →ₗ[ℝ] E 7) (v : E 7) (r : Fin 7) :
    ((LinearMap.toMatrix (B 7) (B 7) T).mulVec (fun k ↦ v k)) r = (T v) r := by
  have hrepr : (fun k ↦ v k) = ⇑((B 7).repr v) := by
    funext k; simp [B, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [hrepr, LinearMap.toMatrix_mulVec_repr]
  simp [B, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

lemma div_frame_integral_zero {V : E 7 → E 7} (hV : ContDiff ℝ ∞ V)
    (hVgam : ∀ (γ : Γ) (x : E 7), V (γ • x) = (fderiv ℝ (fun z ↦ bch γ.1 z) x) (V x)) :
    (∫ x in Q, ∑ i : Fin 7, fderiv ℝ (fun y ↦ V y i) x (B 7 i)) = 0 := by
  let Mmat : E 7 → Matrix (Fin 7) (Fin 7) ℝ := fun x ↦
    LinearMap.toMatrix (B 7) (B 7) (dL x).toLinearMap
  have hMmat_cd (r c : Fin 7) : ContDiff ℝ ∞ (fun x ↦ Mmat x r c) := by
    have h : (fun x ↦ Mmat x r c) = fun x ↦ (EuclideanSpace.proj r : E 7 →L[ℝ] ℝ) (dL x (B 7 c)) := by
      funext x; simp [Mmat, LinearMap.toMatrix_apply, B, EuclideanSpace.basisFun_repr]
    rw [h]
    exact (EuclideanSpace.proj r : E 7 →L[ℝ] ℝ).contDiff.comp (contDiff_dL.clm_apply contDiff_const)
  have hMmat_det (x : E 7) : (Mmat x).det = 1 := by
    rw [LinearMap.det_toMatrix]; exact dL_det x
  let cf : E 7 → Fin 7 → ℝ := fun x ↦ (Mmat x).adjugate.mulVec (fun r ↦ V x r)
  have hcf_cd (j : Fin 7) : ContDiff ℝ 1 (fun x ↦ cf x j) := by
    have h : (fun x ↦ cf x j) = fun x ↦ ∑ r : Fin 7, (Mmat x).adjugate j r * V x r := by
      funext x; rfl
    rw [h]
    exact (ContDiff.sum fun r _ ↦
      (contDiff_matrix_adjugate hMmat_cd j r).mul
        ((EuclideanSpace.proj r : E 7 →L[ℝ] ℝ).contDiff.comp hV)).of_le (by simp)
  have hcf_inv (γ : Γ) (x : E 7) (j : Fin 7) : cf (γ • x) j = cf x j := by
    let P : Matrix (Fin 7) (Fin 7) ℝ :=
      LinearMap.toMatrix (B 7) (B 7) (fderiv ℝ (fun z ↦ bch γ.1 z) x).toLinearMap
    have hPdet : P.det = 1 := by rw [LinearMap.det_toMatrix]; exact det_leftMul γ.1 x
    have hMgam : Mmat (γ • x) = P * Mmat x := by
      dsimp only [Mmat, P]
      rw [← LinearMap.toMatrix_comp (B 7) (B 7) (B 7)]
      congr 1
      rw [← ContinuousLinearMap.toLinearMap_comp, dL_gam]
    have hVvec : (fun r ↦ V (γ • x) r) = P.mulVec (fun r ↦ V x r) := by
      funext r
      rw [hVgam]
      exact (toMatrix_mulVec_apply _ (V x) r).symm
    change ((Mmat (γ • x)).adjugate.mulVec (fun r ↦ V (γ • x) r)) j = _
    rw [hMgam, Matrix.adjugate_mul_distrib, hVvec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.adjugate_mul, hPdet, one_smul, Matrix.mul_one]
  have hV_expand (x : E 7) (i : Fin 7) : V x i = ∑ j : Fin 7, cf x j * X j x i := by
    have h1 : (Mmat x).mulVec (cf x) = fun r ↦ V x r := by
      dsimp only [cf]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hMmat_det, one_smul, Matrix.one_mulVec]
    have h2 := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct] at h2
    rw [← h2]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
    congr 1
    simp [Mmat, X, LinearMap.toMatrix_apply, B, EuclideanSpace.basisFun_repr]
  have hpoint (x : E 7) :
      (∑ i : Fin 7, fderiv ℝ (fun y ↦ V y i) x (B 7 i)) =
      ∑ j : Fin 7, fderiv ℝ (fun y ↦ cf y j) x (X j x) := by
    have hdiv_i (i : Fin 7) :
        fderiv ℝ (fun y ↦ V y i) x (B 7 i) =
        ∑ j : Fin 7, fderiv ℝ (fun y ↦ cf y j) x (B 7 i) * X j x i := by
      have hfun : (fun y ↦ V y i) = ∑ j : Fin 7, ((fun y : E 7 ↦ cf y j) * (fun y : E 7 ↦ X j y i)) := by
        funext y; simp [hV_expand y i]
      rw [hfun]
      have hx (j : Fin 7) : DifferentiableAt ℝ (fun y : E 7 ↦ X j y i) x :=
        ((EuclideanSpace.proj i : E 7 →L[ℝ] ℝ).contDiff.comp (contDiff_X j)).differentiable (by simp) x
      have hterm_d (j : Fin 7) :=
        (((hcf_cd j).differentiable one_ne_zero x).hasFDerivAt).mul (hx j).hasFDerivAt
      have hsum_d := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm_d j
      rw [hsum_d.fderiv]
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, div_X_eq_zero, mul_zero, zero_add]
      apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hdiv_i]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hXsum : X j x = ∑ i : Fin 7, (X j x i) • B 7 i := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [basis_apply]
      · intro i _ hik; simp [basis_apply, hik]
      · intro h; exact (h (Finset.mem_univ k)).elim
    conv_rhs => rw [hXsum, map_sum]
    apply Finset.sum_congr rfl
    intro i _; rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_finsetSum]
  · exact Finset.sum_eq_zero fun j _ ↦ integral_Q_deriv_X_eq_zero (hcf_cd j) (fun γ y ↦ hcf_inv γ y j) j
  · intro j _
    apply integrableOn_Q_of_continuous
    exact ((hcf_cd j).continuous_fderiv one_ne_zero).clm_apply (contDiff_X j).continuous

def DxH (H : E 7 × ℝ → E 7) (z : E 7 × ℝ) : E 7 →L[ℝ] E 7 :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inl ℝ (E 7) ℝ)

def DtH (H : E 7 × ℝ → E 7) (z : E 7 × ℝ) : E 7 := fderiv ℝ H z (0, 1)

def Amat (H : E 7 × ℝ → E 7) (z : E 7 × ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  LinearMap.toMatrix (B 7) (B 7) (DxH H z).toLinearMap

def Vfield (H : E 7 × ℝ → E 7) (ρ : E 7 → ℝ) (t : ℝ) (x : E 7) : E 7 :=
  ρ (H (x, t)) • WithLp.toLp 2 ((Amat H (x, t)).adjugate.mulVec (fun r ↦ DtH H (x, t) r))

lemma DxH_eq {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H) (x : E 7) (t : ℝ) :
    DxH H (x, t) = fderiv ℝ (fun y ↦ H (y, t)) x := by
  have h1 : HasFDerivAt (fun y : E 7 ↦ (y, t)) (ContinuousLinearMap.inl ℝ (E 7) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h2 := (hH.differentiable (by simp) (x, t)).hasFDerivAt
  exact (h2.comp x h1).fderiv.symm

lemma contDiff_Amat {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H) (r c : Fin 7) :
    ContDiff ℝ ∞ (fun z ↦ Amat H z r c) := by
  have hDx : ContDiff ℝ ∞ (DxH H) := (hH.fderiv_right (by simp)).clm_comp contDiff_const
  have h : (fun z ↦ Amat H z r c) = fun z ↦ (EuclideanSpace.proj r : E 7 →L[ℝ] ℝ) (DxH H z (B 7 c)) := by
    funext z; simp [Amat, LinearMap.toMatrix_apply, B, EuclideanSpace.basisFun_repr]
  rw [h]
  exact (EuclideanSpace.proj r : E 7 →L[ℝ] ℝ).contDiff.comp (hDx.clm_apply contDiff_const)

lemma contDiff_Vfield_pair {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H)
    {ρ : E 7 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (i : Fin 7) :
    ContDiff ℝ ∞ (fun z : E 7 × ℝ ↦ Vfield H ρ z.2 z.1 i) := by
  have hDt : ContDiff ℝ ∞ (DtH H) := (hH.fderiv_right (by simp)).clm_apply contDiff_const
  change ContDiff ℝ ∞ fun z : E 7 × ℝ ↦ ρ (H z) * ∑ k : Fin 7, (Amat H z).adjugate i k * DtH H z k
  exact (hρ.comp hH).mul (ContDiff.sum fun k _ ↦
    (contDiff_matrix_adjugate (contDiff_Amat hH) i k).mul
      ((EuclideanSpace.proj k : E 7 →L[ℝ] ℝ).contDiff.comp hDt))

lemma contDiff_Vfield {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H)
    {ρ : E 7 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (t : ℝ) :
    ContDiff ℝ ∞ (Vfield H ρ t) := by
  apply contDiff_euclidean.mpr
  intro i
  exact (contDiff_Vfield_pair hH hρ i).comp (contDiff_id.prodMk contDiff_const)

lemma cartan_pointwise {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H)
    {ρ : E 7 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : E 7) (t : ℝ) :
    fderiv ℝ (fun z : E 7 × ℝ ↦ ρ (H z) * (Amat H z).det) (x, t) (0, 1) =
    ∑ i : Fin 7, fderiv ℝ (fun y ↦ Vfield H ρ t y i) x (B 7 i) := by
  let Ψ : E 7 × ℝ → ℝ := fun z ↦ ρ (H z) * (Amat H z).det
  let a : E 7 → (E 7 [⋀^Fin 7]→L[ℝ] ℝ) := fun y ↦ ρ y • vol 7
  have ha : Differentiable ℝ a := (hρ.differentiable (by simp)).smul_const (vol 7)
  have hpull := extDeriv_pullback (ha (H (x, t))) (hH.contDiffAt (x := (x, t)))
    (by simp; exact WithTop.coe_le_coe.mpr le_top)
  have ha0 : extDeriv a (H (x, t)) = 0 := alt8_eq_zero _
  rw [ha0] at hpull
  have hzero : extDeriv (fun z : E 7 × ℝ ↦ (a (H z)).compContinuousLinearMap (fderiv ℝ H z)) (x, t) = 0 := by
    ext v; rw [hpull]; rfl
  let W : Fin 8 → E 7 × ℝ := fun k ↦ if h : k.val < 7 then (B 7 ⟨k.val, h⟩, 0) else (0, 1)
  have hd : DifferentiableAt ℝ (fun z : E 7 × ℝ ↦ (a (H z)).compContinuousLinearMap (fderiv ℝ H z)) (x, t) :=
    ((ha (H (x, t))).comp (x, t) (hH.differentiable (by simp) (x, t))).continuousAlternatingMapCompContinuousLinearMap
      ((hH.fderiv_right (by change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero (x, t))
  have h0 := congrArg (fun α : (E 7 × ℝ) [⋀^Fin 8]→L[ℝ] ℝ ↦ α W) hzero
  change extDeriv (fun z : E 7 × ℝ ↦ (a (H z)).compContinuousLinearMap (fderiv ℝ H z)) (x, t) W = 0 at h0
  rw [extDeriv_apply hd, Fin.sum_univ_castSucc] at h0
  have hlast : ((-1 : ℤ) ^ (Fin.last 7).val •
      fderiv ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z ((Fin.last 7).removeNth W j)))
        (x, t) (W (Fin.last 7))) = -(fderiv ℝ Ψ (x, t) (0, 1)) := by
    have hfun : (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z ((Fin.last 7).removeNth W j))) = Ψ := by
      funext z
      have hlast_sa : ∀ j : Fin 7, (Fin.last 7).succAbove j = j.castSucc := by decide
      have hrm (j : Fin 7) : (Fin.last 7).removeNth W j = W j.castSucc := by
        simp only [Fin.removeNth, hlast_sa]
      simp_rw [hrm]
      change ρ (H z) * vol 7 (fun j : Fin 7 ↦ fderiv ℝ H z (W j.castSucc)) = ρ (H z) * (Amat H z).det
      congr 1
      have hW : (fun j : Fin 7 ↦ fderiv ℝ H z (W j.castSucc)) = fun j : Fin 7 ↦ DxH H z (B 7 j) := by
        funext j; simp [W, DxH]
      rw [hW]
      change (B 7).det (⇑(DxH H z).toLinearMap ∘ ⇑(B 7)) = (Amat H z).det
      rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
      dsimp only [Amat]
      rw [LinearMap.det_toMatrix]
    rw [hfun]
    simp [W]
  have hterm (i : Fin 7) :
      ((-1 : ℤ) ^ (i.castSucc).val •
        fderiv ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j)))
          (x, t) (W i.castSucc)) =
      fderiv ℝ (fun y ↦ Vfield H ρ t y i) x (B 7 i) := by
    have hfun : (fun z : E 7 × ℝ ↦ (-1 : ℝ) ^ i.val * (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j))) =
        fun z : E 7 × ℝ ↦ Vfield H ρ z.2 z.1 i := by
      funext z
      change (-1 : ℝ) ^ i.val * (ρ (H z) * vol 7 (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j))) =
        ρ (H z) * ((Amat H z).adjugate.mulVec (fun r ↦ DtH H z r)) i
      rw [mul_left_comm]
      congr 1
      have harg : (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j)) =
          fun j : Fin 7 ↦ if h : j.val < 6 then (DxH H z).toLinearMap (B 7 (i.succAbove ⟨j.val, h⟩)) else DtH H z := by
        funext j
        by_cases hj : j.val < 6
        · let j' : Fin 6 := ⟨j.val, hj⟩
          have hj' : j = j'.castSucc := Fin.ext rfl
          have hcomm : ∀ (a : Fin 7) (b : Fin 6),
              a.castSucc.succAbove b.castSucc = (a.succAbove b).castSucc := by decide
          have hlt : (i.castSucc.succAbove j).val < 7 := by
            rw [hj', hcomm]; exact (i.succAbove j').isLt
          have hidx : (⟨(i.castSucc.succAbove j).val, hlt⟩ : Fin 7) = i.succAbove j' := by
            apply Fin.ext; simp [hj', hcomm]
          simp only [Fin.removeNth, W, hlt, hj, ↓reduceDIte, hidx, DxH]; rfl
        · have hj6 : j = Fin.last 6 := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
          subst hj6
          have hs : i.castSucc.succAbove (Fin.last 6) = Fin.last 7 := by fin_cases i <;> decide
          simp only [hj, ↓reduceDIte, Fin.removeNth, hs]
          simp [W, DtH]
      rw [harg]
      exact vol7_removeNth_eq_adjugate (DxH H z).toLinearMap (DtH H z) i
    have hW_i : W i.castSucc = (B 7 i, 0) := by simp [W, i.isLt]
    rw [hW_i]
    have hcdV := contDiff_Vfield_pair hH hρ i
    have hdiff_i : DifferentiableAt ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j))) (x, t) := by
      have hdiv : (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j))) =
          fun z ↦ (-1 : ℝ) ^ i.val * Vfield H ρ z.2 z.1 i := by
        funext z
        have hz := congrFun hfun z
        have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
          rw [← pow_add, show i.val + i.val = 2 * i.val by omega, pow_mul, neg_one_sq, one_pow]
        calc
          (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j))
              = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * _ := by rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ i.val * ((-1 : ℝ) ^ i.val * _) := by ring
          _ = (-1 : ℝ) ^ i.val * Vfield H ρ z.2 z.1 i := by rw [hz]
      rw [hdiv]
      exact (contDiff_const.mul hcdV).differentiable (by simp) (x, t)
    have hfd_mul : ((-1 : ℤ) ^ (i.castSucc).val •
        fderiv ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j)))
          (x, t) (B 7 i, 0)) =
        fderiv ℝ (fun z : E 7 × ℝ ↦ Vfield H ρ z.2 z.1 i) (x, t) (B 7 i, 0) := by
      rw [← hfun]
      have h := fderiv_const_mul hdiff_i ((-1 : ℝ) ^ i.val)
      have h' := congrArg (fun M : (E 7 × ℝ) →L[ℝ] ℝ ↦ M (B 7 i, 0)) h
      simpa [zsmul_eq_mul] using h'.symm
    rw [hfd_mul]
    have h1 : HasFDerivAt (fun y : E 7 ↦ (y, t)) (ContinuousLinearMap.inl ℝ (E 7) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have h2 := (hcdV.differentiable (by simp) (x, t)).hasFDerivAt
    have hcomp : ((fun z : E 7 × ℝ ↦ Vfield H ρ z.2 z.1 i) ∘ fun y : E 7 ↦ (y, t)) =
        fun y : E 7 ↦ Vfield H ρ t y i := by funext y; rfl
    have h3 := (h2.comp x h1).fderiv
    rw [hcomp] at h3
    exact (congrArg (fun M : E 7 →L[ℝ] ℝ ↦ M (B 7 i)) h3).symm
  change (∑ i : Fin 7, (-1 : ℤ) ^ (i.castSucc).val •
      fderiv ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z (i.castSucc.removeNth W j)))
        (x, t) (W i.castSucc)) +
    ((-1 : ℤ) ^ (Fin.last 7).val •
      fderiv ℝ (fun z : E 7 × ℝ ↦ (a (H z)) (fun j : Fin 7 ↦ fderiv ℝ H z ((Fin.last 7).removeNth W j)))
        (x, t) (W (Fin.last 7))) = 0 at h0
  rw [hlast] at h0
  simp_rw [hterm] at h0
  linarith

lemma Vfield_equivariant {H : E 7 × ℝ → E 7} (hH : ContDiff ℝ ∞ H)
    {ρ : E 7 → ℝ} (hρinv : ∀ (γ : Γ) (y : E 7), ρ (γ • y) = ρ y)
    {ψ : Γ → Γ} (hHgam : ∀ (γ : Γ) (x : E 7) (t : ℝ), H (γ • x, t) = ψ γ • H (x, t))
    (t : ℝ) (γ : Γ) (x : E 7) :
    Vfield H ρ t (γ • x) = (fderiv ℝ (fun z ↦ bch γ.1 z) x) (Vfield H ρ t x) := by
  let P : Matrix (Fin 7) (Fin 7) ℝ :=
    LinearMap.toMatrix (B 7) (B 7) (fderiv ℝ (fun z ↦ bch γ.1 z) x).toLinearMap
  let Qm : Matrix (Fin 7) (Fin 7) ℝ :=
    LinearMap.toMatrix (B 7) (B 7) (fderiv ℝ (fun z ↦ bch (ψ γ).1 z) (H (x, t))).toLinearMap
  have hPdet : P.det = 1 := by rw [LinearMap.det_toMatrix]; exact det_leftMul γ.1 x
  have hQdet : Qm.det = 1 := by rw [LinearMap.det_toMatrix]; exact det_leftMul (ψ γ).1 (H (x, t))
  have hAP : Amat H (γ • x, t) * P = Qm * Amat H (x, t) := by
    dsimp only [Amat, P, Qm]
    rw [← LinearMap.toMatrix_comp (B 7) (B 7) (B 7), ← LinearMap.toMatrix_comp (B 7) (B 7) (B 7)]
    congr 1
    rw [← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp]
    congr 1
    rw [DxH_eq hH, DxH_eq hH]
    have hfun : (fun y ↦ H (γ • y, t)) = (fun z ↦ bch (ψ γ).1 z) ∘ (fun y ↦ H (y, t)) := by
      funext y; exact hHgam γ y t
    have hLHS : fderiv ℝ (fun y ↦ H (γ • y, t)) x =
        (fderiv ℝ (fun y ↦ H (y, t)) (γ • x)).comp (fderiv ℝ (fun z ↦ bch γ.1 z) x) :=
      fderiv_comp x ((hH.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) (γ • x))
        ((contDiff_leftMul γ.1).differentiable (by simp) x)
    have hRHS : fderiv ℝ (fun y ↦ H (γ • y, t)) x =
        (fderiv ℝ (fun z ↦ bch (ψ γ).1 z) (H (x, t))).comp (fderiv ℝ (fun y ↦ H (y, t)) x) := by
      rw [hfun]
      exact fderiv_comp x ((contDiff_leftMul (ψ γ).1).differentiable (by simp) (H (x, t)))
        ((hH.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x)
    exact hLHS.symm.trans hRHS
  have hw_gam : (fun r ↦ DtH H (γ • x, t) r) = Qm.mulVec (fun r ↦ DtH H (x, t) r) := by
    have h1 : DtH H (γ • x, t) = (fderiv ℝ (fun z ↦ bch (ψ γ).1 z) (H (x, t))) (DtH H (x, t)) := by
      have hfun : (fun s : ℝ ↦ H (γ • x, s)) = (fun z ↦ bch (ψ γ).1 z) ∘ (fun s : ℝ ↦ H (x, s)) := by
        funext s; exact hHgam γ x s
      have hDt (y : E 7) : HasFDerivAt (fun s : ℝ ↦ H (y, s))
          ((fderiv ℝ H (y, t)).comp (ContinuousLinearMap.inr ℝ (E 7) ℝ)) t := by
        have ha : HasFDerivAt (fun s : ℝ ↦ (y, s)) (ContinuousLinearMap.inr ℝ (E 7) ℝ) t :=
          (hasFDerivAt_const y t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
        have hb := (hH.differentiable (by simp) (y, t)).hasFDerivAt
        exact hb.comp t ha
      have hL1 := hDt (γ • x)
      have hL2 := (((contDiff_leftMul (ψ γ).1).differentiable (by simp) (H (x, t))).hasFDerivAt).comp t (hDt x)
      rw [← hfun] at hL2
      have heq := congrArg (fun M : ℝ →L[ℝ] E 7 ↦ M (1 : ℝ)) (hL1.unique hL2)
      simpa [DtH] using heq
    funext r
    rw [h1]
    exact (toMatrix_mulVec_apply _ (DtH H (x, t)) r).symm
  have hadj : (Amat H (γ • x, t)).adjugate * Qm = P * (Amat H (x, t)).adjugate := by
    calc
      (Amat H (γ • x, t)).adjugate * Qm
          = (P * P.adjugate) * ((Amat H (γ • x, t)).adjugate * Qm) := by
            rw [Matrix.mul_adjugate, hPdet, one_smul, Matrix.one_mul]
      _ = P * ((P.adjugate * (Amat H (γ • x, t)).adjugate) * Qm) := by simp [Matrix.mul_assoc]
      _ = P * (((Amat H (γ • x, t) * P).adjugate) * Qm) := by rw [Matrix.adjugate_mul_distrib]
      _ = P * (((Qm * Amat H (x, t)).adjugate) * Qm) := by rw [hAP]
      _ = P * ((Amat H (x, t)).adjugate * (Qm.adjugate * Qm)) := by rw [Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
      _ = P * (Amat H (x, t)).adjugate := by rw [Matrix.adjugate_mul, hQdet, one_smul, Matrix.mul_one]
  have hρeq : ρ (H (γ • x, t)) = ρ (H (x, t)) := by
    rw [hHgam]; exact hρinv (ψ γ) (H (x, t))
  ext r
  simp only [Vfield, hρeq, map_smul, PiLp.smul_apply, smul_eq_mul]
  congr 1
  rw [hw_gam, Matrix.mulVec_mulVec, hadj, ← Matrix.mulVec_mulVec]
  exact toMatrix_mulVec_apply _
    (WithLp.toLp 2 ((Amat H (x, t)).adjugate.mulVec (fun k ↦ DtH H (x, t) k))) r

lemma homotopy_integral_eq {F : E 7 → E 7} (hF : ContDiff ℝ ∞ F)
    {L : E 7 →ₗ[ℝ] E 7} (hLbr : ∀ x y, L (br x y) = br (L x) (L y))
    (hFgam : ∀ (γ : Γ) (x : E 7), F (γ • x) = bch (L γ.1) (F x))
    {ρ : E 7 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρinv : ∀ (γ : Γ) (y : E 7), ρ (γ • y) = ρ y)
    (hLlat : ∀ γ : Γ, IsLat (L γ.1)) :
    (∫ x in Q, ρ (F x) * J F x) = ∫ x in Q, ρ (L x) * L.det := by
  let u : E 7 → E 7 := fun x ↦ bch (-(L x)) (F x)
  let H : E 7 × ℝ → E 7 := fun z ↦ bch (L z.1) (z.2 • u z.1)
  have hL_cd : ContDiff ℝ ∞ (fun x : E 7 ↦ L x) := L.toContinuousLinearMap.contDiff
  have hu_cd : ContDiff ℝ ∞ u := by
    have h : u = (fun q : E 7 × E 7 ↦ bch q.1 q.2) ∘ (fun x ↦ (-(L x), F x)) := rfl
    rw [h]; exact contDiff_bch.comp (hL_cd.neg.prodMk hF)
  have hH_cd : ContDiff ℝ ∞ H := by
    have h : H = (fun q : E 7 × E 7 ↦ bch q.1 q.2) ∘ (fun z : E 7 × ℝ ↦ (L z.1, z.2 • u z.1)) := rfl
    rw [h]
    exact contDiff_bch.comp ((hL_cd.comp contDiff_fst).prodMk (contDiff_snd.smul (hu_cd.comp contDiff_fst)))
  have hu_inv (γ : Γ) (x : E 7) : u (γ • x) = u x := by
    dsimp only [u]
    rw [hFgam, gam_smul_def, map_bch L hLbr, bch_neg_eq, bch_assoc,
      ← bch_assoc (-(L γ.1)) (L γ.1) (F x), bch_neg_self, bch_zero_left]
  let ψ : Γ → Γ := fun γ ↦ ⟨L γ.1, hLlat γ⟩
  have hH_gam (γ : Γ) (x : E 7) (t : ℝ) : H (γ • x, t) = ψ γ • H (x, t) := by
    dsimp only [H, ψ]
    rw [hu_inv, gam_smul_def, gam_smul_def, map_bch L hLbr, bch_assoc]
  have hH0 (x : E 7) : H (x, 0) = L x := by simp [H, bch_zero_right]
  have hH1 (x : E 7) : H (x, 1) = F x := by
    simp only [H, u, one_smul]
    rw [← bch_assoc, bch_self_neg, bch_zero_left]
  let Ψ : E 7 × ℝ → ℝ := fun z ↦ ρ (H z) * (Amat H z).det
  have hΨ_cd : ContDiff ℝ ∞ Ψ := (hρ.comp hH_cd).mul (contDiff_matrix_det (contDiff_Amat hH_cd))
  have hdt_int_zero (t : ℝ) : (∫ x in Q, fderiv ℝ Ψ (x, t) (0, 1)) = 0 := by
    have hpt (x : E 7) : fderiv ℝ Ψ (x, t) (0, 1) = ∑ i : Fin 7, fderiv ℝ (fun y ↦ Vfield H ρ t y i) x (B 7 i) :=
      cartan_pointwise hH_cd hρ x t
    simp_rw [hpt]
    exact div_frame_integral_zero (contDiff_Vfield hH_cd hρ t) (Vfield_equivariant hH_cd hρinv hH_gam t)
  have hderiv_I (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ ∫ x in Q, Ψ (x, s)) (∫ x in Q, fderiv ℝ Ψ (x, t) (0, 1)) t := by
    have hcont : Continuous (fun z : E 7 × ℝ ↦ fderiv ℝ Ψ z (0, 1)) :=
      (hΨ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨C, hC⟩ := (Qbar_compact.prod (isCompact_Icc (a := t - 1) (b := t + 1))).exists_bound_of_continuousOn
      hcont.continuousOn
    have hvol : MeasureTheory.volume Q < ⊤ :=
      (measure_mono Q_subset_Qbar).trans_lt Qbar_compact.measure_lt_top
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Q) (F := fun s x ↦ Ψ (x, s))
      (F' := fun s x ↦ fderiv ℝ Ψ (x, s) (0, 1)) (x₀ := t) (s := Ioo (t - 1) (t + 1))
      (bound := fun _ ↦ C)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (.of_forall fun s ↦ (hΨ_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (integrableOn_Q_of_continuous (hΨ_cd.continuous.comp (continuous_id.prodMk continuous_const)))
      ((hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem Q_measurable] with x hx s hs
        exact hC (x, s) ⟨Q_subset_Qbar hx, Ioo_subset_Icc_self hs⟩)
      (integrableOn_const (hs := hvol.ne))
      (by
        filter_upwards [ae_restrict_mem Q_measurable] with x _ s _
        have h1 : HasDerivAt (fun r : ℝ ↦ (x, r)) (0, 1) s :=
          (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
        exact ((hΨ_cd.differentiable (by simp) (x, s)).hasFDerivAt).comp_hasDerivAt s h1)).2
  have hconst_I : (∫ x in Q, Ψ (x, 1)) = ∫ x in Q, Ψ (x, 0) := by
    have h0 : ∀ t : ℝ, deriv (fun s : ℝ ↦ ∫ x in Q, Ψ (x, s)) t = 0 := fun t ↦ by
      rw [(hderiv_I t).deriv, hdt_int_zero]
    exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv_I t).differentiableAt) h0 1 0
  have hΨ1 (x : E 7) : Ψ (x, 1) = ρ (F x) * J F x := by
    simp only [Ψ, hH1]
    congr 1
    rw [Amat, LinearMap.det_toMatrix, DxH_eq hH_cd]
    have hfun : (fun y ↦ H (y, 1)) = F := funext hH1
    rw [hfun]; rfl
  have hΨ0 (x : E 7) : Ψ (x, 0) = ρ (L x) * L.det := by
    simp only [Ψ, hH0]
    congr 1
    rw [Amat, LinearMap.det_toMatrix, DxH_eq hH_cd]
    have hfun : (fun y ↦ H (y, 0)) = fun y ↦ L y := funext hH0
    rw [hfun]
    have hfd : fderiv ℝ (fun y ↦ L y) x = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [hfd]; rfl
  simpa only [hΨ1, hΨ0] using hconst_I

/-! ## 10. Regular Value Degree = Integral, Inflexibility of `Favre.M`, and `OMA.disproof` -/

lemma localSign_lift {f : M → M} {F : E 7 → E 7} (hF : ContDiff ℝ ∞ F)
    (hpF : ∀ x, p (F x) = f (p x)) (x : E 7) :
    letI := deck.cs; letI := deck.mani
    (HasPositiveJacobian 7 M deck.orient f (p x) ↔ 0 < J F x) ∧
    (HasNegativeJacobian 7 M deck.orient f (p x) ↔ J F x < 0) := by
  let := deck.cs
  let := deck.mani
  have hchain (e₁ : OpenPartialHomeomorph M (E 7)) (he₁ : ⇑e₁.symm = p) (hx₁ : p x ∈ e₁.source)
      (e₂ : OpenPartialHomeomorph M (E 7)) (he₂ : ⇑e₂.symm = p) (hx₂ : f (p x) ∈ e₂.source) :
      ∃ c > 0, (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) (e₁ (p x))).toLinearMap.det = c * J F x := by
    obtain ⟨g, hgx, hgp, hgs, hgj⟩ := deck.trans (e₁ (p x)) x (by
      have hleft := e₁.left_inv hx₁; rw [he₁] at hleft; exact hleft)
    have hfg : ∀ z, p (F (g z)) = f (p z) := fun z ↦ by rw [hpF, hgp]
    have hcoord2 : ContDiffAt ℝ ∞ (e₂ ∘ p) (F x) ∧ 0 < J (e₂ ∘ p) (F x) :=
      deck.coord e₂ he₂ (by rw [hpF]; exact hx₂)
    have hEq : e₂ ∘ f ∘ e₁.symm =ᶠ[𝓝 (e₁ (p x))] (e₂ ∘ p) ∘ F ∘ g := by
      apply Filter.EventuallyEq.of_eq
      funext z; simp only [Function.comp_apply, he₁, hfg]
    rw [hEq.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (e₂ ∘ p) (F x) := hcoord2.1.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
    have hd3 : DifferentiableAt ℝ g (e₁ (p x)) := hgs.differentiable (by simp) (e₁ (p x))
    have hfgx : (F ∘ g) (e₁ (p x)) = F x := by simp [hgx]
    have hd23 : DifferentiableAt ℝ (F ∘ g) (e₁ (p x)) :=
      (show DifferentiableAt ℝ F (g (e₁ (p x))) by rw [hgx]; exact hd2).comp (e₁ (p x)) hd3
    have hcomp1 : fderiv ℝ ((e₂ ∘ p) ∘ (F ∘ g)) (e₁ (p x)) =
        (fderiv ℝ (e₂ ∘ p) (F x)).comp (fderiv ℝ (F ∘ g) (e₁ (p x))) := by
      have h := fderiv_comp (e₁ (p x)) (show DifferentiableAt ℝ (e₂ ∘ p) ((F ∘ g) (e₁ (p x))) by rw [hfgx]; exact hd1) hd23
      rw [hfgx] at h; exact h
    have hcomp2 : fderiv ℝ (F ∘ g) (e₁ (p x)) =
        (fderiv ℝ F x).comp (fderiv ℝ g (e₁ (p x))) := by
      have h := fderiv_comp (e₁ (p x)) (show DifferentiableAt ℝ F (g (e₁ (p x))) by rw [hgx]; exact hd2) hd3
      rw [hgx] at h; exact h
    rw [hcomp1, hcomp2, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp]
    refine ⟨J (e₂ ∘ p) (F x) * J g (e₁ (p x)), mul_pos hcoord2.2 (hgj _), ?_⟩
    unfold J; ring
  constructor
  · constructor
    · rintro ⟨e₁, he₁, e₂, he₂, hx₁, hx₂, hpos⟩
      obtain ⟨c, hc, heq⟩ := hchain e₁ he₁ hx₁ e₂ he₂ hx₂
      rw [heq] at hpos
      exact pos_of_mul_pos_right hpos hc.le
    · intro hpos
      obtain ⟨e₁, hx₁, he₁⟩ := deck.chart (p x)
      obtain ⟨e₂, hx₂, he₂⟩ := deck.chart (f (p x))
      obtain ⟨c, hc, heq⟩ := hchain e₁ he₁ hx₁ e₂ he₂ hx₂
      exact ⟨e₁, he₁, e₂, he₂, hx₁, hx₂, by rw [heq]; exact mul_pos hc hpos⟩
  · constructor
    · rintro ⟨e₁, he₁, e₂, he₂, hx₁, hx₂, hneg⟩
      obtain ⟨c, hc, heq⟩ := hchain e₁ he₁ hx₁ e₂ he₂ hx₂
      rw [heq] at hneg
      exact neg_of_mul_neg_right hneg hc.le
    · intro hneg
      obtain ⟨e₁, hx₁, he₁⟩ := deck.chart (p x)
      obtain ⟨e₂, hx₂, he₂⟩ := deck.chart (f (p x))
      obtain ⟨c, hc, heq⟩ := hchain e₁ he₁ hx₁ e₂ he₂ hx₂
      exact ⟨e₁, he₁, e₂, he₂, hx₁, hx₂, by rw [heq]; exact mul_neg_of_pos_of_neg hc hneg⟩

set_option maxHeartbeats 800000 in
lemma inflexible : letI := deck.cs; letI := deck.mani; IsInflexible 7 M deck.orient := by
  classical
  let := deck.cs
  let := deck.mani
  change IsInflexible 7 M deck.orient
  intro f hf d ⟨_, ⟨y₀, hy₀⟩, hdeg⟩
  -- Step 1: Lift f to smooth F : E 7 → E 7
  obtain ⟨z₀, hz₀⟩ := deck.sur y₀
  obtain ⟨F₀, hF₀p⟩ := deck.sur (f (p 0))
  obtain ⟨F_cm, ⟨_, hFp_fun⟩, _⟩ := deck.cov.existsUnique_continuousMap_lifts
    ⟨f ∘ p, hf.continuous.comp deck.cov.continuous⟩ (0 : E 7) F₀ hF₀p
  let F : E 7 → E 7 := F_cm
  have hFp (x : E 7) : p (F x) = f (p x) := congrFun hFp_fun x
  have hF_cd : ContDiff ℝ ∞ F := deck.up F_cm.continuous (by rw [hFp_fun]; exact hf.comp deck.smooth)
  -- Step 2: Extract group homomorphism φ : Γ →* Γ
  have hφ_ex (γ : Γ) : ∃ δ : Γ, ∀ x : E 7, F (γ • x) = δ • F x := by
    obtain ⟨δ, hδ⟩ := (same (F 0) (F (γ • 0))).mp (by rw [hFp, hFp, pg])
    refine ⟨δ, fun x ↦ ?_⟩
    have hfun := deck.cov.eq_of_comp_eq
      (g₁ := fun z : E 7 ↦ F (γ • z)) (g₂ := fun z : E 7 ↦ δ • F z)
      (F_cm.continuous.comp (contDiff_leftMul γ.1).continuous)
      ((contDiff_leftMul δ.1).continuous.comp F_cm.continuous)
      (by funext z; simp only [Function.comp_apply, hFp, pg])
      (0 : E 7) hδ.symm
    exact congrFun hfun x
  choose φ_fun hφ_fun using hφ_ex
  let φ : Γ →* Γ := {
    toFun := φ_fun
    map_one' := IsCancelSMul.right_cancel (φ_fun 1) 1 (F 0) (by
      have h := hφ_fun 1 0; rw [one_smul] at h; rw [one_smul]; exact h.symm)
    map_mul' := fun a b ↦ IsCancelSMul.right_cancel (φ_fun (a * b)) (φ_fun a * φ_fun b) (F 0) (by
      have h1 := hφ_fun (a * b) 0
      have h2 := hφ_fun a (b • 0)
      have h3 := hφ_fun b 0
      rw [mul_smul, h2, h3, ← mul_smul] at h1
      exact h1.symm)
  }
  -- Step 3: Malcev extension L : E 7 →ₗ[ℝ] E 7 with L.det = 0 ∨ L.det = 1
  obtain ⟨L, hLbr, hLphi, hLdet, hLsurj⟩ := malcev_ext φ
  have hFgam (γ : Γ) (x : E 7) : F (γ • x) = bch (L γ.1) (F x) := by
    rw [hLphi]; exact hφ_fun γ x
  have hLlat (γ : Γ) : IsLat (L γ.1) := by rw [hLphi]; exact (φ γ).2
  -- Step 4: Construct regular-value bump ρ̃ with ∫_Q ρ̃ = 1 and ∫_Q ρ̃(F x) J F x = d
  obtain ⟨s, hs_mem, hs_sum⟩ := hdeg y₀ hy₀
  have hlift_w (w : M) : ∃ x : E 7, p x = w := deck.sur w
  choose xw hxw using hlift_w
  -- For each w ∈ s, get γw : Γ with γw • z₀ = F (xw w), and local diffeomorphism neighborhood W_w
  have hW_ex : ∀ w : M, w ∈ s →
      ∃ (γ : Γ) (W : Set (E 7)),
        γ • z₀ = F (xw w) ∧ IsOpen W ∧ Bornology.IsBounded W ∧ xw w ∈ W ∧
        Set.InjOn p W ∧ Set.InjOn F W ∧ IsOpen (F '' W) ∧ Set.InjOn p (F '' W) ∧
        (∀ x ∈ W, 0 < J F x ↔ 0 < J F (xw w)) ∧
        (∀ x ∈ W, J F x < 0 ↔ J F (xw w) < 0) := by
    intro w hw
    have hfw : f w = y₀ := (hs_mem w).mp hw
    have hpF : p z₀ = p (F (xw w)) := by rw [hz₀, hFp, hxw, hfw]
    obtain ⟨γ, hγ⟩ := (same z₀ (F (xw w))).mp hpF
    have hreg : IsRegularPoint 7 M deck.orient f w := hy₀ w hfw
    have hJne : J F (xw w) ≠ 0 := by
      rw [← hxw w] at hreg
      rcases hreg with hp | hn
      · exact ne_of_gt ((localSign_lift hF_cd hFp (xw w)).1.mp hp)
      · exact ne_of_lt ((localSign_lift hF_cd hFp (xw w)).2.mp hn)
    -- Inverse function theorem at xw w!
    let e := ((fderiv ℝ F (xw w)).toLinearMap.equivOfDetNeZero hJne).toContinuousLinearEquiv
    have hfd : HasFDerivAt F (e : E 7 →L[ℝ] E 7) (xw w) :=
      (hF_cd.differentiable (by simp) (xw w)).hasFDerivAt
    have hca := hF_cd.contDiffAt (x := xw w)
    let g := hca.toOpenPartialHomeomorph F hfd (by simp)
    have hsrc : xw w ∈ g.source := hca.mem_toOpenPartialHomeomorph_source hfd (by simp)
    obtain ⟨N₁, hN₁o, hN₁m, hN₁i⟩ := deck.cov.isLocalHomeomorph.isLocallyInjective (xw w)
    obtain ⟨N₂, hN₂o, hN₂m, hN₂i⟩ := deck.cov.isLocalHomeomorph.isLocallyInjective (F (xw w))
    have hJcont : Continuous (J F) :=
      ContinuousLinearMap.continuous_det.comp (hF_cd.continuous_fderiv (by simp))
    let Ssign : Set (E 7) := if 0 < J F (xw w) then {x | 0 < J F x} else {x | J F x < 0}
    have hSsign_o : IsOpen Ssign := by
      dsimp only [Ssign]; split_ifs
      · exact isOpen_lt continuous_const hJcont
      · exact isOpen_lt hJcont continuous_const
    have hSsign_m : xw w ∈ Ssign := by
      dsimp only [Ssign]; split_ifs with hpos
      · exact hpos
      · exact lt_of_le_of_ne (not_lt.mp hpos) hJne
    let W := g.source ∩ N₁ ∩ (F ⁻¹' N₂) ∩ Ssign ∩ Metric.ball (xw w) 1
    have hWo : IsOpen W :=
      (((g.open_source.inter hN₁o).inter (hN₂o.preimage hF_cd.continuous)).inter hSsign_o).inter Metric.isOpen_ball
    have hWm : xw w ∈ W := ⟨⟨⟨⟨hsrc, hN₁m⟩, hN₂m⟩, hSsign_m⟩, Metric.mem_ball_self zero_lt_one⟩
    have hWg : W ⊆ g.source := fun x hx ↦ hx.1.1.1.1
    have hFWo : IsOpen (F '' W) := by
      have heq : F '' W = g.target ∩ g.symm ⁻¹' W := by
        ext y
        constructor
        · rintro ⟨x, hxW, rfl⟩
          have hxg : x ∈ g.source := hWg hxW
          refine ⟨g.map_source hxg, ?_⟩
          change g.symm (g x) ∈ W
          rw [g.left_inv hxg]; exact hxW
        · rintro ⟨hy, hyW⟩
          exact ⟨g.symm y, hyW, g.right_inv hy⟩
      rw [heq]
      exact g.continuousOn_symm.isOpen_inter_preimage g.open_target hWo
    refine ⟨γ, W, hγ, hWo, Metric.isBounded_ball.subset (fun x hx ↦ hx.2), hWm,
      hN₁i.mono (fun x hx ↦ hx.1.1.1.2), g.injOn.mono hWg, hFWo,
      hN₂i.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.1.1.2),
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hxs : x ∈ Ssign := hx.1.2
      dsimp only [Ssign] at hxs
      split_ifs at hxs with hpos
      · exact ⟨fun _ ↦ hpos, fun _ ↦ hxs⟩
      · exact ⟨fun h ↦ (not_lt_of_gt hxs h).elim, fun h ↦ (hpos h).elim⟩
    · have hxs : x ∈ Ssign := hx.1.2
      dsimp only [Ssign] at hxs
      split_ifs at hxs with hpos
      · exact ⟨fun h ↦ (not_lt_of_gt hxs h).elim, fun h ↦ (not_lt_of_gt hpos h).elim⟩
      · exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp hpos) hJne, fun _ ↦ hxs⟩
  -- Find pairwise disjoint open neighborhoods of all w ∈ s in T2Space M!
  have hdisj_M : ∃ D : M → Set M, (∀ w ∈ s, IsOpen (D w) ∧ w ∈ D w) ∧
      Set.PairwiseDisjoint (s : Set M) D := by
    clear hs_mem hs_sum hW_ex
    induction s using Finset.cons_induction with
    | empty => exact ⟨fun _ ↦ ∅, fun _ h ↦ by simp at h, by simp⟩
    | cons a t ha ih =>
      obtain ⟨D₀, hD₀, hdisj₀⟩ := ih
      have hpair : ∀ b ∈ t, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V :=
        fun b hb ↦ t2_separation (fun h ↦ ha (h ▸ hb))
      choose U V hUo hVo haU hbV hUV using hpair
      let Da := ⋂ (b : t), U b.1 b.2
      let D : M → Set M := fun w ↦ if h : w = a then Da else if ht : w ∈ t then D₀ w ∩ V w ht else ∅
      refine ⟨D, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_cons] at hw
        rcases hw with rfl | hwt
        · simp only [D, ↓reduceDIte]
          exact ⟨isOpen_iInter_of_finite fun b ↦ hUo b.1 b.2, Set.mem_iInter.mpr fun b ↦ haU b.1 b.2⟩
        · have hwa : w ≠ a := fun h ↦ ha (h ▸ hwt)
          simp only [D, hwa, hwt, ↓reduceDIte]
          exact ⟨(hD₀ w hwt).1.inter (hVo w hwt), ⟨(hD₀ w hwt).2, hbV w hwt⟩⟩
      · intro w₁ hw₁ w₂ hw₂ hne
        dsimp only [Function.onFun]
        rw [Finset.mem_coe, Finset.mem_cons] at hw₁ hw₂
        rcases hw₁ with h1a | hw₁t <;> rcases hw₂ with h2a | hw₂t
        · exact (hne (h1a.trans h2a.symm)).elim
        · have hne2 : w₂ ≠ a := fun h ↦ ha (h ▸ hw₂t)
          simp only [D, h1a, ↓reduceDIte, hne2, hw₂t]
          exact (hUV w₂ hw₂t).mono (Set.iInter_subset (fun b : t ↦ U b.1 b.2) ⟨w₂, hw₂t⟩) Set.inter_subset_right
        · have hne1 : w₁ ≠ a := fun h ↦ ha (h ▸ hw₁t)
          simp only [D, h2a, ↓reduceDIte, hne1, hw₁t]
          exact (hUV w₁ hw₁t).symm.mono Set.inter_subset_right (Set.iInter_subset (fun b : t ↦ U b.1 b.2) ⟨w₁, hw₁t⟩)
        · have hne1 : w₁ ≠ a := fun h ↦ ha (h ▸ hw₁t)
          have hne2 : w₂ ≠ a := fun h ↦ ha (h ▸ hw₂t)
          simp only [D, hne1, hne2, hw₁t, hw₂t, ↓reduceDIte]
          exact (hdisj₀ hw₁t hw₂t hne).mono Set.inter_subset_left Set.inter_subset_left
  obtain ⟨Dm, hDm, hDm_disj⟩ := hdisj_M
  -- Intersect each W_w with p ⁻¹' (Dm w)
  have hW_clean : ∀ w : M, w ∈ s →
      ∃ (γ : Γ) (W : Set (E 7)),
        γ • z₀ = F (xw w) ∧ IsOpen W ∧ Bornology.IsBounded W ∧ xw w ∈ W ∧
        p '' W ⊆ Dm w ∧ Set.InjOn p W ∧ Set.InjOn F W ∧ IsOpen (F '' W) ∧ Set.InjOn p (F '' W) ∧
        (∀ x ∈ W, 0 < J F x ↔ 0 < J F (xw w)) ∧
        (∀ x ∈ W, J F x < 0 ↔ J F (xw w) < 0) := by
    intro w hw
    obtain ⟨γ, W₀, hγ, hW₀o, hW₀b, hW₀m, hW₀p, hW₀F, hFW₀o, hFW₀p, hpos, hneg⟩ := hW_ex w hw
    -- Use inverse function homeomorphism on W₀ ∩ p ⁻¹' Dm w: F '' (W₀ ∩ p ⁻¹' Dm w) is open!
    let W := W₀ ∩ p ⁻¹' (Dm w)
    have hWo : IsOpen W := hW₀o.inter ((hDm w hw).1.preimage deck.cov.continuous)
    have hWm : xw w ∈ W := ⟨hW₀m, by change p (xw w) ∈ Dm w; rw [hxw]; exact (hDm w hw).2⟩
    -- Prove F '' W is open since F is a local diffeomorphism on W₀!
    have hFWo : IsOpen (F '' W) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hxW, rfl⟩
      have hJne : J F x ≠ 0 := by
        have hJne0 : J F (xw w) ≠ 0 := by
          have hreg := hy₀ w ((hs_mem w).mp hw)
          rw [← hxw w] at hreg
          rcases hreg with hp | hn
          · exact ne_of_gt ((localSign_lift hF_cd hFp (xw w)).1.mp hp)
          · exact ne_of_lt ((localSign_lift hF_cd hFp (xw w)).2.mp hn)
        intro hz
        rcases lt_or_gt_of_ne hJne0 with hn | hp
        · have := (hneg x hxW.1).mpr hn; linarith
        · have := (hpos x hxW.1).mpr hp; linarith
      let e := ((fderiv ℝ F x).toLinearMap.equivOfDetNeZero hJne).toContinuousLinearEquiv
      have hfd : HasFDerivAt F (e : E 7 →L[ℝ] E 7) x := (hF_cd.differentiable (by simp) x).hasFDerivAt
      have hca := hF_cd.contDiffAt (x := x)
      let g := hca.toOpenPartialHomeomorph F hfd (by simp)
      have hxg : x ∈ g.source := hca.mem_toOpenPartialHomeomorph_source hfd (by simp)
      have hopen : IsOpen (g.target ∩ g.symm ⁻¹' (g.source ∩ W)) :=
        g.continuousOn_symm.isOpen_inter_preimage g.open_target (g.open_source.inter hWo)
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨g.map_source hxg, by
        change g.symm (g x) ∈ g.source ∩ W; rw [g.left_inv hxg]; exact ⟨hxg, hxW⟩⟩) ?_
      rintro y ⟨hy, hy'⟩
      exact ⟨g.symm y, hy'.2, g.right_inv hy⟩
    refine ⟨γ, W, hγ, hWo, hW₀b.subset Set.inter_subset_left, hWm,
      by rintro _ ⟨x, hx, rfl⟩; exact hx.2,
      hW₀p.mono Set.inter_subset_left, hW₀F.mono Set.inter_subset_left, hFWo,
      hFW₀p.mono (Set.image_mono Set.inter_subset_left),
      fun x hx ↦ hpos x hx.1, fun x hx ↦ hneg x hx.1⟩
  choose γw Ww hγw hWwo hWwb hWwm hWwD hWwp hWwF hFWwo hFWwp hWwpos hWwneg using hW_clean
  -- Choose open ball V = ball z₀ r around z₀!
  obtain ⟨Nv, hNvo, hNvm, hNvi⟩ := deck.cov.isLocalHomeomorph.isLocallyInjective z₀
  let Kset : Set M := (⋃ w : s, p '' Ww w.1 w.2)ᶜ
  have hKopen : IsOpen (⋃ w : s, p '' Ww w.1 w.2) :=
    isOpen_iUnion fun w ↦ deck.cov.isOpenMap _ (hWwo w.1 w.2)
  have hKcomp : IsCompact Kset := hKopen.isClosed_compl.isCompact
  have hfK_closed : IsClosed (f '' Kset) := (hKcomp.image hf.continuous).isClosed
  have hy₀_not : y₀ ∉ f '' Kset := by
    rintro ⟨w, hwK, hfw⟩
    have hws : w ∈ s := (hs_mem w).mpr hfw
    apply hwK
    exact Set.mem_iUnion.mpr ⟨⟨w, hws⟩, ⟨xw w, hWwm w hws, hxw w⟩⟩
  let O_z₀ : Set (E 7) :=
    Nv ∩ (p ⁻¹' (f '' Kset)ᶜ) ∩ ⋂ (w : s), (fun z ↦ γw w.1 w.2 • z) ⁻¹' (F '' Ww w.1 w.2)
  have hOz₀_open : IsOpen O_z₀ :=
    (hNvo.inter (hfK_closed.isOpen_compl.preimage deck.cov.continuous)).inter
      (isOpen_iInter_of_finite fun w ↦ (hFWwo w.1 w.2).preimage (contDiff_leftMul (γw w.1 w.2).1).continuous)
  have hOz₀_mem : z₀ ∈ O_z₀ := by
    refine ⟨⟨hNvm, by change p z₀ ∉ f '' Kset; rw [hz₀]; exact hy₀_not⟩, Set.mem_iInter.mpr fun w ↦ ?_⟩
    change γw w.1 w.2 • z₀ ∈ F '' Ww w.1 w.2
    rw [hγw w.1 w.2]
    exact ⟨xw w.1, hWwm w.1 w.2, rfl⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hOz₀_open z₀ hOz₀_mem
  let V : Set (E 7) := Metric.ball z₀ r
  have hV_inj : Set.InjOn p V := hNvi.mono fun x hx ↦ (hball hx).1.1
  -- Build smooth bump ρ supported in closedBall z₀ (r/2) ⊂ V with ∫_V ρ = 1!
  let b : ContDiffBump z₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  have hb_pos : 0 < ∫ y, b y := by
    refine b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun y ↦ b.nonneg) (x := z₀) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; norm_num
  let ρ : E 7 → ℝ := fun y ↦ (∫ z, b z)⁻¹ * b y
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul b.contDiff
  have hρ_zero (y : E 7) (hy : y ∉ Metric.ball z₀ (r / 2)) : ρ y = 0 := by
    simp only [ρ, b.zero_of_le_dist (by simpa [Metric.mem_ball, b] using hy), mul_zero]
  have hρ_intV : (∫ y in V, ρ y) = 1 := by
    have hV_eq : (∫ y in V, ρ y) = ∫ y, ρ y := by
      apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact hρ_zero y fun h ↦ hy (Metric.ball_subset_ball (by linarith) h)
    rw [hV_eq]
    simp only [ρ, MeasureTheory.integral_const_mul]
    exact inv_mul_cancel₀ hb_pos.ne'
  -- Periodize ρ to Γ-invariant smooth ρ̃!
  let ρtilde : E 7 → ℝ := fun y ↦
    if h : ∃ γ : Γ, γ • y ∈ V then ρ (h.choose • y) else 0
  have hρt_eq (γ : Γ) (y : E 7) (hy : γ • y ∈ V) : ρtilde y = ρ (γ • y) := by
    have hex : ∃ δ : Γ, δ • y ∈ V := ⟨γ, hy⟩
    simp only [ρtilde, hex, ↓reduceDIte]
    have hsame : hex.choose • y = γ • y := hV_inj hex.choose_spec hy (by rw [pg, pg])
    rw [hsame]
  have hρt_zero (y : E 7) (hy : ∀ γ : Γ, γ • y ∉ V) : ρtilde y = 0 := by
    have hnex : ¬ ∃ γ : Γ, γ • y ∈ V := fun ⟨γ, hγ⟩ ↦ hy γ hγ
    simp only [ρtilde, hnex, ↓reduceDIte]
  have hρt_inv (δ : Γ) (y : E 7) : ρtilde (δ • y) = ρtilde y := by
    by_cases h : ∃ γ : Γ, γ • y ∈ V
    · obtain ⟨γ, hγ⟩ := h
      rw [hρt_eq γ y hγ, hρt_eq (γ * δ⁻¹) (δ • y) (by rw [← mul_smul, inv_mul_cancel_right]; exact hγ)]
      rw [← mul_smul, inv_mul_cancel_right]
    · push Not at h
      rw [hρt_zero y h, hρt_zero (δ • y) (fun γ hγ ↦ h (γ * δ) (by rw [mul_smul]; exact hγ))]
  have hρt_cd : ContDiff ℝ ∞ ρtilde := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases h : ∃ γ : Γ, γ • y ∈ V
    · obtain ⟨γ, hγ⟩ := h
      have hopen : IsOpen ((fun z : E 7 ↦ γ • z) ⁻¹' V) :=
        Metric.isOpen_ball.preimage (contDiff_leftMul γ.1).continuous
      apply ((hρ_cd.comp (contDiff_leftMul γ.1)).contDiffAt (x := y)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hγ] with z hz
      exact hρt_eq γ z hz
    · push Not at h
      -- Show there is an open neighborhood of y disjoint from Γ • closedBall z₀ (r/2)!
      let Kball := Metric.closedBall z₀ (r / 2)
      have hfin_y : {γ : Γ | ((fun z ↦ γ • z) '' Metric.closedBall y 1 ∩ Kball).Nonempty}.Finite :=
        properlyDiscontinuousSMul_iff.mp inferInstance (isCompact_closedBall y 1) (isCompact_closedBall z₀ (r / 2))
      let Ny : Set (E 7) := Metric.ball y 1 ∩ ⋂ (γ : hfin_y.toFinset), (fun z ↦ γ.1 • z) ⁻¹' Kballᶜ
      have hNyo : IsOpen Ny :=
        Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun γ ↦
          Metric.isClosed_closedBall.isOpen_compl.preimage (contDiff_leftMul γ.1.1).continuous)
      have hNym : y ∈ Ny := by
        refine ⟨Metric.mem_ball_self zero_lt_one, Set.mem_iInter.mpr fun γ hyk ↦ ?_⟩
        exact h γ.1 (Metric.closedBall_subset_ball (by linarith) hyk)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hNyo.mem_nhds hNym] with z hz
      by_cases hzV : ∃ γ : Γ, γ • z ∈ V
      · obtain ⟨γ, hγz⟩ := hzV
        rw [hρt_eq γ z hγz]
        apply hρ_zero
        intro hmem
        have hmemK : γ • z ∈ Kball := Metric.ball_subset_closedBall hmem
        have hγfin : γ ∈ hfin_y.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨γ • z, ⟨⟨z, Metric.ball_subset_closedBall hz.1, rfl⟩, hmemK⟩⟩
        exact (Set.mem_iInter.mp hz.2 ⟨γ, hγfin⟩) hmemK
      · push Not at hzV
        exact hρt_zero z hzV
  have hρt_intQ : (∫ y in Q, ρtilde y) = 1 := by
    have hmeasPV : MeasurableSet (Q ∩ p ⁻¹' (p '' V)) :=
      Q_measurable.inter ((deck.cov.isOpenMap V Metric.isOpen_ball).preimage deck.cov.continuous).measurableSet
    have hsupp : (∫ y in Q, ρtilde y) = ∫ y in Q ∩ p ⁻¹' (p '' V), ρtilde y := by
      rw [← MeasureTheory.integral_indicator Q_measurable, ← MeasureTheory.integral_indicator hmeasPV]
      congr 1; funext y
      by_cases hyPV : y ∈ Q ∩ p ⁻¹' (p '' V)
      · rw [Set.indicator_of_mem hyPV.1, Set.indicator_of_mem hyPV]
      · rw [Set.indicator_of_notMem hyPV]
        by_cases hyQ : y ∈ Q
        · rw [Set.indicator_of_mem hyQ]
          apply hρt_zero
          intro γ hγV
          exact hyPV ⟨hyQ, ⟨γ • y, hγV, pg γ y⟩⟩
        · rw [Set.indicator_of_notMem hyQ]
    rw [hsupp, integral_Q_sub_open Metric.isOpen_ball Metric.isBounded_ball hV_inj hρt_cd.continuous hρt_inv]
    have heqV : (∫ y in V, ρtilde y) = ∫ y in V, ρ y := by
      apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro y hy
      have h1y : (1 : Γ) • y ∈ V := by rw [one_smul]; exact hy
      rw [hρt_eq 1 y h1y, one_smul]
    rw [heqV, hρ_intV]
  -- Step 5: Compute ∫_Q ρ̃(F x) J F x = (d : ℝ)!
  let g : E 7 → ℝ := fun x ↦ ρtilde (F x) * J F x
  have hg_cont : Continuous g :=
    (hρt_cd.continuous.comp hF_cd.continuous).mul
      (ContinuousLinearMap.continuous_det.comp (hF_cd.continuous_fderiv (by simp)))
  have hg_inv (γ : Γ) (x : E 7) : g (γ • x) = g x := by
    dsimp only [g]
    have h1 : ρtilde (F (γ • x)) = ρtilde (F x) := by
      rw [hφ_fun]; exact hρt_inv (φ γ) (F x)
    have h2 : J F (γ • x) = J F x := by
      have hfun : (fun z ↦ F (γ • z)) = (fun w ↦ bch (φ γ).1 w) ∘ F := by
        funext z; exact hφ_fun γ z
      have hLHS := fderiv_comp x (hF_cd.differentiable (by simp) (γ • x))
        ((contDiff_leftMul γ.1).differentiable (by simp) x)
      have hRHS : fderiv ℝ (fun z ↦ F (γ • z)) x =
          (fderiv ℝ (fun w ↦ bch (φ γ).1 w) (F x)).comp (fderiv ℝ F x) := by
        rw [hfun]
        exact fderiv_comp x ((contDiff_leftMul (φ γ).1).differentiable (by simp) (F x))
          (hF_cd.differentiable (by simp) x)
      have heq := congrArg (fun M : E 7 →L[ℝ] E 7 ↦ M.toLinearMap.det) (hLHS.symm.trans hRHS)
      simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at heq
      change J F (γ • x) * J (fun z ↦ bch γ.1 z) x = J (fun w ↦ bch (φ γ).1 w) (F x) * J F x at heq
      rw [det_leftMul, det_leftMul, mul_one, one_mul] at heq
      exact heq
    rw [h1, h2]
  -- Define U_w = W_w ∩ F ⁻¹' (γ_w • V) for w ∈ s!
  let Uw : (w : M) → w ∈ s → Set (E 7) := fun w hw ↦
    Ww w hw ∩ F ⁻¹' ((fun z ↦ γw w hw • z) '' V)
  have hUwo (w : M) (hw : w ∈ s) : IsOpen (Uw w hw) := by
    have hγV : IsOpen ((fun z : E 7 ↦ γw w hw • z) '' V) := by
      have heq : (fun z : E 7 ↦ γw w hw • z) '' V = (fun z : E 7 ↦ (γw w hw)⁻¹ • z) ⁻¹' V := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; change (γw w hw)⁻¹ • (γw w hw • z) ∈ V; rw [← mul_smul, inv_mul_cancel, one_smul]; exact hz
        · intro hy; exact ⟨(γw w hw)⁻¹ • y, hy, by dsimp only; rw [← mul_smul, mul_inv_cancel, one_smul]⟩
      rw [heq]; exact Metric.isOpen_ball.preimage (contDiff_leftMul (γw w hw)⁻¹.1).continuous
    exact (hWwo w hw).inter (hγV.preimage hF_cd.continuous)
  have hFUw (w : M) (hw : w ∈ s) : F '' Uw w hw = (fun z ↦ γw w hw • z) '' V := by
    ext y
    constructor
    · rintro ⟨x, ⟨_, hxV⟩, rfl⟩; exact hxV
    · rintro ⟨z, hzV, rfl⟩
      have hmem : γw w hw • z ∈ F '' Ww w hw := Set.mem_iInter.mp (hball hzV).2 ⟨w, hw⟩
      obtain ⟨x, hxW, hFx⟩ := hmem
      exact ⟨x, ⟨hxW, by rw [Set.mem_preimage, hFx]; exact ⟨z, hzV, rfl⟩⟩, hFx⟩
  have hU_int (w : M) (hw : w ∈ s) :
      (∫ x in Uw w hw, g x) = (localSign 7 M deck.orient f w : ℝ) := by
    have hdiff : ∀ x ∈ Uw w hw, HasFDerivWithinAt F (fderiv ℝ F x) (Uw w hw) x := fun x _ ↦
      (hF_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
    have hinjF : Set.InjOn F (Uw w hw) := (hWwF w hw).mono Set.inter_subset_left
    have hV_int : (∫ y in (fun z ↦ γw w hw • z) '' V, ρtilde y) = 1 := by
      have hdL' : ∀ z ∈ V, HasFDerivWithinAt (fun u : E 7 ↦ γw w hw • u)
          (fderiv ℝ (fun u : E 7 ↦ γw w hw • u) z) V z := fun z _ ↦
        ((contDiff_leftMul (γw w hw).1).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
      have hinjL : Set.InjOn (fun u : E 7 ↦ γw w hw • u) V :=
        fun u₁ _ u₂ _ h12 ↦ IsCancelSMul.left_cancel (γw w hw) u₁ u₂ h12
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        Metric.isOpen_ball.measurableSet hdL' hinjL ρtilde]
      have heq : (∫ z in V, |(fderiv ℝ (fun u : E 7 ↦ γw w hw • u) z).det| • ρtilde (γw w hw • z)) =
          ∫ z in V, ρ z := by
        apply MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro z hz
        have hdet : |(fderiv ℝ (fun u : E 7 ↦ γw w hw • u) z).det| = 1 := by
          change |J (fun u ↦ bch (γw w hw).1 u) z| = 1; rw [det_leftMul]; norm_num
        dsimp only
        have h1z : (1 : Γ) • z ∈ V := by rw [one_smul]; exact hz
        rw [hdet, one_smul, hρt_inv, hρt_eq 1 z h1z, one_smul]
      rw [heq, hρ_intV]
    have hreg := hy₀ w ((hs_mem w).mp hw)
    rw [← hxw w] at hreg
    rcases hreg with hpos | hneg
    · have hJpos : 0 < J F (xw w) := (localSign_lift hF_cd hFp (xw w)).1.mp hpos
      have hsign : localSign 7 M deck.orient f w = 1 := by
        rw [← hxw w]; unfold localSign; rw [if_pos hpos]
      rw [hsign, Int.cast_one]
      have heq1 : (∫ x in Uw w hw, g x) = ∫ x in Uw w hw, |(fderiv ℝ F x).det| • ρtilde (F x) := by
        apply MeasureTheory.setIntegral_congr_fun (hUwo w hw).measurableSet
        intro x hx
        have hpx : 0 < J F x := (hWwpos w hw x hx.1).mpr hJpos
        change ρtilde (F x) * J F x = |J F x| * ρtilde (F x)
        rw [abs_of_pos hpx, mul_comm]
      rw [heq1, ← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        (hUwo w hw).measurableSet hdiff hinjF ρtilde, hFUw, hV_int]
    · have hJneg : J F (xw w) < 0 := (localSign_lift hF_cd hFp (xw w)).2.mp hneg
      have hnpos : ¬ HasPositiveJacobian 7 M deck.orient f (p (xw w)) := fun hp ↦
        lt_asymm hJneg ((localSign_lift hF_cd hFp (xw w)).1.mp hp)
      have hsign : localSign 7 M deck.orient f w = -1 := by
        rw [← hxw w]; unfold localSign; rw [if_neg hnpos, if_pos hneg]
      rw [hsign, Int.cast_neg, Int.cast_one]
      have heq1 : (∫ x in Uw w hw, g x) = -(∫ x in Uw w hw, |(fderiv ℝ F x).det| • ρtilde (F x)) := by
        rw [← MeasureTheory.integral_neg]
        apply MeasureTheory.setIntegral_congr_fun (hUwo w hw).measurableSet
        intro x hx
        have hnx : J F x < 0 := (hWwneg w hw x hx.1).mpr hJneg
        change ρtilde (F x) * J F x = -(|J F x| * ρtilde (F x))
        rw [abs_of_neg hnx]; ring
      rw [heq1, ← MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        (hUwo w hw).measurableSet hdiff hinjF ρtilde, hFUw, hV_int]
  -- Support of g is contained in ⋃ w ∈ s, p ⁻¹' (p '' Uw w)!
  let Ssets : M → Set (E 7) := fun w ↦
    if hw : w ∈ s then Q ∩ p ⁻¹' (p '' Uw w hw) else ∅
  have hS_meas (w : M) : MeasurableSet (Ssets w) := by
    dsimp only [Ssets]; split_ifs with hw
    · exact Q_measurable.inter ((deck.cov.isOpenMap _ (hUwo w hw)).preimage deck.cov.continuous).measurableSet
    · exact MeasurableSet.empty
  have hS_disj : Set.PairwiseDisjoint (s : Set M) Ssets := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Ssets, Finset.mem_coe.mp hw₁, Finset.mem_coe.mp hw₂, ↓reduceDIte] at hx₁ hx₂
    have hm₁ : p x ∈ Dm w₁ := hWwD w₁ hw₁ (Set.image_mono Set.inter_subset_left hx₁.2)
    have hm₂ : p x ∈ Dm w₂ := hWwD w₂ hw₂ (Set.image_mono Set.inter_subset_left hx₂.2)
    exact Set.disjoint_left.mp (hDm_disj hw₁ hw₂ hne) hm₁ hm₂
  have hQ_supp (x : E 7) (hxQ : x ∈ Q) (hxU : x ∉ ⋃ w ∈ s, Ssets w) : g x = 0 := by
    dsimp only [g]
    suffices h : ρtilde (F x) = 0 by rw [h, zero_mul]
    apply hρt_zero
    intro γ hγV
    apply hxU
    have hpx_notK : p x ∉ Kset := by
      intro hmemK
      have hfp : p (γ • F x) ∈ f '' Kset := by
        rw [pg, hFp]; exact ⟨p x, hmemK, rfl⟩
      exact (hball hγV).1.2 hfp
    have hpx_in : p x ∈ ⋃ w : s, p '' Ww w.1 w.2 := by
      by_contra hnot; exact hpx_notK hnot
    obtain ⟨⟨w, hw⟩, ⟨u, huW, hpu⟩⟩ := Set.mem_iUnion.mp hpx_in
    -- Show u ∈ Uw w hw using InjOn p (F '' Ww w hw)!
    have hFu_in : F u ∈ (fun z ↦ γw w hw • z) '' V := by
      have hzV : γ • F x ∈ V := hγV
      have hγw_mem : γw w hw • (γ • F x) ∈ F '' Ww w hw := Set.mem_iInter.mp (hball hzV).2 ⟨w, hw⟩
      have hp_eq : p (F u) = p (γw w hw • (γ • F x)) := by
        rw [pg, pg, hFp, hFp, hpu]
      have hFu_eq : F u = γw w hw • (γ • F x) :=
        hFWwp w hw ⟨u, huW, rfl⟩ hγw_mem hp_eq
      exact ⟨γ • F x, hzV, hFu_eq.symm⟩
    have huU : u ∈ Uw w hw := ⟨huW, hFu_in⟩
    refine Set.mem_biUnion hw ?_
    simp only [Ssets, hw, ↓reduceDIte]
    exact ⟨hxQ, ⟨u, huU, hpu⟩⟩
  have hg_int_Q : (∫ x in Q, g x) = (d : ℝ) := by
    have hsub : (⋃ w ∈ s, Ssets w) ⊆ Q := by
      rintro x ⟨_, ⟨w, rfl⟩, _, ⟨hw, rfl⟩, hx⟩
      simp only [Ssets, hw, ↓reduceDIte] at hx; exact hx.1
    have hmeasU : MeasurableSet (⋃ w ∈ s, Ssets w) :=
      Finset.measurableSet_biUnion s fun w _ ↦ hS_meas w
    have hsplit : (∫ x in Q, g x) = ∫ x in (⋃ w ∈ s, Ssets w), g x := by
      rw [← MeasureTheory.integral_indicator Q_measurable, ← MeasureTheory.integral_indicator hmeasU]
      congr 1; funext x
      by_cases hxU : x ∈ ⋃ w ∈ s, Ssets w
      · rw [Set.indicator_of_mem (hsub hxU), Set.indicator_of_mem hxU]
      · rw [Set.indicator_of_notMem hxU]
        by_cases hxQ : x ∈ Q
        · rw [Set.indicator_of_mem hxQ]; exact hQ_supp x hxQ hxU
        · rw [Set.indicator_of_notMem hxQ]
    rw [hsplit, MeasureTheory.integral_biUnion_finset s (fun w _ ↦ hS_meas w) hS_disj
      (fun w _ ↦ (integrableOn_Q_of_continuous hg_cont).mono_set (by
        dsimp only [Ssets]
        by_cases hw : w ∈ s
        · simp only [hw, ↓reduceDIte]; exact Set.inter_subset_left
        · simp only [hw, ↓reduceDIte]; exact Set.empty_subset _))]
    have hterm (w : M) (hw : w ∈ s) : (∫ x in Ssets w, g x) = (localSign 7 M deck.orient f w : ℝ) := by
      simp only [Ssets, hw, ↓reduceDIte]
      rw [integral_Q_sub_open (hUwo w hw) ((hWwb w hw).subset Set.inter_subset_left)
        ((hWwp w hw).mono Set.inter_subset_left) hg_cont hg_inv]
      exact hU_int w hw
    rw [Finset.sum_congr rfl hterm, ← Int.cast_sum, hs_sum]
  -- Step 6: Combine with homotopy_integral_eq!
  have hd_eq : (d : ℝ) = (∫ x in Q, ρtilde (L x)) * L.det := by
    rw [← hg_int_Q]
    change (∫ x in Q, ρtilde (F x) * J F x) = _
    rw [homotopy_integral_eq hF_cd hLbr hFgam hρt_cd hρt_inv hLlat,
      MeasureTheory.integral_mul_const]
  rcases hLdet with h0 | h1
  · left
    rw [h0, mul_zero] at hd_eq
    exact_mod_cast hd_eq
  · right; left
    -- Build Homeomorph T = L and MulEquiv σ : Γ ≃* Γ!
    let eL := (L.equivOfDetNeZero (by rw [h1]; norm_num)).toContinuousLinearEquiv
    let σ_fun : Γ → Γ := fun γ ↦ ⟨L γ.1, hLlat γ⟩
    have hσ_bi : Function.Bijective σ_fun := by
      refine ⟨fun a b hab ↦ Subtype.ext (eL.injective (congrArg Subtype.val hab)), fun γ ↦ ?_⟩
      obtain ⟨δ, hδ⟩ := hLsurj h1 γ
      exact ⟨δ, Subtype.ext hδ⟩
    let σ : Γ ≃* Γ := MulEquiv.ofBijective ({
      toFun := σ_fun
      map_one' := Subtype.ext (by simp [σ_fun])
      map_mul' := fun a b ↦ Subtype.ext (map_bch L hLbr a.1 b.1)
    } : Γ →* Γ) hσ_bi
    have hJL (x : E 7) : |J (eL.toHomeomorph) x| = 1 := by
      change |(fderiv ℝ (fun y ↦ eL y) x).toLinearMap.det| = 1
      have hfd : fderiv ℝ (fun y ↦ eL y) x = eL.toContinuousLinearMap :=
        eL.toContinuousLinearMap.hasFDerivAt.fderiv
      rw [hfd]
      change |L.det| = 1
      rw [h1]; norm_num
    have hintL : (∫ x in Q, ρtilde (L x)) = 1 := by
      have h := integral_Q_comp_eq eL.toHomeomorph eL.toContinuousLinearMap.contDiff hJL σ
        (fun γ x ↦ map_bch L hLbr γ.1 x) hρt_cd.continuous hρt_inv
      simpa [eL, hρt_intQ] using h
    rw [hintL, h1, one_mul] at hd_eq
    exact_mod_cast hd_eq

end Favre
end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250386.main) := by
  let v : Counter.E 7 := (30 : ℝ) • Counter.B 7 6
  have hv : v ≠ 0 := by
    intro h
    have h6 := congrArg (fun z : Counter.E 7 ↦ z 6) h
    simp only [v, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Counter.Favre.basis_apply, ↓reduceIte] at h6
    norm_num at h6
  have hwell : ∀ x y : Counter.E 7, Counter.Favre.p x = Counter.Favre.p y →
      ∀ t : ℝ, Counter.Favre.p (x + t • v) = Counter.Favre.p (y + t • v) := by
    intro x y hxy t
    obtain ⟨γ, rfl⟩ := (Counter.Favre.same x y).mp hxy
    have hcomm : γ • x + t • v = γ • (x + t • v) := by
      dsimp only [v]
      rw [Counter.Favre.gam_smul_def, Counter.Favre.gam_smul_def, smul_smul,
        ← Counter.Favre.bch_central_6_right, ← Counter.Favre.bch_central_6_right,
        Counter.Favre.bch_assoc]
    rw [hcomm, Counter.Favre.pg]
  have hper : ∀ (x : Counter.E 7) (m : ℤ), Counter.Favre.p (x + (m : ℝ) • v) = Counter.Favre.p x := by
    intro x m
    have hmem : Counter.Favre.p (((Counter.Favre.gen 6 ^ m) • x)) = Counter.Favre.p x :=
      Counter.Favre.pg _ x
    have heq : (Counter.Favre.gen 6 ^ m) • x = x + (m : ℝ) • v := by
      rw [Counter.Favre.gam_smul_def, Counter.Favre.gam_zpow_val]
      change Counter.Favre.bch ((m : ℝ) • ((30 : ℝ) • Counter.B 7 6)) x =
        x + (m : ℝ) • ((30 : ℝ) • Counter.B 7 6)
      rw [smul_smul, Counter.Favre.bch_central_6_left, add_comm]
    rw [← heq]; exact hmem
  exact Counter.disproof_of_inflexible_cover Counter.Favre.deck v hv hwell hper Counter.Favre.inflexible
