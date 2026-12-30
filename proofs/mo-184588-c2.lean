import OMAStatements.S_mo_184588_c2

namespace OMA.P_mo_184588_c2
open Filter Topology Set
open OMA.S_mo_184588_c2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma ev_pos {f : E → ℝ} {f' : E →L[ℝ] ℝ} {p w : E} (hf : HasFDerivAt f f' p) (hp : f p = 0)
    (hw : 0 < f' w) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < f (p + s • w) := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h2 : HasDerivAt (fun s : ℝ => f (p + s • w)) (f' w) 0 := by
    have hf2 : HasFDerivAt f f' (p + (0 : ℝ) • w) := by simpa using hf
    exact hf2.comp_hasDerivAt (0 : ℝ) h1
  have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hw)
  have h4 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun x hx => ne_of_gt hx)
  filter_upwards [h4 h3, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0 : ℝ) < s := hs0
  simp only [slope_def_field, zero_smul, add_zero, hp, sub_zero] at hs
  exact (div_pos_iff_of_pos_right hs0').1 hs

lemma transv {K U : Set E} {p : E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hpK : p ∈ K) (hU : IsOpen U) (hpU : p ∈ U)
    (hfc : ContinuousOn f U) (hf : HasFDerivAt f f' p) (hp : f p = 0) (hf' : f' ≠ 0)
    (hz : ∀ x ∈ U, f x = 0 → x ∉ interior K) : f' p ≠ 0 := by
  intro hpp
  obtain ⟨w, hw1, hw2, hw⟩ : ∃ w, w ∈ interior K ∧ -w ∈ interior K ∧ 0 < f' w := by
    obtain ⟨v, hv⟩ : ∃ v, 0 < f' v := by
      by_contra hcon
      push Not at hcon
      apply hf'
      ext v
      have h1 := hcon v
      have h2 := hcon (-v)
      simp only [map_neg] at h2
      simp only [zero_apply]
      linarith
    have t1 : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous (fun s : ℝ => s • v) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s : ℝ => -(s • v)) (𝓝[>] 0) (𝓝 0) := by simpa using t1.neg
    have hn := isOpen_interior.mem_nhds h0
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
      ((t1.eventually hn).and (t2.eventually hn)).and self_mem_nhdsWithin |>.exists
    refine ⟨s • v, hs1, hs2, ?_⟩
    have hs3' : (0 : ℝ) < s := hs3
    simpa using mul_pos hs3' hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have e1 := ev_pos (w := w - p) hf hp (by simpa [hpp] using hw)
  have e2 := ev_pos (f := fun x => - f x) (w := -w - p) hf.neg (by simp [hp])
    (by simpa [hpp] using hw)
  have near : ∀ u : E, ∀ᶠ s : ℝ in 𝓝[>] 0, p + s • u ∈ Metric.ball p r := by
    intro u
    have : Continuous (fun s : ℝ => p + s • u) := by fun_prop
    have t := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_smul, add_zero] at t
    exact t.eventually (Metric.ball_mem_nhds p hr)
  have hlt : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one))
  obtain ⟨s, h1, h2, h3, h4, h5, h6⟩ := (e1.and (e2.and ((near (w - p)).and
    ((near (-w - p)).and (hlt.and self_mem_nhdsWithin))))).exists
  have h6' : (0 : ℝ) < s := h6
  have int : ∀ u ∈ interior K, p + s • (u - p) ∈ interior K := by
    intro u hu
    have := hc.combo_self_interior_mem_interior hpK hu (a := 1 - s) (b := s)
      (by linarith) h6' (by ring)
    convert this using 1
    module
  have hseg : segment ℝ (p + s • (w - p)) (p + s • (-w - p)) ⊆ Metric.ball p r :=
    (convex_ball p r).segment_subset h3 h4
  have hiv := (convex_segment (𝕜 := ℝ) (p + s • (w - p)) (p + s • (-w - p))).isPreconnected.intermediate_value
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _) (hfc.mono (hseg.trans hball))
  obtain ⟨z, hz1, hz2⟩ := hiv (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, h1.le⟩)
  exact hz z (hball (hseg hz1)) hz2 (hc.interior.segment_subset (int w hw1) (int (-w) hw2) hz1)

lemma isInv (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h), ?_⟩
  ext
  simp

section
variable [CompleteSpace E] {K : Set E}

lemma forward (hc : Convex ℝ K) (hcl : IsClosed K) (h0 : (0 : E) ∈ interior K)
    (gp : ∀ x : E, x ≠ 0 → 0 < gauge K x) {n : WithTop ℕ∞} (hn : 1 ≤ n) {x : E} (hx : x ≠ 0)
    {U : Set E} (hU : IsOpen U) (hpU : (gauge K x)⁻¹ • x ∈ U) {f : E → ℝ}
    (hf : ContDiffOn ℝ n f U) (hf' : fderiv ℝ f ((gauge K x)⁻¹ • x) ≠ 0)
    (hz : frontier K ∩ U = {x | x ∈ U ∧ f x = 0}) : ContDiffAt ℝ n (gauge K) x := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hK0 : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have hfr : ∀ y : E, y ≠ 0 → (gauge K y)⁻¹ • y ∈ frontier K := by
    intro y hy
    rw [← gauge_eq_one_iff_mem_frontier hc hK0,
      gauge_smul_of_nonneg (inv_nonneg.2 (gp y hy).le), smul_eq_mul]
    exact inv_mul_cancel₀ (gp y hy).ne'
  set r := gauge K x with hr
  have hrpos : 0 < r := gp x hx
  set p := r⁻¹ • x with hp
  have hfa : ContDiffAt ℝ n f p := hf.contDiffAt (hU.mem_nhds hpU)
  have hfd : HasFDerivAt f (fderiv ℝ f p) p := (hfa.differentiableAt hn0).hasFDerivAt
  have hzero : ∀ y ∈ frontier K, y ∈ U → f y = 0 := by
    intro y h1 h2
    have : y ∈ frontier K ∩ U := ⟨h1, h2⟩
    rw [hz] at this
    exact this.2
  have hfp : f p = 0 := hzero p (hfr x hx) hpU
  have htr : fderiv ℝ f p p ≠ 0 := by
    refine transv hc h0 (hcl.frontier_subset (hfr x hx)) hU hpU hf.continuousOn hfd hfp hf' ?_
    intro y hy1 hy2 hy3
    have : y ∈ frontier K ∩ U := by rw [hz]; exact ⟨hy1, hy2⟩
    exact this.1.2 hy3
  let F : E × ℝ → ℝ := fun v => f (v.2 • v.1)
  have hF : ContDiffAt ℝ n F (x, r⁻¹) := by
    have h1 : ContDiffAt ℝ n (fun v : E × ℝ => v.2 • v.1) (x, r⁻¹) := by fun_prop
    exact ContDiffAt.comp (x, r⁻¹) (g := f) hfa h1
  have hFd : fderiv ℝ F (x, r⁻¹) (0, 1) = fderiv ℝ f p x := by
    have h1 : HasFDerivAt (fun v : E × ℝ => v.2 • v.1) _ (x, r⁻¹) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x, r⁻¹))).smul
        (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := ℝ) (p := (x, r⁻¹)))
    have h2 := HasFDerivAt.comp (x, r⁻¹) (g := f) hfd h1
    have h3 : fderiv ℝ F (x, r⁻¹) = _ := h2.fderiv
    rw [h3]
    simp
  have hinv : (fderiv ℝ F (x, r⁻¹) ∘SL ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hFd]
    have : x = r • p := by rw [hp, smul_inv_smul₀ hrpos.ne']
    rw [this, map_smul, smul_eq_mul]
    exact mul_ne_zero hrpos.ne' htr
  have hψ := hF.contDiffAt_implicitFunction hn0 hinv
  have hψx := hF.implicitFunction_apply_self hn0 hinv
  have hiff := (hF.hasStrictFDerivAt hn0).eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  rw [← hF.implicitFunction_def hn0 hinv] at hiff
  set ψ := hF.implicitFunction hn0 hinv
  have hgc : Continuous (gauge K) := continuous_gauge hc hK0
  have ht : Tendsto (fun y : E => (y, (gauge K y)⁻¹)) (𝓝 x) (𝓝 (x, r⁻¹)) :=
    (continuousAt_id.prodMk (hgc.continuousAt.inv₀ hrpos.ne'))
  have ht2 : Tendsto (fun y : E => (gauge K y)⁻¹ • y) (𝓝 x) (𝓝 p) :=
    (hgc.continuousAt.inv₀ hrpos.ne').smul continuousAt_id
  have key : gauge K =ᶠ[𝓝 x] fun y => (ψ y)⁻¹ := by
    filter_upwards [ht.eventually hiff, ht2.eventually (hU.mem_nhds hpU),
      isOpen_ne.mem_nhds hx] with y h1 h2 h3
    have h4 : F (y, (gauge K y)⁻¹) = F (x, r⁻¹) := by
      change f _ = f _
      rw [hzero _ (hfr y h3) h2]
      exact hfp.symm
    rw [h1.1 h4, inv_inv]
  refine ContDiffAt.congr_of_eventuallyEq ?_ key
  refine hψ.inv ?_
  rw [hψx]
  exact inv_ne_zero hrpos.ne'

lemma backward (gp : ∀ x : E, x ≠ 0 → 0 < gauge K x) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hg : ContDiffOn ℝ n (gauge K) {0}ᶜ) {p : E} (hp : gauge K p = 1) :
    p ∈ ({0}ᶜ : Set E) ∧ fderiv ℝ (fun x => gauge K x - 1) p ≠ 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  refine ⟨hp0, fun h => ?_⟩
  have hd : DifferentiableAt ℝ (gauge K) p :=
    (hg.contDiffAt (isOpen_compl_singleton.mem_nhds hp0)).differentiableAt hn0
  rw [fderiv_sub_const] at h
  have h1 : HasFDerivAt (gauge K) (0 : E →L[ℝ] ℝ) ((1 : ℝ) • p) := by
    rw [one_smul, ← h]; exact hd.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have h3 := h1.comp_hasDerivAt (1 : ℝ) h2
  have h4 : HasDerivAt (fun s : ℝ => s) (0 : ℝ) 1 := by
    refine HasDerivAt.congr_of_eventuallyEq (by simpa using h3) ?_
    filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with s hs
    simp [gauge_smul_of_nonneg hs.le, hp]
  exact zero_ne_one (h4.unique (hasDerivAt_id (1 : ℝ)))

lemma notdiff [Nontrivial E] (gp : ∀ x : E, x ≠ 0 → 0 < gauge K x) :
    ¬ DifferentiableAt ℝ (gauge K) 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have key : ∀ y : E, fderiv ℝ (gauge K) 0 y = gauge K y := by
    intro y
    have h1 : HasFDerivAt (gauge K) (fderiv ℝ (gauge K) 0) ((0 : ℝ) • y) := by
      rw [zero_smul]; exact h.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s • y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
    have h3 := (h1.comp_hasDerivAt (0 : ℝ) h2).hasDerivWithinAt (s := Ici 0)
    have h4 : HasDerivWithinAt (fun s : ℝ => s * gauge K y) (gauge K y) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (gauge K y)).hasDerivWithinAt (s := Ici 0)
    refine (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h3 (h4.congr ?_ ?_)
    · intro s hs
      simp [gauge_smul_of_nonneg (mem_Ici.1 hs)]
    · simp
  have h1 := gp x hx
  have h2 := gp (-x) (neg_ne_zero.2 hx)
  rw [← key] at h1 h2
  rw [map_neg] at h2
  linarith
end

end OMA.P_mo_184588_c2

open OMA.S_mo_184588_c2 OMA.P_mo_184588_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_184588_c2.main := by
  intro K hc hK h0
  have hK0 : K ∈ nhds (0 : EuclideanSpace ℝ (Fin 2)) := mem_interior_iff_mem_nhds.1 h0
  have gp : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < gauge K x := fun x hx =>
    (gauge_pos (absorbent_nhds_zero hK0)
      ((NormedSpace.isVonNBounded_iff ℝ).2 hK.isBounded)).2 hx
  refine ⟨notdiff gp, fun n hn => ?_⟩
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  constructor
  · intro H x hx
    have hx0 : x ≠ 0 := hx
    have hfr : (gauge K x)⁻¹ • x ∈ frontier K := by
      rw [← gauge_eq_one_iff_mem_frontier hc hK0,
        gauge_smul_of_nonneg (inv_nonneg.2 (gp x hx0).le), smul_eq_mul]
      exact inv_mul_cancel₀ (gp x hx0).ne'
    obtain ⟨U, hU, hpU, f, hf, hf', hz⟩ := H _ hfr
    exact (forward hc hK.isClosed h0 gp hn' hx0 hU hpU hf hf' hz).contDiffWithinAt
  · intro hg p hp
    have hp1 := (gauge_eq_one_iff_mem_frontier hc hK0).2 hp
    obtain ⟨h1, h2⟩ := backward gp hn' hg hp1
    refine ⟨{0}ᶜ, isOpen_compl_singleton, h1, fun x => gauge K x - 1,
      hg.sub contDiffOn_const, h2, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, sub_eq_zero,
      gauge_eq_one_iff_mem_frontier hc hK0]
    exact and_comm
