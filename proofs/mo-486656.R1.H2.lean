import OMAReductions.R_mo_486656_R1

section
open OMA.S_mo_486656 MeasureTheory Set Filter Metric
open scoped ContDiff Topology

/-- Cut a smooth germ off to a globally smooth function. -/
theorem extendGerm {f : GermFun} (h : smooth f) :
    ∃ F : GermFun, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 0] f := by
  obtain ⟨r,hr,sm⟩ := nhds_basis_closedBall.mem_iff.1 h
  let β : ContDiffBump (0:Plane) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun z => β z * f z,contDiff_iff_contDiffAt.2 fun z => ?_,
    β.eventuallyEq_one.mono fun y hy => by simp [hy]⟩
  by_cases hz : z ∈ tsupport β
  · exact β.contDiffAt.mul (sm (β.tsupport_eq ▸ hz))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun y hy => by simp [hy])

/-- Hadamard's lemma along `v`; the parameter integral is smooth because it is a convolution. -/
theorem lineDivide (H : Plane → ℝ) (hH : ContDiff ℝ ∞ H) (L : Plane →L[ℝ] ℝ) (v : Plane) :
    ∃ B : GermFun, ContDiff ℝ ∞ B ∧ ∀ z, H z-H (z-L z • v) = L z * B z := by
  let D (p : Plane × ℝ) := fderiv ℝ H (p.1 - L p.1 • v + (p.2 * L p.1) • v) v
  have := hH.fderiv_right (m := ∞) le_rfl
  have dS : ContDiff ℝ ∞ D := by fun_prop
  let β : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,one_lt_two⟩
  refine ⟨fun z => ∫ t in (0:ℝ)..1, D (z,t), ?_, fun z => ?_⟩
  · have key := contDiffOn_convolution_right_with_param_comp (μ := volume) (n := ⊤) (.mul ℝ ℝ)
      (s := univ) (v := fun _ : Plane => (0:ℝ)) contDiffOn_const (f := (Ioc (0:ℝ) 1).indicator 1)
      (g := fun z t => β t * D (z,-t)) isOpen_univ (isCompact_closedBall 0 2)
      (fun z t _ ht => by rw [β.zero_of_le_dist (not_le.1 ht).le, zero_mul])
      ((locallyIntegrable_const 1).indicator measurableSet_Ioc)
      ((β.contDiff.comp contDiff_snd).mul (dS.comp (contDiff_fst.prodMk contDiff_snd.neg))).contDiffOn
    refine contDiffOn_univ.1 (key.congr fun z _ => ?_)
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · simp [ht, β.neg, β.one_of_mem_closedBall (x := t) (by simpa [β, abs_of_pos ht.1] using ht.2)]
    · simp [ht]
  · have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun t => H (z - L z • v + (t * L z) • v)) (f' := fun t => L z * D (z,t))
      (fun t _ => by
        simpa [D, Function.comp_def] using
          (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
            ((((hasDerivAt_id t).mul_const (L z)).smul_const v).const_add (z - L z • v)))
      (((dS.continuous.comp (Continuous.prodMk_right z)).const_mul _).intervalIntegrable _ _)
    simpa using key.symm

theorem regularDivide (a b : GermFun) (ha : smooth a) (hb : smooth b) (a0 : a 0=0)
    (test : Tests a b) : ∃ q : GermFun, smooth q ∧ ∀ᶠ z in 𝓝 0, b z=a z*q z := by
  let L := fderiv ℝ a 0
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.1 test.1
  let v := (L w)⁻¹ • w
  have lv : L v = 1 := (map_smul L _ _).trans (inv_mul_cancel₀ hw)
  let F (z : Plane) := z + (a z - L z) • v
  have f0 : F 0=0 := by simp [F,a0]
  have lf (z : Plane) : L (F z)=a z := by simp [F,lv]
  have fs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z := ha.mono fun _ hx =>
    contDiffAt_id.add ((hx.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have fd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) 0 := by
    simpa [L] using (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).fun_add
      (((ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.fun_sub L.hasFDerivAt).smul_const v)
  let e := fs.self_of_nhds.toOpenPartialHomeomorph F fd (by simp)
  have src : (0:Plane)∈e.source := fs.self_of_nhds.mem_toOpenPartialHomeomorph_source fd (by simp)
  have tgt : (0:Plane)∈e.target := by rw [← f0];exact e.map_source src
  have g0 : e.symm 0=0 := (congr_arg e.symm f0.symm).trans (e.left_inv src)
  have gt : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [g0] using (e.continuousAt_symm tgt).tendsto
  have ft : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [f0] using fs.self_of_nhds.continuousAt.tendsto
  have eu : ∀ᶠ z in 𝓝 0, fderiv ℝ F z ∈ range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane) :=
    (fs.self_of_nhds.continuousAt_fderiv (by simp)).eventually
      (fd.fderiv ▸ (ContinuousLinearEquiv.refl ℝ Plane).nhds)
  have hs : smooth (b ∘ e.symm) := by
    filter_upwards [e.open_target.mem_nhds tgt,gt.eventually fs,gt.eventually eu,gt.eventually hb]
      with y hy fy ⟨M,hM⟩ bz
    exact bz.comp y (e.contDiffAt_symm (f₀' := M) hy (hM ▸ (fy.differentiableAt (by simp)).hasFDerivAt) fy)
  obtain ⟨H,hH,agree⟩ := extendGerm hs
  obtain ⟨Q,hQ,hform⟩ := lineDivide H hH L v
  have pt : Tendsto (fun y => y - L y • v) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have fg : ∀ᶠ y in 𝓝 (F 0), F (e.symm y) = y := e.eventually_right_inverse' src
  rw [f0] at fg
  have zero : ∀ᶠ y in 𝓝 0, H (y - L y • v)=0 := by
    filter_upwards [pt.eventually agree,pt.eventually fg,(gt.comp pt).eventually test.2] with y eq inv van
    exact eq.trans (van (by simp [← lf, inv, lv]))
  refine ⟨Q ∘ F, fs.mono fun z hz => hQ.contDiffAt.comp z hz,?_⟩
  have gf : ∀ᶠ z in 𝓝 0, e.symm (F z) = z := e.eventually_left_inverse src
  filter_upwards [ft.eventually agree,ft.eventually zero,gf] with z eq zr inv
  have h := hform (F z)
  rw [zr, sub_zero, eq, lf] at h
  simpa [inv] using h

theorem OMA.solution : OMA.R_mo_486656_R1.H2 := by
  intro φ hφ ⟨a0,b0,test⟩
  have sp (v : Plane) : smooth fun x => fderiv ℝ φ x v := hφ.mono fun _ hx =>
    (hx.fderiv_right le_rfl).clm_apply contDiffAt_const
  have ha : smooth (A φ) := (sp (1,0)).mono fun _ hx => hx.neg
  have hb : smooth (B φ) := (sp (0,1)).mono fun _ hx => contDiffAt_fst.sub hx
  have one : smooth fun _ => 1 := .of_forall fun _ => contDiffAt_const
  rcases test with t|t
  · obtain ⟨q,hq,eq⟩ := regularDivide _ _ ha hb a0 t
    exact ⟨_,_,_,ha,one,hq,a0,.inl one_ne_zero,eq.mono fun _ hz => ⟨(mul_one _).symm,hz⟩⟩
  · obtain ⟨q,hq,eq⟩ := regularDivide _ _ hb ha b0 t
    exact ⟨_,_,_,hb,hq,one,b0,.inr one_ne_zero,eq.mono fun _ hz => ⟨hz,(mul_one _).symm⟩⟩
end
