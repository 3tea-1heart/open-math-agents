import OMAStatements.S_mo_182682_c2
open Set Filter Topology Module Bundle CovariantDerivative
open scoped Manifold ContDiff
namespace OMA.P_mo_182682_c2


theorem dimH_local {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (V : ℝ → E →L[ℝ] F) (a : ℝ) (hV : ContDiffAt ℝ 1 V a) (hs : Function.Surjective (V a))
    (h2 : 2 ≤ finrank ℝ F) :
    ∃ U ∈ 𝓝 a, dimH {c : E | ∃ t ∈ U, V t c = 0} < finrank ℝ E := by
  obtain ⟨R0, hR0⟩ := LinearMap.exists_rightInverse_of_surjective (V a : E →ₗ[ℝ] F)
    (LinearMap.range_eq_top.2 hs)
  let R : F →L[ℝ] E := LinearMap.toContinuousLinearMap R0
  have hR : ∀ w, V a (R w) = w := fun w => by
    have := congrArg (fun f : F →ₗ[ℝ] F => f w) hR0
    simpa [R] using this
  let M : ℝ → F →L[ℝ] F := fun t => (V t).comp R
  have hMa : M a = 1 := by ext w; simp [M, hR]
  have hunit : ∀ᶠ t in 𝓝 a, IsUnit (M t) := by
    have hc : ContinuousAt M a := (hV.continuousAt).clm_comp continuousAt_const
    exact hc.eventually_mem (Units.isOpen.mem_nhds (by rw [hMa]; exact isUnit_one))
  have hev : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ 1 V t := hV.eventually (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hunit.and hev)
  refine ⟨Metric.ball a ε, Metric.ball_mem_nhds _ hε, ?_⟩
  let K : Submodule ℝ E := LinearMap.ker (V a : E →ₗ[ℝ] F)
  let g : ℝ × K → E := fun p => (p.2 : E) - R (Ring.inverse (M p.1) (V p.1 (p.2 : E)))
  have hg : ContDiffOn ℝ 1 g (Metric.ball a ε ×ˢ univ) := by
    rintro ⟨t, k⟩ ⟨ht, -⟩
    obtain ⟨hu, hVt⟩ := hball t ht
    apply ContDiffAt.contDiffWithinAt
    have hV1 : ContDiffAt ℝ 1 (fun p : ℝ × K => V p.1) (t, k) :=
      ContDiffAt.comp (t, k) (f := Prod.fst) (g := V) hVt contDiffAt_fst
    have hk : ContDiffAt ℝ 1 (fun p : ℝ × K => (p.2 : E)) (t, k) :=
      (K.subtypeL.contDiff.comp contDiff_snd).contDiffAt
    have hM1 : ContDiffAt ℝ 1 (fun p : ℝ × K => M p.1) (t, k) := hV1.clm_comp contDiffAt_const
    have hI : ContDiffAt ℝ 1 (fun p : ℝ × K => Ring.inverse (M p.1)) (t, k) := by
      obtain ⟨u, hu'⟩ := hu
      have h0 : ContDiffAt ℝ 1 (Ring.inverse : (F →L[ℝ] F) → _) (M t) := by
        rw [← hu']; exact contDiffAt_ringInverse ℝ u
      exact ContDiffAt.comp (t, k) (f := fun p : ℝ × K => M p.1) (g := Ring.inverse) h0 hM1
    exact hk.sub (R.contDiff.contDiffAt.comp (t, k) (hI.clm_apply (hV1.clm_apply hk)))
  have hsub : {c : E | ∃ t ∈ Metric.ball a ε, V t c = 0} ⊆ g '' (Metric.ball a ε ×ˢ univ) := by
    rintro c ⟨t, ht, hc⟩
    refine ⟨(t, ⟨c - R (V a c), by simp [K, hR]⟩), ⟨ht, trivial⟩, ?_⟩
    obtain ⟨hu, -⟩ := hball t ht
    have : Ring.inverse (M t) (M t (V a c)) = V a c := by
      have := Ring.inverse_mul_cancel _ hu
      simpa using congrArg (fun f : F →L[ℝ] F => f (V a c)) this
    simp only [M, ContinuousLinearMap.comp_apply] at this
    simp [g, map_sub, hc, M, this]
  have hK : finrank ℝ F + finrank ℝ K = finrank ℝ E := by
    have := LinearMap.finrank_range_add_finrank_ker (V a : E →ₗ[ℝ] F)
    rwa [LinearMap.range_eq_top.2 hs, finrank_top] at this
  calc dimH _ ≤ dimH (g '' (Metric.ball a ε ×ˢ univ)) := dimH_mono hsub
    _ ≤ dimH (Metric.ball a ε ×ˢ (univ : Set K)) :=
        hg.dimH_image_le ((convex_ball a ε).prod convex_univ) subset_rfl
    _ ≤ dimH (univ : Set (ℝ × K)) := dimH_mono (subset_univ _)
    _ = finrank ℝ (ℝ × K) := Real.dimH_univ_eq_finrank _
    _ < finrank ℝ E := by
        rw [finrank_prod, finrank_self]; exact_mod_cast (by omega)



section
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

theorem curve_contMDiff {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  intro a
  rw [contMDiffAt_iff_target]
  refine ⟨hγ.continuous.continuousAt, ?_⟩
  rw [contMDiffAt_iff_contDiffAt, contDiffAt_one_iff]
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) (γ a)
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t => (e ⟨γ t, X (γ t)⟩).2
  have hopen : IsOpen (γ ⁻¹' e.baseSet) := e.open_baseSet.preimage hγ.continuous
  obtain ⟨u, hu, hu'⟩ := Filter.eventually_iff_exists_mem.1
    (hγ.isMIntegralCurveAt a).eventually_hasDerivAt
  refine ⟨fun t => (1 : ℝ →L[ℝ] ℝ).smulRight (w t), u ∩ γ ⁻¹' e.baseSet,
    inter_mem hu (hopen.mem_nhds (show γ a ∈ e.baseSet from FiberBundle.mem_baseSet_trivializationAt' (γ a))), ?_, ?_⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun y : M => (e ⟨y, X y⟩).2) (γ t) :=
      ((e.contMDiffAt_section_iff (IB := 𝓡 n) (n := ∞) ht.2).1 (hX (γ t))).continuousAt
    have h2 : ContinuousAt w t := ContinuousAt.comp (f := γ) h1 hγ.continuous.continuousAt
    exact (ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin n)) 1).continuous.continuousAt.comp h2
  · intro t ht
    exact (hu' t ht.1).hasFDerivAt

end

section
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem exists_section (p : M) (w : V p) : ∃ s : (∀ x, V x),
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V)) ∧ s p = w := by
  obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) F w
  obtain ⟨f, hf, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.1
    (interior_mem_nhds.2 hU) |>.imp fun f hf => (⟨hf.2, trivial⟩ : _ ∧ True)
  refine ⟨(f : M → ℝ) • FiberBundle.extend F w, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (u := interior U) f.contMDiff.contMDiffOn
      isOpen_interior hf (hs.mono interior_subset)
  · simp

theorem exists_function (p : M) (v : TangentSpace (𝓡 n) p) (hv : v ≠ 0) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ g p = 0 ∧ mvfderiv (𝓡 n) g p v = 1 := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨f, -, -⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) p).mem_iff.1
    (univ_mem : univ ∈ 𝓝 p)
  let v' : EuclideanSpace ℝ (Fin n) := v
  have hv' : v' ≠ 0 := hv
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (‖v'‖ ^ 2)⁻¹ • innerSL ℝ v'
  have hℓ : ℓ v' = 1 := by
    have : ‖v'‖ ≠ 0 := norm_ne_zero_iff.2 hv'
    simp [ℓ]
    field_simp
  let h : M → ℝ := fun y => ℓ (extChartAt (𝓡 n) p y - extChartAt (𝓡 n) p p)
  have hh : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ h (chartAt (EuclideanSpace ℝ (Fin n)) p).source := by
    have h1 := contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := p)
    exact (ℓ.contMDiff.comp_contMDiffOn (h1.sub contMDiffOn_const))
  refine ⟨fun y => f y • h y, f.contMDiff_smul hh, by simp [h], ?_⟩
  have hev : (fun y => f y • h y) =ᶠ[𝓝 p] h := by
    filter_upwards [f.eventuallyEq_one] with y hy
    simp [hy]
  have hd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) h p
      (ℓ.comp (tangentCoordChange (𝓡 n) p p p)) := by
    have h1 := hasMFDerivAt_extChartAt (I := 𝓡 n) (mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
    rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ p)] at h1
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ℓ (z - extChartAt (𝓡 n) p p)) ℓ
        (extChartAt (𝓡 n) p p) := by
      exact ℓ.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (extChartAt (𝓡 n) p p))
    exact h2.hasMFDerivAt.comp p h1
  have := hd.congr_of_eventuallyEq hev
  rw [mvfderiv, this.mfderiv]
  change ℓ (tangentCoordChange (𝓡 n) p p p v') = 1
  rw [tangentCoordChange_self (by simp), hℓ]

theorem exists_good (D : CovariantDerivative (𝓡 n) F V) (p : M) (v : TangentSpace (𝓡 n) p)
    (hv : v ≠ 0) (w : V p) : ∃ s : (∀ x, V x),
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V)) ∧
      D s p v = w := by
  obtain ⟨σ, hσ, hσw⟩ := exists_section (n := n) (F := F) p w
  obtain ⟨g, hg, hg0, hg1⟩ := exists_function p v hv
  refine ⟨g • σ, hg.smul_section hσ, ?_⟩
  have := D.isCovariantDerivativeOnUniv.leibniz (x := p) (hσ.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))
  rw [this]
  simp [hg0, hg1, hσw]

/-- `∇_X s` as a section. -/
noncomputable def cov (D : CovariantDerivative (𝓡 n) F V) (X : ∀ x : M, TangentSpace (𝓡 n) x)
    (s : ∀ x, V x) (x : M) : V x := D s x (X x)

theorem cov_smooth (D : CovariantDerivative (𝓡 n) F V) [hD : ContMDiffCovariantDerivative D ∞]
    {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M)))
    {s : ∀ x, V x}
    (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V))) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, cov D X s x⟩ : TotalSpace F V)) := by
  have h := hD.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
  rw [contMDiffOn_univ] at h
  exact h.clm_bundle_apply hX

theorem cov_sum (D : CovariantDerivative (𝓡 n) F V) (X : ∀ x : M, TangentSpace (𝓡 n) x)
    {ι : Type*} (J : Finset ι) (c : ι → ℝ) (s : ι → ∀ x, V x)
    (hs : ∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s i x⟩ : TotalSpace F V))) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨x, (∑ i ∈ J, c i • s i) x⟩ : TotalSpace F V)) ∧
    ∀ x, cov D X (∑ i ∈ J, c i • s i) x = ∑ i ∈ J, c i • cov D X (s i) x := by
  classical
  have hsm : ∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨x, (c i • s i) x⟩ : TotalSpace F V)) := fun i =>
    ContMDiff.smul_section (contMDiff_const (c := c i)) (hs i)
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact contMDiff_zeroSection ℝ V, fun x => ?_⟩
    simp [cov]
  | insert i J hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨(hsm i).add_section ih.1, fun x => ?_⟩
    rw [Finset.sum_insert hi, ← ih.2]
    have h1 := D.isCovariantDerivativeOnUniv.add (x := x) ((hsm i).mdifferentiableAt (by simp))
      (ih.1.mdifferentiableAt (by simp))
    have h2 := D.isCovariantDerivativeOnUniv.smul_const (x := x) (c i)
      ((hs i).mdifferentiableAt (by simp))
    simp only [cov]
    rw [h1, h2]
    rfl

theorem read_contDiffAt {W : ∀ x, V x}
    (hW : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, W x⟩ : TotalSpace F V)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] {t : ℝ} (ht : γ t ∈ e.baseSet) :
    ContDiffAt ℝ 1 (fun r => e.continuousLinearMapAt ℝ (γ r) (W (γ r))) t := by
  have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, F) 1 (fun y : M => (e ⟨y, W y⟩).2) (γ t) :=
    ((e.contMDiffAt_section_iff (IB := 𝓡 n) (n := ∞) ht).1 (hW (γ t))).of_le (by simp)
  have h2 := (h1.comp t hγ.contMDiffAt).contDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(e.open_baseSet.preimage hγ.continuous).mem_nhds ht] with r hr
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    if_pos (show γ r ∈ e.baseSet from hr)]
  rfl

theorem exists_family [FiniteDimensional ℝ F]
    (D : CovariantDerivative (𝓡 n) F V) [ContMDiffCovariantDerivative D ∞]
    {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (a : ℝ) (ha : X (γ a) ≠ 0) :
    ∃ s : Fin (finrank ℝ F) → ∀ x, V x,
      (∀ j, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s j x⟩ : TotalSpace F V))) ∧
      ∃ U ∈ 𝓝 a, ∀ t ∈ U, ∀ y : V (γ t), ∃ x : Fin (finrank ℝ F) → ℝ,
        ∑ j, x j • cov D X (s j) (γ t) = y := by
  let e := trivializationAt F V (γ a)
  have hea : γ a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ a)
  let b := finBasis ℝ F
  choose s hs hs' using fun j => exists_good D (γ a) (X (γ a)) ha (e.symmL ℝ (γ a) (b j))
  refine ⟨s, hs, ?_⟩
  let u : Fin (finrank ℝ F) → ℝ → F := fun j t =>
    e.continuousLinearMapAt ℝ (γ t) (cov D X (s j) (γ t))
  let A : ℝ → F →L[ℝ] F := fun t =>
    ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight (u j t)
  have hu : ∀ j, u j a = b j := fun j => by
    simp only [u, cov]
    rw [hs' j, e.continuousLinearMapAt_symmL hea]
  have hAa : A a = 1 := by
    ext w
    simp only [A, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, hu]
    exact b.sum_repr w
  have hAc : ContinuousAt A a := by
    apply tendsto_finsetSum
    intro j _
    have := (read_contDiffAt (cov_smooth D hX (hs j)) hγ e hea).continuousAt
    exact ((ContinuousLinearMap.smulRightL ℝ F F
      (LinearMap.toContinuousLinearMap (b.coord j))).continuous.continuousAt.comp this)
  have hunit : ∀ᶠ t in 𝓝 a, IsUnit (A t) :=
    hAc.eventually_mem (Units.isOpen.mem_nhds (by rw [hAa]; exact isUnit_one))
  have hb : ∀ᶠ t in 𝓝 a, γ t ∈ e.baseSet :=
    (e.open_baseSet.preimage hγ.continuous).mem_nhds hea
  refine ⟨_, hunit.and hb, ?_⟩
  rintro t ⟨h1, h2⟩ y
  let w := e.continuousLinearMapAt ℝ (γ t) y
  let z := Ring.inverse (A t) w
  have hz : A t z = w := by
    simpa using congrArg (fun f : F →L[ℝ] F => f w) (Ring.mul_inverse_cancel _ h1)
  refine ⟨fun j => b.coord j z, ?_⟩
  have hinj : Function.Injective (e.continuousLinearMapAt ℝ (γ t)) :=
    Function.LeftInverse.injective (e.symmL_continuousLinearMapAt (R := ℝ) h2)
  apply hinj
  rw [map_sum]
  simp only [map_smul]
  simpa [A, u, w] using hz

theorem exists_nonvanishing [FiniteDimensional ℝ F] (h2 : 2 ≤ finrank ℝ F)
    (D : CovariantDerivative (𝓡 n) F V) [ContMDiffCovariantDerivative D ∞]
    {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M)))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (h0 : ∀ t, X (γ t) ≠ 0)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) :
    ∃ s : (∀ x, V x),
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V)) ∧
      ∀ t, cov D X s (γ t) ≠ 0 := by
  classical
  choose s hs U hU hsp using fun a => exists_family D hX hγ a (h0 a)
  obtain ⟨A, -, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_nhds_subcover U (fun a _ => hU a)
  let ι := A × Fin (finrank ℝ F)
  let S : ι → ∀ x, V x := fun i => s i.1 i.2
  have hS : ∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨x, S i x⟩ : TotalSpace F V)) := fun i => hs i.1 i.2
  have hspan : ∀ t ∈ Icc 0 T, ∀ y : V (γ t), ∃ c : ι → ℝ, ∑ i, c i • cov D X (S i) (γ t) = y := by
    intro t ht y
    obtain ⟨a, haA, hta⟩ := mem_iUnion₂.1 (hA ht)
    obtain ⟨x, hx⟩ := hsp a t hta y
    refine ⟨fun i => if i.1 = ⟨a, haA⟩ then x i.2 else 0, ?_⟩
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (⟨a, haA⟩ : A)]
    · simpa [S] using hx
    · intro b _ hb
      simp [hb]
    · simp
  let R : ℝ → ℝ → (ι → ℝ) →L[ℝ] F := fun a t =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
      ((trivializationAt F V (γ a)).continuousLinearMapAt ℝ (γ t) (cov D X (S i) (γ t)))
  have hR : ∀ a t c, R a t c = (trivializationAt F V (γ a)).continuousLinearMapAt ℝ (γ t)
      (∑ i, c i • cov D X (S i) (γ t)) := by
    intro a t c
    simp [R, map_sum]
  have hloc : ∀ a, a ∈ Icc 0 T → ∃ U ∈ 𝓝 a,
      dimH {c : ι → ℝ | ∃ t ∈ U, R a t c = 0} < finrank ℝ (ι → ℝ) := by
    intro a ha
    have hea : γ a ∈ (trivializationAt F V (γ a)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' (γ a)
    refine dimH_local (R a) a ?_ ?_ h2
    · apply ContDiffAt.sum
      intro i _
      exact (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)).contDiff.contDiffAt.comp a
        (read_contDiffAt (cov_smooth D hX (hS i)) hγ _ hea)
    · intro w
      obtain ⟨c, hc⟩ := hspan a ha ((trivializationAt F V (γ a)).symmL ℝ (γ a) w)
      exact ⟨c, by rw [hR, hc, Trivialization.continuousLinearMapAt_symmL _ hea]⟩
  choose! P hP hPd using hloc
  obtain ⟨B, hBI, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).elim_nhds_subcover P hP
  have hbad : dimH (⋃ a ∈ B, {c : ι → ℝ | ∃ t ∈ P a, R a t c = 0}) < finrank ℝ (ι → ℝ) := by
    change dimH (⋃ a ∈ (B : Set ℝ), {c : ι → ℝ | ∃ t ∈ P a, R a t c = 0}) < _
    rw [dimH_bUnion B.countable_toSet]
    by_cases hBe : B.Nonempty
    · obtain ⟨a, ha, hsup⟩ := B.exists_mem_eq_sup hBe
        (fun a => dimH {c : ι → ℝ | ∃ t ∈ P a, R a t c = 0})
      have : (⨆ a ∈ (B : Set ℝ), dimH {c : ι → ℝ | ∃ t ∈ P a, R a t c = 0}) =
        B.sup (fun a => dimH {c : ι → ℝ | ∃ t ∈ P a, R a t c = 0}) := by
          rw [Finset.sup_eq_iSup]; rfl
      rw [this, hsup]
      exact hPd a (hBI a ha)
    · exfalso
      obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (hB (left_mem_Icc.2 hT.le))
      exact hBe ⟨a, ha⟩
  obtain ⟨c, hc⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
  obtain ⟨h3, h4⟩ := cov_sum D X Finset.univ c S hS
  refine ⟨_, h3, fun t => ?_⟩
  obtain ⟨t', ht', hγt⟩ := hper.exists_mem_Ico₀ hT t
  rw [hγt]
  intro hz
  rw [h4] at hz
  obtain ⟨a, haB, hta⟩ := mem_iUnion₂.1 (hB (Ico_subset_Icc_self ht'))
  exact hc (mem_iUnion₂.2 ⟨a, haB, t', hta, by rw [hR, hz, map_zero]⟩)

theorem partA [FiniteDimensional ℝ F] (h2 : 2 ≤ finrank ℝ F)
    (D : CovariantDerivative (𝓡 n) F V) [ContMDiffCovariantDerivative D ∞]
    {X : ∀ x : M, TangentSpace (𝓡 n) x}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 n) M)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) (hne : ∃ t, γ t ≠ γ 0) :
    ∃ s : (∀ x, V x),
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞ (fun x ↦ (⟨x, s x⟩ : TotalSpace F V)) ∧
      ∀ t, D s (γ t) (X (γ t)) ≠ 0 := by
  have : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine exists_nonvanishing h2 D hX (curve_contMDiff hX hγ) (fun t ht => ?_) hT hper
  have hc := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := t) (hX.of_le (by simp)) hγ
    (isMIntegralCurve_const ht) rfl
  obtain ⟨r, hr⟩ := hne
  exact hr (by rw [hc])
end

/-! ### The Moebius bundle over the circle -/
section moebius

/-- The two open arcs. -/
def arc : Bool → Set Circle
  | false => {z | z ≠ -1}
  | true => {z | z ≠ 1}

open Classical in
/-- The transition signs. -/
noncomputable def sg (i j : Bool) (z : Circle) : ℝ := if i = j ∨ 0 < (z : ℂ).im then 1 else -1

theorem sg_self (i : Bool) (z : Circle) : sg i i z = 1 := by simp [sg]

theorem sg_comp (i j k : Bool) (z : Circle) : sg j k z * sg i j z = sg i k z := by
  unfold sg
  by_cases h : 0 < (z : ℂ).im
  · simp [h]
  · cases i <;> cases j <;> cases k <;> simp [h]

theorem sg_ne (i j : Bool) (z : Circle) : sg i j z ≠ 0 := by
  unfold sg; split_ifs <;> norm_num

theorem arc_open (i : Bool) : IsOpen (arc i) := by
  cases i <;> exact isOpen_ne

theorem im_ne_zero {z : Circle} (h1 : z ≠ -1) (h2 : z ≠ 1) : (z : ℂ).im ≠ 0 := by
  intro h
  have h3 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact Circle.normSq_coe z
  rw [h] at h3
  have h4 : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h2 (Circle.ext (Complex.ext (by simpa using by linarith) (by simpa using h)))
  · exact h1 (Circle.ext (Complex.ext (by simpa using by linarith) (by simpa using h)))

theorem sg_loc {i j : Bool} {z : Circle} (hi : z ∈ arc i) (hj : z ∈ arc j) :
    ∀ᶠ y in 𝓝 z, sg i j y = sg i j z := by
  by_cases hij : i = j
  · simp [sg, hij]
  have him : (z : ℂ).im ≠ 0 := by
    cases i <;> cases j <;> first | exact absurd rfl hij | exact im_ne_zero hi hj |
      exact im_ne_zero hj hi
  have hc : Continuous (fun y : Circle => (y : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  rcases lt_or_gt_of_ne him with h | h
  · filter_upwards [(isOpen_Iio.preimage hc).mem_nhds h] with y hy
    have hy' : ¬ 0 < (y : ℂ).im := not_lt.2 (le_of_lt hy)
    simp [sg, hij, hy', not_lt.2 h.le]
  · filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds h] with y hy
    have hy' : 0 < (y : ℂ).im := hy
    simp [sg, hy', h]

/-- Transition maps. -/
noncomputable def tr (i j : Bool) (z : Circle) : ℝ →L[ℝ] ℝ := sg i j z • ContinuousLinearMap.id ℝ ℝ

theorem tr_smooth (i j : Bool) : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞ (tr i j) (arc i ∩ arc j) := by
  rintro z ⟨hi, hj⟩
  apply ContMDiffAt.contMDiffWithinAt
  have : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞ (fun _ : Circle => tr i j z) z := contMDiffAt_const
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [sg_loc hi hj] with y hy
  simp [tr, hy]

theorem neg_one_ne : (-1 : Circle) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num at this

open Classical in
/-- The Moebius bundle, by its two arcs and the signs. -/
noncomputable def mob : VectorBundleCore ℝ Circle ℝ Bool where
  baseSet := arc
  isOpen_baseSet := arc_open
  indexAt z := if z = -1 then true else false
  mem_baseSet_at z := by
    by_cases h : z = -1
    · simp only [h, if_true]; exact neg_one_ne
    · simp only [h, if_false]; exact h
  coordChange := tr
  coordChange_self i z _ v := by simp [tr, sg_self]
  continuousOn_coordChange i j := (tr_smooth i j).continuousOn
  coordChange_comp i j k z _ v := by
    simp only [tr, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, sg_comp]

instance : mob.IsContMDiff (𝓡 1) ∞ := ⟨tr_smooth⟩

instance fiberAdd (z : Circle) : IsTopologicalAddGroup (mob.Fiber z) :=
  inferInstanceAs (IsTopologicalAddGroup ℝ)

instance fiberSmul (z : Circle) : ContinuousSMul ℝ (mob.Fiber z) :=
  inferInstanceAs (ContinuousSMul ℝ ℝ)

/-- The coordinate of a section over the arc `i`. -/
noncomputable def rd (i : Bool) (s : ∀ z, mob.Fiber z) (z : Circle) : ℝ :=
  (mob.localTriv i ⟨z, s z⟩).2

theorem rd_change (i j : Bool) (s : ∀ z, mob.Fiber z) (z : Circle) :
    rd i s z = sg j i z * rd j s z := by
  have h : ∀ k, rd k s z = sg (mob.indexAt z) k z * (show ℝ from s z) := by
    intro k
    simp only [rd, VectorBundleCore.localTriv_apply]
    rfl
  rw [h i, h j, ← mul_assoc, sg_comp]

instance memAtlas (i : Bool) : MemTrivializationAtlas (mob.localTriv i) := ⟨⟨i, rfl⟩⟩

theorem rd_mdiff {i : Bool} {s : ∀ z, mob.Fiber z} {z : Circle} (hz : z ∈ arc i)
    (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (fun x ↦ (⟨x, s x⟩ : TotalSpace ℝ mob.Fiber)) z) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (rd i s) z :=
  ((mob.localTriv i).mdifferentiableAt_section_iff (𝓡 1) s hz).1 hs

/-- The flat connection: differentiate in the coordinate of one of the arcs. -/
noncomputable def dfun (s : ∀ z, mob.Fiber z) (z : Circle) : TangentSpace (𝓡 1) z →L[ℝ] mob.Fiber z :=
  ((mob.localTriv (mob.indexAt z)).symmL ℝ z).comp (mvfderiv (𝓡 1) (rd (mob.indexAt z) s) z)

theorem read_dfun {i : Bool} {s : ∀ z, mob.Fiber z} {z : Circle} (hz : z ∈ arc i)
    (hs : MDifferentiableAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (fun x ↦ (⟨x, s x⟩ : TotalSpace ℝ mob.Fiber)) z) (v : TangentSpace (𝓡 1) z) :
    (mob.localTriv i).continuousLinearMapAt ℝ z (dfun s z v) = mvfderiv (𝓡 1) (rd i s) z v := by
  set j := mob.indexAt z with hj
  have hzj : z ∈ arc j := mob.mem_baseSet_at z
  have h1 : (mob.localTriv i).continuousLinearMapAt ℝ z (dfun s z v) =
      sg j i z * mvfderiv (𝓡 1) (rd j s) z v := by
    rw [mob.localTriv_continuousLinearMapAt hz]
    simp only [dfun, ContinuousLinearMap.comp_apply]
    rw [mob.localTriv_symmL (mob.mem_baseSet_at z)]
    change sg j i z * (sg j j z * mvfderiv (𝓡 1) (rd j s) z v) = _
    rw [sg_self, one_mul]
  have h2 : rd i s =ᶠ[𝓝 z] fun y => sg j i z * rd j s y := by
    filter_upwards [sg_loc hzj hz] with y hy
    rw [rd_change i j, hy]
  have h3 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℝ) (rd i s) z
      (sg j i z • mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (rd j s) z) :=
    ((rd_mdiff hzj hs).hasMFDerivAt.const_smul (sg j i z)).congr_of_eventuallyEq h2
  rw [h1, mvfderiv, mvfderiv, h3.mfderiv]
  rfl

theorem dfun_isCov : IsCovariantDerivativeOn ℝ (I := 𝓡 1) (V := mob.Fiber) dfun univ where
  add {σ σ' x} hσ hσ' _ := by
    have hx : x ∈ arc (mob.indexAt x) := mob.mem_baseSet_at x
    have h : rd (mob.indexAt x) (σ + σ') = rd (mob.indexAt x) σ + rd (mob.indexAt x) σ' := by
      funext y
      exact map_add (mob.coordChange (mob.indexAt y) (mob.indexAt x) y) (σ y) (σ' y)
    simp only [dfun]
    rw [h, mvfderiv_add (rd_mdiff hx hσ) (rd_mdiff hx hσ')]
    exact ContinuousLinearMap.comp_add _ _ _
  leibniz {σ g x} hσ hg _ := by
    have hx : x ∈ arc (mob.indexAt x) := mob.mem_baseSet_at x
    have h : rd (mob.indexAt x) (g • σ) = g • rd (mob.indexAt x) σ := by
      funext y
      exact map_smul (mob.coordChange (mob.indexAt y) (mob.indexAt x) y) (g y) (σ y)
    ext v
    simp only [dfun]
    rw [h, mvfderiv_smul hg (rd_mdiff hx hσ)]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    congr 2
    have := (mob.localTriv (mob.indexAt x)).symmL_continuousLinearMapAt (R := ℝ) hx (σ x)
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      if_pos (show x ∈ (mob.localTriv (mob.indexAt x)).baseSet from hx)] at this
    exact this

/-- The flat connection of the Moebius bundle. -/
noncomputable def flat : CovariantDerivative (𝓡 1) ℝ mob.Fiber := ⟨dfun, dfun_isCov⟩

theorem flat_smooth : ContMDiffCovariantDerivative flat ∞ := by
  constructor
  constructor
  intro σ hσ
  rw [contMDiffOn_univ] at hσ ⊢
  replace hσ : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨x, σ x⟩ : TotalSpace ℝ mob.Fiber)) := by simpa using hσ
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hx₀ : x₀ ∈ arc (mob.indexAt x₀) := mob.mem_baseSet_at x₀
  have h1 : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (rd (mob.indexAt x₀) σ) x₀ :=
    ((mob.localTriv (mob.indexAt x₀)).contMDiffAt_section_iff (IB := 𝓡 1) hx₀).1 (hσ x₀)
  have h2 := h1.mfderiv_const (m := ∞) (by simp)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(arc_open (mob.indexAt x₀)).mem_nhds hx₀] with y hy
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, TangentBundle.continuousLinearMapAt_model_space, id]
  exact read_dfun hy ((hσ y).mdifferentiableAt (by simp)) _

theorem same_sign {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ x ∈ Icc a b, f x ≠ 0) : 0 < f a * f b := by
  by_contra h
  have h1 : f a ≠ 0 := h0 a (left_mem_Icc.2 hab)
  have h2 : f b ≠ 0 := h0 b (right_mem_Icc.2 hab)
  have h3 : f a * f b < 0 := lt_of_le_of_ne (not_lt.1 h) (mul_ne_zero h1 h2)
  have : (0 : ℝ) ∈ f '' Icc a b := by
    rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact intermediate_value_Icc' hab hf ⟨h5.le, h4.le⟩
    · exact intermediate_value_Icc hab hf ⟨h4.le, h5.le⟩
  obtain ⟨x, hx, hx0⟩ := this
  exact h0 x hx hx0

theorem section_zero (W : ∀ z, mob.Fiber z)
    (hW : Continuous (fun z ↦ (⟨z, W z⟩ : TotalSpace ℝ mob.Fiber))) : ∃ z, W z = 0 := by
  by_contra hne
  push Not at hne
  have hrc : ∀ i, ContinuousOn (rd i W) (arc i) := fun i =>
    continuous_snd.comp_continuousOn ((mob.localTriv i).continuousOn.comp hW.continuousOn
      (fun z hz => ((mob.localTriv i).mem_source).2 hz))
  have hr0 : ∀ i, ∀ z ∈ arc i, rd i W z ≠ 0 := by
    intro i z hz h
    apply hne z
    have := (mob.localTriv i).symmL_continuousLinearMapAt (R := ℝ) hz (W z)
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      if_pos (show z ∈ (mob.localTriv i).baseSet from hz)] at this
    rw [← this]
    change (mob.localTriv i).symmL ℝ z (rd i W z) = 0
    rw [h, map_zero]
  have hexp : ∀ (i : Bool) (a b : ℝ), a ≤ b → (∀ θ ∈ Icc a b, Circle.exp θ ∈ arc i) →
      0 < rd i W (Circle.exp a) * rd i W (Circle.exp b) := by
    intro i a b hab h
    exact same_sign (f := fun θ => rd i W (Circle.exp θ)) hab
      ((hrc i).comp Circle.exp.continuous.continuousOn h) (fun θ hθ => hr0 i _ (h θ hθ))
  have hre : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := fun θ => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h1 := hexp false (-(Real.pi / 2)) (Real.pi / 2) (by linarith [Real.pi_pos]) (by
    intro θ hθ h
    have := Real.cos_nonneg_of_mem_Icc hθ
    rw [← hre, h] at this
    norm_num at this)
  have h2 := hexp true (Real.pi / 2) (3 * Real.pi / 2) (by linarith [Real.pi_pos]) (by
    intro θ hθ h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
    rw [← hre, h] at this
    norm_num at this)
  have h3 : Circle.exp (3 * Real.pi / 2) = Circle.exp (-(Real.pi / 2)) := by
    rw [show 3 * Real.pi / 2 = -(Real.pi / 2) + 2 * Real.pi by ring, Circle.exp_add_two_pi]
  rw [h3, rd_change true false W (Circle.exp (Real.pi / 2)),
    rd_change true false W (Circle.exp (-(Real.pi / 2)))] at h2
  have h4 : sg false true (Circle.exp (Real.pi / 2)) = 1 := by simp [sg]
  have h5 : sg false true (Circle.exp (-(Real.pi / 2))) = -1 := by
    rw [sg, if_neg]; simp
  rw [h4, h5] at h2
  nlinarith

theorem mob_nontrivial : ¬ ∃ e : Trivialization ℝ (π ℝ mob.Fiber), e.baseSet = univ ∧
    e.IsLinear ℝ := by
  rintro ⟨e, he, hl⟩
  have hb : ∀ z, z ∈ e.baseSet := fun z => by rw [he]; trivial
  obtain ⟨z, hz⟩ := section_zero (fun z => e.symm z 1) (by
    have h1 : ContinuousOn (fun z : Circle => e.toOpenPartialHomeomorph.symm (z, (1 : ℝ))) univ :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp (by fun_prop)
        (fun z _ => e.mem_target.2 (hb z))
    rw [← continuousOn_univ]
    refine h1.congr fun z _ => ?_
    exact e.mk_symm (hb z) 1)
  have h2 := e.apply_mk_symm (hb z) (1 : ℝ)
  have h3 := e.zeroSection ℝ (hb z)
  rw [zeroSection, ← hz, h2] at h3
  exact one_ne_zero (congrArg Prod.snd h3)

theorem orbit_misses {X : ∀ x : Circle, TangentSpace (𝓡 1) x} {γ : ℝ → Circle}
    (hγ : IsMIntegralCurve γ X) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    {p : Circle} (hp : ∀ t, γ t ≠ p) : ∃ t, X (γ t) = 0 := by
  have : IsManifold (𝓡 1) 1 Circle := inferInstance
  have hsrc : ∀ t, γ t ∈ (extChartAt (𝓡 1) (-p)).source := by
    intro t
    rw [extChartAt_source]
    have h : (chartAt (EuclideanSpace ℝ (Fin 1)) (-p)).source = {p}ᶜ := by
      have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
      have h' : (chartAt (EuclideanSpace ℝ (Fin 1)) (-p)).source = {-(-p)}ᶜ :=
        stereographic'_source (n := 1) (-(-p) : Metric.sphere (0 : ℂ) 1)
      rwa [neg_neg] at h'
    rw [h]
    exact hp t
  let L : ∀ t, EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun t =>
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡 1) (-p)) (γ t)
  have hder : ∀ t, HasDerivAt (fun r => extChartAt (𝓡 1) (-p) (γ r) 0) (L t (X (γ t)) 0) t := by
    intro t
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (fun r => extChartAt (𝓡 1) (-p) (γ r)) t
        ((L t).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) :=
      HasMFDerivAt.comp t (mdifferentiableAt_extChartAt
        (by simpa using hsrc t)).hasMFDerivAt (hγ t)
    let x' : EuclideanSpace ℝ (Fin 1) := X (γ t)
    have h1' : HasFDerivAt (fun r => extChartAt (𝓡 1) (-p) (γ r))
        ((L t).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x')) t := hasMFDerivAt_iff_hasFDerivAt.1 h1
    have h2 := h1'.hasDerivAt
    have h3 : ((L t).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x')) (1 : ℝ) = L t (X (γ t)) := by
      change L t ((1 : ℝ) • x') = _
      rw [one_smul]
    have h4 : HasDerivAt (fun r => extChartAt (𝓡 1) (-p) (γ r)) (L t (X (γ t))) t := h3 ▸ h2
    exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t h4
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero hT
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (by
      have := hper 0
      rw [zero_add] at this
      simp only [this]) (fun t _ => hder t)
  refine ⟨c, ?_⟩
  have h1 : L c (X (γ c)) = 0 := by
    ext i
    rw [Subsingleton.elim i 0, hc]; rfl
  obtain ⟨M, hM⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 1) (hsrc c)
  apply M.injective
  rw [map_zero]
  exact (congrArg (fun f => f (X (γ c))) hM).trans h1

theorem mob_rolle {X : ∀ x : Circle, TangentSpace (𝓡 1) x}
    (hX : ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle (𝓡 1) Circle)))
    {γ : ℝ → Circle} (hγ : IsMIntegralCurve γ X) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (s : ∀ z, mob.Fiber z)
    (hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨x, s x⟩ : TotalSpace ℝ mob.Fiber))) :
    ∃ t, flat s (γ t) (X (γ t)) = 0 := by
  by_cases h : ∃ p, ∀ t, γ t ≠ p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨t, ht⟩ := orbit_misses hγ hT hper hp
    exact ⟨t, by rw [ht, map_zero]⟩
  · push Not at h
    have := flat_smooth
    obtain ⟨z, hz⟩ := section_zero (cov flat X s) (cov_smooth flat hX hs).continuous
    obtain ⟨t, rfl⟩ := h z
    exact ⟨t, hz⟩

end moebius
end OMA.P_mo_182682_c2

open OMA.P_mo_182682_c2 OMA.S_mo_182682_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_182682_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n M _ _ _ _ F _ _ _ V _ _ _ _ _ _ _ _ _ D _ hex hR hpos
    obtain ⟨X, γ, hX, hγ, ⟨T, hT, hper⟩, hne⟩ := hex
    by_contra h1
    obtain ⟨s, hs, hs'⟩ := partA (by omega) D hX hγ hT hper hne
    obtain ⟨t, ht⟩ := hR X hX γ ⟨hγ, ⟨T, hT, hper⟩, hne⟩ s hs
    exact hs' t ht
  · refine ⟨mob.Fiber, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, flat, flat_smooth, ?_,
      mob_nontrivial⟩
    rintro X hX γ ⟨hγ, ⟨T, hT, hper⟩, -⟩ s hs
    exact mob_rolle hX hγ hT hper s hs
