import OMAStatements.S_mo_295364

section
open scoped Manifold ContDiff Topology

namespace Mo295364Proof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Γ : Subgroup G) [DiscreteTopology Γ] {e₁ e₂ : OpenPartialHomeomorph G E}

lemma contDiffOn_trans_of_localInverse
    (hp : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ G))) (g₁ g₂ : G)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G) :
    let f := ((hp.localInverseAt g₁).trans e₁).symm.trans ((hp.localInverseAt g₂).trans e₂)
    ContDiffOn ℝ ∞ f f.source := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro f u hu
  obtain ⟨⟨hu, -⟩, hy, hz⟩ := hu
  set p := Quotient.mk (MulAction.orbitRel Γ G)
  set s := hp.localInverseAt g₂
  set y := e₁.symm u
  change (hp.localInverseAt g₁).symm y ∈ s.source at hy
  change s ((hp.localInverseAt g₁).symm y) ∈ e₂.source at hz
  rw [hp.localInverseAt_symm g₁] at hy hz
  have hΓ : ∀ w, p w ∈ s.source → s (p w) * w⁻¹ ∈ Γ := fun w hw ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact (hp.apply_localInverseAt_of_mem hw)
    change (g : G) * w = s (p w) at hg
    simp [← hg]
  have hev : ∀ᶠ w in 𝓝 y, s (p w) * w⁻¹ = s (p y) * y⁻¹ := by
    have h : Filter.Tendsto (fun w ↦ s (p w) * w⁻¹) (𝓝 y) (𝓝[(Γ : Set G)] (s (p y) * y⁻¹)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((s.continuousAt hy).comp hp.continuous.continuousAt).mul continuousAt_inv,
          (hp.continuous.continuousAt.eventually_mem (s.open_source.mem_nhds hy)).mono hΓ⟩
    rwa [IsDiscrete.nhdsWithin ⟨‹_›⟩ _ (hΓ y hy), Filter.tendsto_pure] at h
  have h : ContDiffAt ℝ ∞ (fun v ↦ e₂ (s (p y) * y⁻¹ * e₁.symm v)) u := by
    refine contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he₂ ?_).comp u
      (contMDiff_mul_left.contMDiffAt.comp u (contMDiffAt_symm_of_mem_maximalAtlas he₁ hu)))
    simpa [y] using hz
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(e₁.continuousAt_symm hu).eventually hev] with v hv
  show e₂ (s ((hp.localInverseAt g₁).symm (e₁.symm v))) = _
  rw [hp.localInverseAt_symm g₁, ← hv, inv_mul_cancel_right]

lemma quotient_data :
    ∃ hp : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ G)),
      letI := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
      IsManifold 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) ∧
        ∀ g, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ G, (hp.localInverseAt g).trans φ ∈
          IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (MulAction.orbitRel.Quotient Γ G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  have : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have : ProperlyDiscontinuousSMul Γ G := properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
  have hp : IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel Γ G)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap.isLocalHomeomorph
  let _ := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
  refine ⟨hp, (fun key ↦ ⟨{ compatible := ?_ }, key⟩) ?_⟩
  · rintro g φ hφ _ ⟨q, rfl⟩
    refine (fun h ↦ ⟨h, StructureGroupoid.symm _ h⟩) ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨(contDiffOn_trans_of_localInverse Γ hp _ _ hφ
        (IsManifold.chart_mem_maximalAtlas _)).mono Set.inter_subset_left,
      (contDiffOn_trans_of_localInverse Γ hp _ _ (IsManifold.chart_mem_maximalAtlas _)
        hφ).mono Set.inter_subset_left⟩
  · rintro _ _ ⟨q, rfl⟩ he'
    exact (key _ _ (IsManifold.chart_mem_maximalAtlas _) _ he').1

end Mo295364Proof

theorem OMA.solution : type_of% @OMA.S_mo_295364.main := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ _ Γ _ _ F _ _ _ H _ _ _ _ _ _ _ ι hι_inj hι_imm
  have hι_cont : Continuous ι := hι_imm.contMDiff.continuous
  let Δ : Subgroup H := Γ.comap ι
  have : DiscreteTopology Δ :=
    DiscreteTopology.preimage_of_continuous_injective (Γ : Set G) hι_cont hι_inj
  have : IsTopologicalGroup H := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  have : IsClosed (Δ : Set H) := Subgroup.isClosed_of_discrete
  obtain ⟨hq, hN, hqc⟩ := Mo295364Proof.quotient_data (E := F) Δ
  obtain ⟨hp, -, hpc⟩ := Mo295364Proof.quotient_data (E := E) Γ
  let _ := OMA.S_mo_295364.quotientChartedSpace (E := F) Δ
  let _ := OMA.S_mo_295364.quotientChartedSpace (E := E) Γ
  let f : MulAction.orbitRel.Quotient Δ H → MulAction.orbitRel.Quotient Γ G :=
    Quotient.map ι (by
      rintro _ b ⟨g, rfl⟩
      exact ⟨⟨ι g, g.2⟩, (map_mul ι _ _).symm⟩)
  have ⟨F', _, _, hιF⟩ := hι_imm
  refine ⟨F, ‹_›, ‹_›, ‹_›, _, _, inferInstance, ContinuousConstSMul.secondCountableTopology,
    _, hN, f, ?_, ⟨F', ‹_›, ‹_›, fun x ↦ ?_⟩,
    (Quotient.mk_surjective.range_comp f).symm.trans (Set.range_comp _ ι)⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    obtain ⟨g, hg⟩ := Quotient.exact hab
    change (g : G) * ι b = ι a at hg
    refine Quotient.sound ⟨⟨a * b⁻¹, ?_⟩, inv_mul_cancel_right a b⟩
    show ι (a * b⁻¹) ∈ Γ
    simp [← hg]
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective x
    have hι := hιF h
    let φ := hι.domChart
    let sG := hp.localInverseAt (ι h)
    have hU : IsOpen (ι ⁻¹' sG.target) := sG.open_target.preimage hι_cont
    refine .mk_of_continuousAt (hι_cont.quotient_map' _).continuousAt hι.equiv
      ((hq.localInverseAt h).trans (φ.restr (ι ⁻¹' sG.target))) (sG.trans hι.codChart)
      ⟨hq.apply_self_mem_localInverseAt_source, ?_⟩ ⟨hp.apply_self_mem_localInverseAt_source, ?_⟩
      (hqc _ _ (restr_mem_maximalAtlas _ hι.domChart_mem_maximalAtlas hU))
      (hpc _ _ hι.codChart_mem_maximalAtlas) fun v hv ↦ ?_
    · show (hq.localInverseAt h) (Quotient.mk _ h) ∈ (φ.restr _).source
      rw [hq.localInverseAt_apply_self]
      exact ⟨hι.mem_domChart_source, hU.interior_eq.symm ▸ hp.self_mem_localInverseAt_target⟩
    · show sG (Quotient.mk _ (ι h)) ∈ hι.codChart.source
      rw [hp.localInverseAt_apply_self]
      exact hι.mem_codChart_source
    · have hz : ι (φ.symm v) ∈ sG.target := (interior_subset ((φ.restr _).map_target hv.2.1).2 :)
      show hι.codChart (sG (f ((hq.localInverseAt h).symm (φ.symm v)))) = _
      rw [hq.localInverseAt_symm h]
      show hι.codChart (sG (Quotient.mk _ (ι (φ.symm v)))) = _
      rw [show sG (Quotient.mk _ (ι (φ.symm v))) = ι (φ.symm v) by
        rw [← hp.localInverseAt_symm (ι h)]
        exact sG.right_inv hz]
      exact hι.writtenInCharts ⟨hv.1, hv.2.1.1⟩

end
