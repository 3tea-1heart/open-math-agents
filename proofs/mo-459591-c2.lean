import OMAStatements.S_mo_459591_c2
open scoped Distributions BoundedContinuousFunction Topology ContDiff
open Filter TopologicalSpace

namespace OMA.P_mo_459591_c2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem countable_DK (K : Compacts E) : (uniformity 𝓓_{K}(E, F)).IsCountablyGenerated := by
  rw [ContDiffMapSupportedIn.uniformSpace_eq_iInf, iInf_uniformity]
  have : ∀ i : ℕ, (@uniformity 𝓓_{K}(E, F) (UniformSpace.comap
      (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i) inferInstance)).IsCountablyGenerated := by
    intro i
    rw [uniformity_comap]
    infer_instance
  infer_instance

theorem taylor_lim (u : ℕ → E → F) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (g : ∀ i : ℕ, E → (E [×i]→L[ℝ] F))
    (hg : ∀ i, TendstoUniformly (fun n x => iteratedFDeriv ℝ i (u n) x) (g i) atTop) :
    HasFTaylorSeriesUpTo ∞ (fun x => (g 0 x).curry0) (fun x i => g i x) := by
  refine (hasFTaylorSeriesUpTo_top_iff' le_rfl).2 ⟨fun x => rfl, fun m x => ?_⟩
  refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun n y => iteratedFDeriv ℝ m (u n) y)
    (f' := fun n y => (iteratedFDeriv ℝ (m+1) (u n) y).curryLeft)
    (g' := fun y => (g (m+1) y).curryLeft) ?_ ?_ (fun y => (hg m).tendsto_at y) x
  · exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m+1) => E) F).isometry.uniformContinuous.comp_tendstoUniformly (hg (m+1))
  · intro n y
    exact ((hasFTaylorSeriesUpTo_top_iff' le_rfl).1 (hu n).ftaylorSeries).2 m y

theorem zero_lim (u : ℕ → E → F) (g : E [×0]→L[ℝ] F) (x : E) (h0 : ∀ n, u n x = 0)
    (h : Tendsto (fun n => iteratedFDeriv ℝ 0 (u n) x) atTop (𝓝 g)) : g.curry0 = 0 := by
  have h1 : ∀ n, iteratedFDeriv ℝ 0 (u n) x = 0 := by
    intro n
    ext v
    simpa using h0 n
  simp only [h1] at h
  rw [tendsto_nhds_unique h tendsto_const_nhds]
  rfl

theorem exists_lim (K : Compacts E) (u : ℕ → 𝓓_{K}(E, F))
    (g : ∀ i : ℕ, E → (E [×i]→L[ℝ] F))
    (hg : ∀ i, TendstoUniformly (fun n x => iteratedFDeriv ℝ i (u n) x) (g i) atTop) :
    ∃ f : 𝓓_{K}(E, F), ∀ i x, iteratedFDeriv ℝ i f x = g i x := by
  have hF := taylor_lim (fun n => u n) (fun n => (u n).contDiff) g hg
  refine ⟨⟨fun x => (g 0 x).curry0, hF.contDiff, fun x hx => ?_⟩, fun i x => ?_⟩
  · exact zero_lim (fun n => u n) (g 0 x) x (fun n => (u n).zero_on_compl hx)
      ((hg 0).tendsto_at x)
  · exact (hF.eq_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top) x).symm

theorem struct_apply {K : Compacts E} (i : ℕ) (f : 𝓓_{K}(E, F)) (x : E) :
    ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f x = iteratedFDeriv ℝ i f x :=
  congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ f) x

theorem struct_unif (K : Compacts E) (i : ℕ) : UniformContinuous
    fun f : 𝓓_{K}(E, F) => ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f :=
  uniformContinuous_pi.1 (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM
    (E := E) (F := F) (n := ⊤) (K := K) ℝ).uniformContinuous i

theorem cauchy_lim [CompleteSpace F] (K : Compacts E) (u : ℕ → 𝓓_{K}(E, F)) (hu : CauchySeq u) :
    ∃ g : ∀ i : ℕ, E →ᵇ (E [×i]→L[ℝ] F), ∀ i : ℕ, Tendsto
      (fun n => ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (u n)) atTop (𝓝 (g i)) :=
  Classical.skolem.1 fun i => cauchySeq_tendsto_of_complete ((struct_unif K i).comp_cauchySeq hu)

theorem tendsto_DK (K : Compacts E) (u : ℕ → 𝓓_{K}(E, F)) (f : 𝓓_{K}(E, F))
    (h : ∀ i : ℕ, Tendsto (fun n => ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i (u n)) atTop
      (𝓝 (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i f))) : Tendsto u atTop (𝓝 f) := by
  have e : (ContDiffMapSupportedIn.topologicalSpace : TopologicalSpace 𝓓_{K}(E, F)) =
    ⨅ (i : ℕ), induced (ContDiffMapSupportedIn.structureMapLM ℝ ⊤ i) inferInstance := rfl
  rw [e, nhds_iInf, tendsto_iInf]
  intro i
  rw [nhds_induced, tendsto_comap_iff]
  exact h i

theorem complete_DK [CompleteSpace F] (K : Compacts E) : CompleteSpace 𝓓_{K}(E, F) := by
  have hc := countable_DK (F := F) K
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨g, hg⟩ := cauchy_lim K u hu
  have hu' : ∀ i : ℕ, TendstoUniformly (fun n x => iteratedFDeriv ℝ i (u n) x) (g i) atTop := by
    intro i
    have e : (fun n x => iteratedFDeriv ℝ i (u n) x) =
        fun n x => ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i (u n) x :=
      funext fun n => funext fun x => (struct_apply i (u n) x).symm
    rw [e]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (hg i)
  obtain ⟨f, hf⟩ := exists_lim K u (fun i => g i) hu'
  refine ⟨f, tendsto_DK K u f fun i => ?_⟩
  have h : ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i f = g i :=
    BoundedContinuousFunction.ext fun x => (struct_apply i f x).trans (hf i x)
  have h' := hg i
  rw [← h] at h'
  exact h'

theorem barrelled_DK [CompleteSpace F] (K : Compacts E) : BarrelledSpace ℝ 𝓓_{K}(E, F) := by
  have := complete_DK (F := F) K
  have hc := countable_DK (F := F) K
  let := UniformSpace.pseudoMetricSpace 𝓓_{K}(E, F)
  infer_instance

theorem real_smul {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    [TopologicalSpace X] [ContinuousSMul ℂ X] : ContinuousSMul ℝ X :=
  IsScalarTower.continuousSMul ℂ

/-- A linear map from a barrelled space that is weakly continuous is continuous. -/
theorem cont_of_weak {Y X : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] [BarrelledSpace ℝ Y]
    [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
    (j : Y →ₗ[ℝ] X) (h : ∀ Λ : X →ₗ[ℂ] ℂ, Continuous Λ → Continuous fun y => Λ (j y)) : Continuous j := by
  have : ContinuousSMul ℝ X := IsScalarTower.continuousSMul ℂ
  have hq := with_gaugeSeminormFamily (𝕜 := ℝ) (E := X)
  refine hq.continuous_of_continuous_comp j fun s => ?_
  set p := gaugeSeminormFamily ℝ X s
  have hp : Continuous p := hq.continuous_seminorm s
  refine Seminorm.continuous_of_lowerSemicontinuous _ ?_
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hcl : IsClosed {x | p x ≤ r} := isClosed_le hp continuous_const
  have hcv : Convex ℝ {x | p x ≤ r} := by simpa using p.convexOn.convex_le r
  obtain ⟨Λ, v, h1, h2⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hcv hcl
    (x := j y) hy
  have ho : IsOpen {z | v < (Λ (j z)).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (h Λ.toLinearMap Λ.continuous))
  filter_upwards [ho.mem_nhds h2] with z hz hz'
  exact lt_asymm hz (h1 _ hz')

theorem smul_cont {Ω : Opens E} : ContinuousSMul ℂ 𝓓(Ω, ℂ) := by
  have hI : Continuous fun f : 𝓓(Ω, ℂ) => Complex.I • f := by
    have := (TestFunction.continuous_iff_continuous_comp (𝕜 := ℝ) (n := ⊤) (F := ℂ) (Ω := Ω)
      ((LinearMap.lsmul ℂ 𝓓(Ω, ℂ) Complex.I).restrictScalars ℝ)).2 (fun K hK => by
        have : Continuous fun f : 𝓓_{K}(E, ℂ) => TestFunction.ofSupportedIn hK (Complex.I • f) :=
          (TestFunction.continuous_ofSupportedIn hK).comp (continuous_const_smul Complex.I)
        exact this)
    exact this
  constructor
  have : (fun p : ℂ × 𝓓(Ω, ℂ) => p.1 • p.2) =
      fun p => p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    funext p
    ext x
    change p.1 * p.2 x = p.1.re • p.2 x + p.1.im • (Complex.I * p.2 x)
    rw [Complex.real_smul, Complex.real_smul]
    nth_rewrite 1 [← Complex.re_add_im p.1]
    ring
  rw [this]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hI.comp continuous_snd))
/-- The inclusion of the test functions supported in `K`, as a linear map. -/
noncomputable def incl {Ω : Opens E} {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    𝓓_{K}(E, ℂ) →ₗ[ℝ] 𝓓(Ω, ℂ) := (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap

end OMA.P_mo_459591_c2

open OMA.S_mo_459591_c2 OMA.P_mo_459591_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_459591_c2.main := by
  intro d
  refine ⟨⟨?_, ?_, ?_, fun Λ => Iff.rfl⟩, ?_⟩
  · exact inferInstanceAs (IsTopologicalAddGroup (TestSpace d))
  · exact smul_cont
  · exact inferInstanceAs (LocallyConvexSpace ℝ (TestSpace d))
  · rintro t ⟨h1, h2, h3, h4⟩
    have h2' : @ContinuousSMul ℝ (TestSpace d) _ _ t :=
      @real_smul (TestSpace d) _ _ _ _ t h2
    refine (TestFunction.topologicalSpace_le_iff (t := t)).2 ?_
    refine iSup₂_le fun K hK => ?_
    rw [← continuous_iff_coinduced_le]
    have hb := barrelled_DK (F := ℂ) K
    refine @cont_of_weak 𝓓_{K}(EuclideanSpace ℝ (Fin d), ℂ) (TestSpace d) _ _ _ _ _ hb _ _ _ _ t
      h1 h2 h3 (incl hK) fun Λ hΛ => ?_
    have h5 : @Continuous (TestSpace d) ℂ (lfTopology d) _ Λ := (h4 Λ).1 hΛ
    exact @Continuous.comp _ _ _ _ (lfTopology d) _ _ _ h5
      (TestFunction.continuous_ofSupportedIn hK)
