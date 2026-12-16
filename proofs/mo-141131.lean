import OMAStatements.S_mo_141131
import Mathlib

open MeasureTheory Set Filter Topology TopologicalSpace UniformSpace

lemma oma_polish {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] : PolishSpace Y := by
  letI : MetricSpace Y := metrizableSpaceMetric Y
  let c : Y → Completion Y := Completion.coe'
  have hc : IsEmbedding c := Completion.coe_isometry.isEmbedding
  have hd : DenseRange c := Completion.denseRange_coe
  have hop : IsOpen (range c) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨y, rfl⟩
    obtain ⟨s, hs, hy, hk⟩ := exists_isOpen_mem_isCompact_closure y
    obtain ⟨t, ht, hst⟩ := hc.isInducing.isOpen_iff.mp hs
    have hcy : c y ∈ t := by simpa [← hst] using hy
    refine mem_of_superset (ht.mem_nhds hcy) ?_
    have he : c '' s = t ∩ range c := by rw [← hst, image_preimage_eq_inter_range]
    have hsub : t ⊆ closure (c '' s) := by
      rw [he]
      intro q hq
      rw [mem_closure_iff]
      intro o ho hqo
      obtain ⟨p, hp, ⟨a, rfl⟩⟩ := hd.inter_open_nonempty (o ∩ t) (ho.inter ht) ⟨q, hqo, hq⟩
      exact ⟨c a, hp.1, hp.2, mem_range_self _⟩
    have hh : closure (c '' s) ⊆ c '' closure s :=
      closure_minimal (image_mono subset_closure) (hk.image hc.continuous).isClosed
    exact hsub.trans (hh.trans (image_subset_range _ _))
  have : PolishSpace (range c) := hop.polishSpace
  exact hc.toHomeomorph.isClosedEmbedding.polishSpace

lemma oma_shift {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : G → Prop} (hP : ∀ᶠ a in residual G, P a) (g : G) :
    ∀ᶠ a in residual G, P (a * g) := by
  have h := (Homeomorph.mulRight g).residual_map_eq
  rw [← h] at hP
  exact hP

lemma oma_closed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableSMul₂ G X] (x : X) :
    IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G) := by
  classical
  apply isClosed_of_closure_subset
  intro g hg
  rcases mem_closure_iff_seq_limit.mp hg with ⟨u, hu, hlim⟩
  rcases exists_countable_separating X MeasurableSet univ with ⟨S, hS, hm, hsep⟩
  have hpart (v : G) (vv : ℕ → G) (hv : ∀ n, vv n • x = x)
      (hl : Tendsto vv atTop (𝓝 v)) :
      ∀ᶠ a in residual G, ∀ s : S, (a * v) • x ∈ (s : Set X) → a • x ∈ (s : Set X) := by
    have : Countable S := hS.to_subtype
    apply eventually_countable_forall.mpr
    intro s
    let B : Set G := (fun a : G => a • x) ⁻¹' (s : Set X)
    have hB : MeasurableSet B := (hm s s.2).preimage (measurable_id.smul measurable_const)
    obtain ⟨U, hU, hBU⟩ := hB.residualEq_isOpen
    have hiff : ∀ᶠ a in residual G, a ∈ B ↔ a ∈ U := hBU.mono fun _ h => Iff.of_eq h
    have h₁ := oma_shift hiff v
    have h₂ : ∀ᶠ a in residual G, ∀ n, (a * vv n ∈ B ↔ a * vv n ∈ U) := by
      apply eventually_countable_forall.mpr
      intro n
      exact oma_shift hiff (vv n)
    filter_upwards [h₁, h₂] with a ha hb hav
    have hlim' : Tendsto (fun n => a * vv n) atTop (𝓝 (a * v)) := tendsto_const_nhds.mul hl
    obtain ⟨n, hn⟩ := (hlim'.eventually (hU.mem_nhds (ha.mp hav))).exists
    have hmem := (hb n).mpr hn
    simpa [B, mul_smul, hv n] using hmem
  have hforward := hpart g u hu hlim
  have hback := oma_shift (hpart g⁻¹ (fun n => (u n)⁻¹)
    (fun n => (MulAction.stabilizer G x).inv_mem (hu n)) hlim.inv) g
  have hne : (residual G).NeBot := by
    apply Filter.neBot_iff.mpr
    intro h
    have hempty : (∅ : Set G) ∈ residual G := by rw [h]; simp
    exact (dense_of_mem_residual hempty).nonempty.ne_empty rfl
  obtain ⟨a, ha, hb⟩ := (hforward.and hback).exists
  have e : (a * g) • x = a • x := by
    apply hsep _ (mem_univ _) _ (mem_univ _)
    intro s hs
    exact ⟨ha ⟨s, hs⟩, by simpa [mul_assoc] using hb ⟨s, hs⟩⟩
  change g • x = x
  exact (MulAction.injective a) (by simpa [mul_smul] using e)

lemma oma_quot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (x : X) [IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G)]
    (ρ : @Measure (G ⧸ MulAction.stabilizer G x) (borel _))
    (hp : IsProbabilityMeasure ρ) (hi : SMulInvariantMeasure G _ ρ) :
    ∃ η : Measure X, IsProbabilityMeasure η ∧ SMulInvariantMeasure G X η ∧
      ∀ᵐ y ∂η, y ∈ MulAction.orbit G x := by
  let Q := G ⧸ MulAction.stabilizer G x
  letI : MeasurableSpace Q := borel _
  have : BorelSpace Q := ⟨rfl⟩
  have : PolishSpace Q := oma_polish
  let p : G → Q := QuotientGroup.mk
  have hm : Measurable p := QuotientGroup.continuous_mk.measurable
  have hp' : Function.Surjective p := QuotientGroup.mk_surjective
  let f : Q → X := MulAction.ofQuotientStabilizer G x
  have hf : Measurable f := (hm.measurable_comp_iff_of_surjective hp').mp (by
    change Measurable (fun a : G => a • x)
    exact measurable_id.smul measurable_const)
  have heq : ∀ (g : G) (q : Q), f (g • q) = g • f q := by
    intro g q
    obtain ⟨a, rfl⟩ := hp' q
    change (g * a) • x = g • (a • x)
    exact mul_smul g a x
  have hfi : Function.Injective f :=
    Subtype.val_injective.comp (MulAction.orbitEquivQuotientStabilizer G x).symm.injective
  have hfr : range f = MulAction.orbit G x := by
    rw [← hp'.range_comp f]
    rfl
  refine ⟨ρ.map f, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_⟩
  · constructor
    intro g s hs
    rw [Measure.map_apply hf (hs.preimage (measurable_const_smul g)), Measure.map_apply hf hs]
    have hpre : f ⁻¹' ((fun y : X => g • y) ⁻¹' s) = (fun q : Q => g • q) ⁻¹' (f ⁻¹' s) := by
      ext q
      change g • f q ∈ s ↔ f (g • q) ∈ s
      rw [heq]
    rw [hpre]
    exact hi.measure_preimage_smul g (hs.preimage hf)
  · rw [ae_map_iff hf.aemeasurable (by rw [← hfr]; exact (hf.measurableEmbedding hfi).measurableSet_range)]
    exact Eventually.of_forall fun q => hfr ▸ mem_range_self q

lemma oma_transport {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (m : Measure G) [SigmaFinite m] [NeZero m] [m.IsMulRightInvariant]
    (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν]
    {S : Set X} (hm : MeasurableSet S) (hS : ∀ᵐ y ∂ν, y ∈ S) :
    ∀ᵐ x ∂ν, ∀ (η : Measure X) [IsProbabilityMeasure η] [SMulInvariantMeasure G X η],
      (∀ᵐ y ∂η, y ∈ MulAction.orbit G x) → ∀ᵐ y ∂η, y ∈ S := by
  have hm₁ : MeasurableSet {p : G × X | p.1 • p.2 ∈ S} := hm.preimage (measurable_fst.smul measurable_snd)
  have lift (η : Measure X) [IsProbabilityMeasure η] :
      (∀ᵐ g ∂m, ∀ᵐ x ∂η, g • x ∈ S) ↔ (∀ᵐ x ∂η, ∀ᵐ g ∂m, g • x ∈ S) :=
    Measure.ae_ae_comm hm₁
  have h₁ : ∀ᵐ g ∂m, ∀ᵐ x ∂ν, g • x ∈ S := Eventually.of_forall fun g =>
    (measurePreserving_smul g ν).quasiMeasurePreserving.ae hS
  filter_upwards [(lift ν).mp h₁] with x hx
  intro η _ _ horb
  have h₂ : ∀ᵐ y ∂η, ∀ᵐ g ∂m, g • y ∈ S := by
    filter_upwards [horb] with y hy
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    simpa [mul_smul] using (measurePreserving_mul_right m a).quasiMeasurePreserving.ae hx
  obtain ⟨g, hg⟩ := ((lift η).mpr h₂).exists
  have hh := (measurePreserving_smul g⁻¹ η).quasiMeasurePreserving.ae hg
  simpa [smul_smul] using hh

lemma oma_const {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] {f : X → ℝ} (hf : AEStronglyMeasurable f ν)
    (hi : ∀ g : G, (fun x => f (g • x)) =ᵐ[ν] f) :
    ∃ c : ℝ, f =ᵐ[ν] fun _ => c := by
  classical
  let F := hf.mk f
  have hm : Measurable F := hf.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[ν] F := hf.ae_eq_mk
  have hF (g : G) : (fun x => F (g • x)) =ᵐ[ν] F := by
    have hp : MeasurePreserving (fun x : X => g • x) ν ν := measurePreserving_smul g ν
    filter_upwards [hp.quasiMeasurePreserving.ae he, he, hi g] with x h₁ h₂ h₃
    exact h₁.symm.trans (h₃.trans h₂)
  obtain ⟨S, hS, hsm, hsep⟩ := exists_countable_separating ℝ MeasurableSet univ
  have : Countable S := hS.to_subtype
  have hset (s : S) : ∃ b : Prop, ∀ᵐ x ∂ν, F x ∈ (s : Set ℝ) ↔ b := by
    have hh : ∀ g : G, (fun x : X => g • x) ⁻¹' (F ⁻¹' (s : Set ℝ)) =ᵐ[ν] F ⁻¹' (s : Set ℝ) := by
      intro g
      filter_upwards [hF g] with x hx
      exact congrArg (fun r => r ∈ (s : Set ℝ)) hx
    obtain ⟨b, hb⟩ := (aeconst_of_forall_preimage_smul_ae_eq G
      ((hsm s s.2).preimage hm).nullMeasurableSet hh).eventuallyEq_const
    exact ⟨b, hb.mono fun _ h => Iff.of_eq h⟩
  choose b hb using hset
  have H := eventually_countable_forall.mpr hb
  obtain ⟨x₀, hx₀⟩ := H.exists
  refine ⟨F x₀, he.trans ?_⟩
  filter_upwards [H] with x hx
  apply hsep _ (mem_univ _) _ (mem_univ _)
  intro s hs
  exact (hx ⟨s, hs⟩).trans (hx₀ ⟨s, hs⟩).symm

lemma oma_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {u v : E} (hu : u ∈ K) (hv : v ∈ K)
    (h₁ : ‖(0 : E) - u‖ = ⨅ w : K, ‖(0 : E) - (w : E)‖)
    (h₂ : ‖(0 : E) - v‖ = ⨅ w : K, ‖(0 : E) - (w : E)‖) : u = v := by
  have a := (norm_eq_iInf_iff_real_inner_le_zero hK hu).mp h₁ v hv
  have b := (norm_eq_iInf_iff_real_inner_le_zero hK hv).mp h₂ u hu
  have c : inner ℝ (u - v) (u - v) ≤ 0 := by
    simp only [zero_sub, inner_neg_left, inner_sub_right] at a b
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  rw [real_inner_self_eq_norm_sq] at c
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u - v‖]))

set_option maxHeartbeats 900000 in
lemma oma_test {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]
    [MeasurableConstSMul G X] (ν : Measure X) [IsProbabilityMeasure ν]
    [ErgodicSMul G X ν] (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂ν, x ∈ S) ∧
      ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] [SMulInvariantMeasure G X ρ],
        (∀ᵐ x ∂ρ, x ∈ S) → ∫ x, f x ∂ρ = ∫ x, f x ∂ν := by
  classical
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  let E := Lp ℝ 2 ν
  have hInt (ρ : Measure X) [IsProbabilityMeasure ρ] (F : X → ℝ)
      (hm : Measurable F) (hB : ∀ x, ‖F x‖ ≤ 1) : Integrable F ρ :=
    (MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hB) : MemLp F 1 ρ).integrable le_rfl
  let A : Set E := {u | ∃ F : X → ℝ, Measurable F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
    (u : X → ℝ) =ᵐ[ν] F ∧ ∀ (ρ : Measure X) [IsProbabilityMeasure ρ]
      [SMulInvariantMeasure G X ρ], (∫ x, F x ∂ρ) = ∫ x, f x ∂ρ}
  have hA : A.Nonempty := by
    have fm : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
    exact ⟨fm.toLp f, f, hf, hb, fm.coeFn_toLp, fun _ _ _ => rfl⟩
  have hC : Convex ℝ A := by
    rintro u ⟨F, hF, bF, eF, iF⟩ v ⟨H, hH, bH, eH, iH⟩ a b ha hb hab
    refine ⟨fun x => a * F x + b * H x, (hF.const_mul a).add (hH.const_mul b), ?_, ?_, ?_⟩
    · intro x
      calc
        ‖a * F x + b * H x‖ ≤ ‖a * F x‖ + ‖b * H x‖ := norm_add_le _ _
        _ = a * ‖F x‖ + b * ‖H x‖ := by rw [norm_mul, norm_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (bF x) ha) (mul_le_mul_of_nonneg_left (bH x) hb)
        _ = 1 := by simpa using hab
    · exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul a u).trans (eF.const_smul a)).add
        ((Lp.coeFn_smul b v).trans (eH.const_smul b)))
    · intro ρ _ _
      rw [integral_add ((hInt ρ F hF bF).const_mul a) ((hInt ρ H hH bH).const_mul b),
        integral_const_mul, integral_const_mul, iF ρ, iH ρ, ← add_mul, hab, one_mul]
  let K := closure A
  have hK : Convex ℝ K := hC.closure
  obtain ⟨u, hu, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hA.mono subset_closure) isClosed_closure.isComplete hK (0 : E)
  have hfix (g : G) : (fun x => (u : X → ℝ) (g • x)) =ᵐ[ν] u := by
    let T : E →ₗᵢ[ℝ] E := Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_smul g ν)
    have hmap : MapsTo T A A := by
      rintro v ⟨H, hH, bH, eH, iH⟩
      refine ⟨fun x => H (g • x), hH.comp (measurable_const_smul g), fun x => bH _, ?_, ?_⟩
      · exact (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul g ν)).trans
          ((measurePreserving_smul g ν).quasiMeasurePreserving.ae eH)
      · intro ρ _ _
        rw [← integral_map_of_stronglyMeasurable (measurable_const_smul g) hH.stronglyMeasurable,
          (measurePreserving_smul g ρ).map_eq, iH ρ]
    have hv : T u ∈ K := (hmap.closure T.continuous) hu
    have hvmin : ‖(0 : E) - T u‖ = ⨅ w : K, ‖(0 : E) - (w : E)‖ := by
      simpa only [zero_sub, norm_neg, T.norm_map] using hmin
    have ee := oma_min hK hv hu hvmin hmin
    have hc := Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g ν)
    change (T u : X → ℝ) =ᵐ[ν] (fun x => (u : X → ℝ) (g • x)) at hc
    rw [ee] at hc
    exact hc.symm
  obtain ⟨c, hc⟩ := oma_const ν (Lp.aestronglyMeasurable u) hfix
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨ns, _, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  choose F hF bF eF iF using fun n => hv (ns n)
  have hconv : ∀ᵐ x ∂ν, Tendsto (fun n => F n x) atTop (𝓝 c) := by
    filter_upwards [ht, hc, eventually_countable_forall.mpr eF] with x hx hcx he
    convert hx using 1
    · exact funext fun n => (he n).symm
    · rw [hcx]
  let S : Set X := {x | Tendsto (fun n => F n x) atTop (𝓝 c)}
  have hS : MeasurableSet S := measurableSet_tendsto_fun hF measurable_const
  have hEq (ρ : Measure X) [IsProbabilityMeasure ρ] [SMulInvariantMeasure G X ρ]
      (hρ : ∀ᵐ x ∂ρ, x ∈ S) : (∫ x, f x ∂ρ) = c := by
    have H := tendsto_integral_of_dominated_convergence (μ := ρ) (f := fun _ => c) (fun _ => 1)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (bF n)) hρ
    simp only [iF, integral_const, probReal_univ, one_smul] at H
    exact tendsto_nhds_unique tendsto_const_nhds H
  refine ⟨S, hS, hconv, ?_⟩
  intro ρ _ _ hρ
  exact (hEq ρ hρ).trans (hEq ν hconv).symm

lemma oma_gen {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] :
  ∃ A : Set (Set X), A.Countable ∧ (∀ s ∈ A, MeasurableSet s) ∧
    ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      (∀ s ∈ A, μ s = ν s) → μ = ν := by
  classical
  let A := MeasurableSpace.countableGeneratingSet X
  have hAc : A.Countable := MeasurableSpace.countable_countableGeneratingSet
  have : Countable A := hAc.to_subtype
  let f : A → Set X := Subtype.val
  let B := piiUnionInter (fun i => {f i}) univ
  have hB : B = range (fun t : Finset A => ⋂ i ∈ t, f i) := by
    change piiUnionInter (fun i => {f i}) univ = _
    rw [piiUnionInter_singleton_left]
    ext s
    constructor
    · rintro ⟨t, -, ht⟩
      exact ⟨t, ht.symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, subset_univ _, ht.symm⟩
  have hgen : MeasurableSpace.generateFrom B = ‹MeasurableSpace X› := by
    change MeasurableSpace.generateFrom (piiUnionInter (fun i => {f i}) univ) = _
    rw [generateFrom_piiUnionInter_singleton_left]
    have he : {t : Set X | ∃ k ∈ (univ : Set A), f k = t} = A := by
      ext s
      constructor
      · rintro ⟨k, -, rfl⟩
        exact k.2
      · intro hs
        exact ⟨⟨s, hs⟩, mem_univ _, rfl⟩
    rw [he]
    exact MeasurableSpace.generateFrom_countableGeneratingSet
  have hpi : IsPiSystem B := isPiSystem_piiUnionInter _ (fun i => by
    intro s hs t ht _
    rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp ht, inter_self]
    exact mem_singleton _) _
  refine ⟨B, hB ▸ countable_range _, ?_, ?_⟩
  · intro s hs
    rw [← hgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  · intro μ ν _ _ h
    exact ext_of_generate_finite B hgen.symm hpi h (by simp)

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_141131.main := by
  classical
  intro G _ _ _ _ _ _ X _ _ ν _ _ _ hi hc he
  letI : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : PolishSpace G := oma_polish
  let m := (Measure.haar (G := G)).inv
  have : NeZero m := by
    constructor
    intro heq
    have hz : (0 : Measure G).inv = 0 := by rw [Measure.inv_def, Measure.map_zero]
    have h : Measure.haar (G := G) = 0 := by
      simpa [m, hz] using congrArg Measure.inv heq
    exact (NeZero.ne _) h
  obtain ⟨A, hAc, hAm, hAe⟩ := oma_gen (X := X)
  have : Countable A := hAc.to_subtype
  have htest (s : A) : ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂ν, x ∈ S) ∧
      ∀ (ρ : Measure X) [IsProbabilityMeasure ρ] [SMulInvariantMeasure G X ρ],
        (∀ᵐ x ∂ρ, x ∈ S) → ρ (s : Set X) = ν (s : Set X) := by
    have hs := hAm s s.2
    obtain ⟨S, hm, hn, ht⟩ := oma_test (G := G) ν ((s : Set X).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator hs) (fun x => by
        by_cases hx : x ∈ (s : Set X) <;> simp [hx])
    refine ⟨S, hm, hn, ?_⟩
    intro ρ _ _ hρ
    have h := ht ρ hρ
    simp [integral_indicator hs, measureReal_def] at h
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h
  choose S hSm hSn hSt using htest
  have ht (s : A) := oma_transport m ν (hSm s) (hSn s)
  obtain ⟨x, hco, hx⟩ := (hc.and (eventually_countable_forall.mpr ht)).exists
  have : IsClosed ((MulAction.stabilizer G x : Subgroup G) : Set G) := oma_closed x
  change ∃ ρ : @Measure (G ⧸ MulAction.stabilizer G x) (borel _),
    IsProbabilityMeasure ρ ∧ SMulInvariantMeasure G _ ρ at hco
  obtain ⟨ρ, hp, hρ⟩ := hco
  obtain ⟨η, hηp, hηi, hOrb⟩ := oma_quot x ρ hp hρ
  have heq : η = ν := hAe η ν fun s hs => hSt ⟨s, hs⟩ η (hx ⟨s, hs⟩ η hOrb)
  exact ⟨x, heq ▸ hOrb⟩