import OMAStatements.S_mo_474509_c2
open Set Topology

namespace OMA.P_mo_474509_c2

/-- An irreducible cover of `K` inside a projective compact space is a retract without isolated points. -/
lemma exists_retract {B K : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace K] [CompactSpace K] [T2Space K] (hB : CompactT2.Projective B)
    (hK : ∀ x : K, ¬ IsOpen ({x} : Set K)) (ρ : B → K) (hρ : Continuous ρ)
    (hs : Function.Surjective ρ) :
    ∃ (E : Set B) (r : B → E), CompactSpace E ∧ ExtremallyDisconnected E ∧ Continuous r ∧
      (∀ x : E, r x = x) ∧ (∀ x : E, ¬ IsOpen ({x} : Set E)) ∧
      ∃ q : E → K, Continuous q ∧ Function.Surjective q := by
  obtain ⟨E, hE, honto, hmin⟩ := exists_compact_surjective_zorn_subset hρ hs
  have hqc : Continuous (E.domRestrict ρ) := hρ.comp continuous_subtype_val
  have hqs : Function.Surjective (E.domRestrict ρ) := by
    intro y
    obtain ⟨x, hx, hxy⟩ : y ∈ ρ '' E := by rw [honto]; trivial
    exact ⟨⟨x, hx⟩, hxy⟩
  obtain ⟨r, hr, hrρ⟩ := hB hρ hqc hqs
  have hrρ' : ∀ b, ρ (r b) = ρ b := fun b => congrFun hrρ b
  have hret : ∀ x : E, r x = x := by
    intro x
    by_contra hne
    obtain ⟨V, U, hV, hU, hxV, hxU, hVU⟩ := t2_separation hne
    let W : Set E := U ∩ (fun e : E => r e) ⁻¹' V
    have hW : IsOpen W := hU.inter (hV.preimage (hr.comp continuous_subtype_val))
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    refine hmin Wᶜ ?_ hW.isClosed_compl ?_
    · intro h
      have : x ∈ Wᶜ := by rw [h]; trivial
      exact this hxW
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨e, he⟩ := hqs y
      by_cases heW : e ∈ W
      · refine ⟨r e, fun h => ?_, ?_⟩
        · exact Set.disjoint_left.1 hVU heW.2 h.1
        · change ρ (r e) = y
          rw [hrρ']; exact he
      · exact ⟨e, heW, he⟩
  refine ⟨E, r, hE, ?_, hr, hret, ?_, E.domRestrict ρ, hqc, hqs⟩
  · apply CompactT2.Projective.extremallyDisconnected
    intro Y Z _ _ _ _ _ _ f g hf hg hgs
    obtain ⟨h, hh, hgh⟩ := hB (hf.comp hr) hg hgs
    refine ⟨fun e => h e, hh.comp continuous_subtype_val, funext fun e => ?_⟩
    have := congrFun hgh e
    simp only [Function.comp] at this ⊢
    rw [this, hret]
  · intro x hx
    have hcl : IsClosed (({x} : Set E)ᶜ) := hx.isClosed_compl
    have hne := hmin _ (by intro h; have : x ∈ ({x} : Set E)ᶜ := by rw [h]; trivial
                           exact this rfl) hcl
    apply hK (ρ x)
    have himg : IsClosed (E.domRestrict ρ '' ({x}ᶜ : Set E)) := (hcl.isCompact.image hqc).isClosed
    have : ({ρ x} : Set K) = (E.domRestrict ρ '' ({x}ᶜ : Set E))ᶜ := by
      ext y
      constructor
      · rintro rfl hy
        apply hne
        refine eq_univ_of_forall fun z => ?_
        obtain ⟨e, he⟩ := hqs z
        by_cases hex : e = x
        · subst hex
          rw [← he]; exact hy
        · exact ⟨e, hex, he⟩
      · intro hy
        obtain ⟨e, he⟩ := hqs y
        by_cases hex : e = x
        · subst hex; exact he.symm
        · exact absurd ⟨e, hex, he⟩ hy
    rw [this]
    exact himg.isOpen_compl

/-- An infinite compact extremally disconnected space maps onto `βℕ`. -/
lemma exists_onto_beta {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ExtremallyDisconnected M] [Infinite M] :
    ∃ f : M → StoneCech ℕ, Continuous f ∧ Function.Surjective f := by
  obtain ⟨U, hUi, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint M
  let Z : Set (M × StoneCech ℕ) := {p | ∀ n, p.1 ∈ U n → p.2 = stoneCechUnit n}
  have hZ : IsClosed Z := by
    have : Z = ⋂ n, ((Prod.fst ⁻¹' (U n)ᶜ) ∪ (Prod.snd ⁻¹' {stoneCechUnit n})) := by
      ext p
      simp only [Z, mem_ofPred_eq, mem_iInter, mem_union, mem_preimage, mem_compl_iff,
        mem_singleton_iff, imp_iff_not_or]
    rw [this]
    exact isClosed_iInter fun n => ((hUo n).isClosed_compl.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  have hsurj : Function.Surjective (fun z : Z => z.1.1) := by
    intro x
    by_cases h : ∃ n, x ∈ U n
    · obtain ⟨n, hn⟩ := h
      refine ⟨⟨(x, stoneCechUnit n), fun m hm => ?_⟩, rfl⟩
      by_cases hmn : m = n
      · rw [hmn]
      · exact absurd hn (Set.disjoint_left.1 (hUd hmn) hm)
    · exact ⟨⟨(x, stoneCechUnit 0), fun m hm => absurd ⟨m, hm⟩ h⟩, rfl⟩
  obtain ⟨s, hs, hs'⟩ := CompactT2.ExtremallyDisconnected.projective (A := M)
    (f := (id : M → M)) continuous_id
    (continuous_fst.comp continuous_subtype_val : Continuous (fun z : Z => z.1.1)) hsurj
  have hf : Continuous (fun x => (s x).1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp hs)
  refine ⟨fun x => (s x).1.2, hf, ?_⟩
  have hcl : IsClosed (range fun x => (s x).1.2) := (isCompact_range hf).isClosed
  have hsub : range (stoneCechUnit : ℕ → StoneCech ℕ) ⊆ range fun x => (s x).1.2 := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := (hUi n).nonempty
    refine ⟨x, (s x).2 n ?_⟩
    have : (s x).1.1 = x := congrFun hs' x
    rwa [this]
  intro y
  have : y ∈ closure (range (stoneCechUnit : ℕ → StoneCech ℕ)) := denseRange_stoneCechUnit y
  exact (hcl.closure_subset_iff.2 hsub) this

lemma isOpen_zero : IsOpen ({stoneCechUnit 0} : Set (StoneCech ℕ)) := by
  have hc : Continuous (fun n : ℕ => decide (n = 0)) := continuous_of_discreteTopology
  have hF := continuous_stoneCechExtend hc
  have hO : IsOpen (stoneCechExtend hc ⁻¹' {true}) := (isOpen_discrete _).preimage hF
  convert hO using 1
  ext x
  constructor
  · rintro rfl
    simp [stoneCechExtend_stoneCechUnit]
  · intro hx
    by_contra hne
    obtain ⟨n, hn⟩ := denseRange_stoneCechUnit.exists_mem_open
      (hO.inter (isOpen_compl_singleton (x := (stoneCechUnit 0 : StoneCech ℕ)))) ⟨x, hx, hne⟩
    have h1 := hn.1
    simp only [mem_preimage, stoneCechExtend_stoneCechUnit, mem_singleton_iff,
      decide_eq_true_eq] at h1
    exact hn.2 (by rw [h1]; rfl)

lemma exists_space : ∃ (E : Set (StoneCech ℕ)) (r : StoneCech ℕ → E), CompactSpace E ∧
    ExtremallyDisconnected E ∧ Continuous r ∧ (∀ x : E, r x = x) ∧
    (∀ x : E, ¬ IsOpen ({x} : Set E)) ∧
    ∃ f : E → StoneCech ℕ, Continuous f ∧ Function.Surjective f := by
  have hK : ∀ x : unitInterval, ¬ IsOpen ({x} : Set unitInterval) :=
    fun x => not_isOpen_singleton x
  have hd := TopologicalSpace.denseRange_denseSeq unitInterval
  have hc : Continuous (TopologicalSpace.denseSeq unitInterval) := continuous_of_discreteTopology
  have hρ := continuous_stoneCechExtend hc
  have hs : Function.Surjective (stoneCechExtend hc) := by
    have hcl : IsClosed (range (stoneCechExtend hc)) := (isCompact_range hρ).isClosed
    intro y
    refine hcl.closure_subset_iff.2 ?_ (hd y)
    rintro _ ⟨n, rfl⟩
    exact ⟨stoneCechUnit n, stoneCechExtend_stoneCechUnit hc n⟩
  obtain ⟨E, r, h1, h2, h3, h4, h5, q, hq, hqs⟩ :=
    exists_retract StoneCech.projective hK _ hρ hs
  have : Infinite unitInterval := (Set.Icc_infinite (zero_lt_one (α := ℝ))).to_subtype
  have : Infinite E := Infinite.of_surjective q hqs
  exact ⟨E, r, h1, h2, h3, h4, h5, exists_onto_beta⟩

variable {𝕜 : Type} [RCLike 𝕜]

/-- Composition with a continuous map, as an operator of norm at most one. -/
noncomputable def pull {M N : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N]
    [CompactSpace N] (f : M → N) (hf : Continuous f) : C(N, 𝕜) →L[𝕜] C(M, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun g => g.comp ⟨f, hf⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun g => by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
        exact fun x => g.norm_coe_le_norm _)

lemma pull_apply {M N : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N]
    [CompactSpace N] (f : M → N) (hf : Continuous f) (g : C(N, 𝕜)) (x : M) :
    pull f hf g x = g (f x) := rfl

lemma norm_pull_le {M N : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N]
    [CompactSpace N] (f : M → N) (hf : Continuous f) (g : C(N, 𝕜)) : ‖pull f hf g‖ ≤ ‖g‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun x => g.norm_coe_le_norm _

lemma exists_isometry {M N : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace N]
    [CompactSpace N] (f : M → N) (hf : Continuous f) (hs : Function.Surjective f) :
    Nonempty (C(N, 𝕜) →ₗᵢ[𝕜] C(M, 𝕜)) := by
  refine ⟨⟨(pull f hf : C(N, 𝕜) →L[𝕜] C(M, 𝕜)).toLinearMap, fun g => le_antisymm
    (norm_pull_le f hf g) ?_⟩⟩
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro y
  obtain ⟨x, rfl⟩ := hs y
  exact (pull f hf g).norm_coe_le_norm x

/-- Coordinatewise Hahn-Banach extension into `C(βℕ)`. -/
lemma ext_beta {E F : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (i : E →ₗᵢ[𝕜] F)
    (T : E →L[𝕜] C(StoneCech ℕ, 𝕜)) :
    ∃ S : F →L[𝕜] C(StoneCech ℕ, 𝕜), (∀ e : E, S (i e) = T e) ∧ ‖S‖ ≤ ‖T‖ := by
  have key : ∀ n : ℕ, ∃ φ : StrongDual 𝕜 F, (∀ e, φ (i e) = T e (stoneCechUnit n)) ∧
      ‖φ‖ ≤ ‖T‖ := by
    intro n
    let j := i.equivRange
    let ψ : StrongDual 𝕜 (LinearMap.range i.toLinearMap) :=
      LinearMap.mkContinuous
        { toFun := fun v => T (j.symm v) (stoneCechUnit n)
          map_add' := fun a b => by simp
          map_smul' := fun a b => by simp } ‖T‖ (fun v => by
            refine ((T (j.symm v)).norm_coe_le_norm _).trans ((T.le_opNorm _).trans ?_)
            rw [j.symm.norm_map])
    obtain ⟨φ, h1, h2⟩ := exists_extension_norm_eq _ ψ
    refine ⟨φ, fun e => ?_, h2 ▸ LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _⟩
    have := h1 (j e)
    have h3 : ((j e : LinearMap.range i.toLinearMap) : F) = i e := rfl
    rw [h3] at this
    rw [this]
    change T (j.symm (j e)) _ = _
    rw [j.symm_apply_apply]
  choose φ hφ hn using key
  have hb : ∀ v n, φ n v ∈ Metric.closedBall (0 : 𝕜) (‖T‖ * ‖v‖) := fun v n => by
    rw [mem_closedBall_zero_iff]
    exact ((φ n).le_opNorm v).trans (by gcongr; exact hn n)
  have hex : ∀ v, ∃ g : C(StoneCech ℕ, 𝕜), (∀ n, g (stoneCechUnit n) = φ n v) ∧
      ‖g‖ ≤ ‖T‖ * ‖v‖ := by
    intro v
    have : CompactSpace (Metric.closedBall (0 : 𝕜) (‖T‖ * ‖v‖)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hc : Continuous (fun n : ℕ => (⟨φ n v, hb v n⟩ : Metric.closedBall (0 : 𝕜) (‖T‖ * ‖v‖))) :=
      continuous_of_discreteTopology
    refine ⟨⟨fun x => (stoneCechExtend hc x).1,
      continuous_subtype_val.comp (continuous_stoneCechExtend hc)⟩, fun n => ?_, ?_⟩
    · change (stoneCechExtend hc (stoneCechUnit n)).1 = _
      rw [stoneCechExtend_stoneCechUnit]
    · rw [ContinuousMap.norm_le _ (by positivity)]
      exact fun x => mem_closedBall_zero_iff.1 (stoneCechExtend hc x).2
  choose G hG hGn using hex
  have ext' : ∀ f g : C(StoneCech ℕ, 𝕜), (∀ n, f (stoneCechUnit n) = g (stoneCechUnit n)) →
      f = g := fun f g h => DFunLike.coe_injective
    (denseRange_stoneCechUnit.equalizer f.continuous g.continuous (funext h))
  let S : F →L[𝕜] C(StoneCech ℕ, 𝕜) := LinearMap.mkContinuous
    { toFun := G
      map_add' := fun a b => ext' _ _ fun n => by simp [hG]
      map_smul' := fun a b => ext' _ _ fun n => by simp [hG] } ‖T‖ hGn
  refine ⟨S, fun e => ext' _ _ fun n => ?_, LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _⟩
  change G (i e) _ = _
  rw [hG, hφ]

/-- Metric property which separates the two spaces: two unit balls meet in a compact set with more
than one point. -/
def P (X : Type) [NormedAddCommGroup X] : Prop :=
  ∃ p q a b : X, a ≠ b ∧ a ∈ Metric.closedBall p 1 ∩ Metric.closedBall q 1 ∧
    b ∈ Metric.closedBall p 1 ∩ Metric.closedBall q 1 ∧
    IsCompact (Metric.closedBall p 1 ∩ Metric.closedBall q 1)

lemma P.transfer {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] (h : P X)
    (f : X → Y) (hf : Isometry f) (hs : Function.Surjective f) : P Y := by
  obtain ⟨p, q, a, b, hab, ha, hb, hc⟩ := h
  have hball : ∀ p, f '' Metric.closedBall p 1 = Metric.closedBall (f p) 1 := by
    intro p
    ext y
    obtain ⟨x, rfl⟩ := hs y
    simp [hf.injective.eq_iff, hf.dist_eq]
  have himg : f '' (Metric.closedBall p 1 ∩ Metric.closedBall q 1) =
      Metric.closedBall (f p) 1 ∩ Metric.closedBall (f q) 1 := by
    rw [image_inter hf.injective, hball, hball]
  exact ⟨f p, f q, f a, f b, hf.injective.ne hab, himg ▸ mem_image_of_mem f ha,
    himg ▸ mem_image_of_mem f hb, himg ▸ hc.image hf.continuous⟩

lemma P_of_isolated {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] (u : M)
    (hu : IsOpen ({u} : Set M)) : P C(M, 𝕜) := by
  classical
  have hcl : IsClopen ({u} : Set M) := ⟨isClosed_singleton, hu⟩
  let e : C(M, 𝕜) := ⟨Set.indicator {u} (fun _ => 1), continuous_const.indicator (by
    intro a ha; rw [hcl.frontier_eq] at ha; exact absurd ha (notMem_empty _))⟩
  have heu : e u = 1 := by change Set.indicator {u} (fun _ => (1 : 𝕜)) u = 1; simp
  have hex : ∀ x, x ≠ u → e x = 0 := fun x hx => by
    change Set.indicator {u} (fun _ => (1 : 𝕜)) x = 0; simp [hx]
  have mem : ∀ g : C(M, 𝕜), g ∈ Metric.closedBall (1 - e) 1 ∩ Metric.closedBall (-(1 - e)) 1 ↔
      ∃ c ∈ Metric.closedBall (0 : 𝕜) 1, c • e = g := by
    intro g
    rw [mem_inter_iff, mem_closedBall_iff_norm, mem_closedBall_iff_norm,
      ContinuousMap.norm_le _ zero_le_one, ContinuousMap.norm_le _ zero_le_one]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨g u, ?_, ?_⟩
      · have := h1 u
        simpa [heu] using this
      · ext x
        by_cases hx : x = u
        · subst hx; simp [heu]
        · have a1 : ‖g x - 1‖ ≤ 1 := by simpa [hex x hx] using h1 x
          have a2 : ‖g x + 1‖ ≤ 1 := by simpa [hex x hx] using h2 x
          have := parallelogram_law_with_norm 𝕜 (g x) 1
          have h0 : ‖g x‖ = 0 := by
            rw [norm_one] at this
            nlinarith [norm_nonneg (g x), norm_nonneg (g x - 1), norm_nonneg (g x + 1)]
          simp [hex x hx, norm_eq_zero.1 h0]
    · rintro ⟨c, hc, rfl⟩
      rw [mem_closedBall_zero_iff] at hc
      constructor <;> intro x <;> by_cases hx : x = u
      · subst hx; simpa [heu] using hc
      · simp [hex x hx]
      · subst hx; simpa [heu] using hc
      · simp [hex x hx]
  refine ⟨1 - e, -(1 - e), 0, e, ?_, (mem 0).2 ⟨0, by simp, by simp⟩,
    (mem e).2 ⟨1, by simp, by simp⟩, ?_⟩
  · intro h
    have := congrArg (fun g : C(M, 𝕜) => g u) h
    simp [heu] at this
  · have : Metric.closedBall (1 - e) 1 ∩ Metric.closedBall (-(1 - e)) 1 =
        (fun c : 𝕜 => c • e) '' Metric.closedBall (0 : 𝕜) 1 := by
      ext g; exact mem g
    rw [this]
    exact (isCompact_closedBall _ _).image (by fun_prop)

lemma not_P {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (hM : ∀ x : M, ¬ IsOpen ({x} : Set M)) : ¬ P C(M, 𝕜) := by
  rintro ⟨p, q, a, b, hab, ha, hb, hc⟩
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ b x := by
    by_contra h
    push Not at h
    exact hab (ContinuousMap.ext h)
  set δ := ‖b x - a x‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hx.symm)
  obtain ⟨t, htS, htf, hcov⟩ := hc.finite_cover_balls (e := δ / 10) (by positivity)
  have hU : ∀ᶠ y in 𝓝 x, ∀ g ∈ t, ‖g y - g x‖ < δ / 10 := by
    rw [Filter.eventually_all_finite htf]
    intro g _
    have := (g.continuous.tendsto x).eventually (Metric.ball_mem_nhds (g x) (ε := δ / 10)
      (by positivity))
    filter_upwards [this] with y hy
    rwa [← dist_eq_norm]
  have hS : ∀ᶠ y in 𝓝 x, ∀ g ∈ Metric.closedBall p 1 ∩ Metric.closedBall q 1,
      ‖g y - g x‖ < 3 * δ / 10 := by
    filter_upwards [hU] with y hy g hg
    obtain ⟨s, hs, hgs⟩ := mem_iUnion₂.1 (hcov hg)
    have hgs' : ‖g - s‖ < δ / 10 := by rwa [← dist_eq_norm]
    have h1 := ((g - s).norm_coe_le_norm y).trans_lt hgs'
    have h2 := ((g - s).norm_coe_le_norm x).trans_lt hgs'
    have h3 := hy s hs
    have : g y - g x = (g - s) y - (g - s) x + (s y - s x) := by
      simp only [ContinuousMap.sub_apply]; ring
    rw [this]
    have h4 := norm_add_le ((g - s) y - (g - s) x) (s y - s x)
    have h5 := norm_sub_le ((g - s) y) ((g - s) x)
    linarith
  obtain ⟨y, hyx, hy⟩ : ∃ y, y ≠ x ∧ ∀ g ∈ Metric.closedBall p 1 ∩ Metric.closedBall q 1,
      ‖g y - g x‖ < 3 * δ / 10 := by
    by_contra h
    push Not at h
    apply hM x
    rw [isOpen_singleton_iff_nhds_eq_pure]
    refine le_antisymm (fun s hs => ?_) (pure_le_nhds x)
    filter_upwards [hS] with y hy
    by_cases hyx : y = x
    · rw [hyx]; exact hs
    · obtain ⟨g, hg, hge⟩ := h y hyx
      exact absurd (hy g hg) (not_lt.2 hge)
  obtain ⟨φ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := y)) (isClosed_singleton (x := x))
    (by simpa using hyx)
  let ψ : C(M, 𝕜) := ⟨fun z => ((φ z : ℝ) : 𝕜), RCLike.continuous_ofReal.comp φ.continuous⟩
  let g : C(M, 𝕜) := a + ψ * (b - a)
  have hgz : ∀ z, g z = a z + ((φ z : ℝ) : 𝕜) * (b z - a z) := fun _ => rfl
  have conv : ∀ r : C(M, 𝕜), a ∈ Metric.closedBall r 1 → b ∈ Metric.closedBall r 1 →
      g ∈ Metric.closedBall r 1 := by
    intro r har hbr
    rw [mem_closedBall_iff_norm, ContinuousMap.norm_le _ zero_le_one] at har hbr ⊢
    intro z
    have e1 : (g - r) z = ((1 - φ z : ℝ) : 𝕜) * (a - r) z + ((φ z : ℝ) : 𝕜) * (b - r) z := by
      simp only [ContinuousMap.sub_apply, hgz]
      push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_nonneg (h01 z).1, abs_of_nonneg (sub_nonneg.2 (h01 z).2)]
    nlinarith [har z, hbr z, (h01 z).1, (h01 z).2]
  have hg := hy g ⟨conv p ha.1 hb.1, conv q ha.2 hb.2⟩
  have hga := hy a ha
  have hgy : g y = a y := by
    rw [hgz, show φ y = 0 from h0 rfl]; simp
  have hgx : g x = b x := by
    rw [hgz, show φ x = 1 from h1 rfl]; simp
  rw [hgy, hgx] at hg
  have : b x - a x = (a y - a x) - (a y - b x) := by ring
  have h4 := norm_sub_le (a y - a x) (a y - b x)
  rw [← this, ← hδ] at h4
  linarith

lemma injective_of_le {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [NormedAddCommGroup F] [NormedSpace 𝕜 F] (i : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] X),
      ∃ S : F →L[𝕜] X, (∀ e : E, S (i e) = T e) ∧ ‖S‖ ≤ ‖T‖) :
    OMA.S_mo_474509_c2.IsInjectiveBanach 𝕜 X := by
  intro E F _ _ _ _ _ _ i T
  obtain ⟨S, h1, h2⟩ := h E F i T
  refine ⟨S, h1, le_antisymm h2 (T.opNorm_le_bound (norm_nonneg _) fun e => ?_)⟩
  rw [← h1, ← i.norm_map e]
  exact S.le_opNorm _

end OMA.P_mo_474509_c2

open OMA.P_mo_474509_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_474509_c2.main := by
  obtain ⟨E, r, hE, hED, hr, hret, hiso, f, hf, hfs⟩ := exists_space
  have hrs : Function.Surjective r := fun x => ⟨x, hret x⟩
  constructor
  · intro 𝕜 _ H
    obtain ⟨g, hg, hgs⟩ := H C(StoneCech ℕ, 𝕜) C(E, 𝕜)
      (injective_of_le fun E F _ _ _ _ i T => ext_beta i T)
      (injective_of_le fun A F _ _ _ _ i T => by
        obtain ⟨S, h1, h2⟩ := ext_beta i ((pull r hr).comp T)
        refine ⟨(pull (Subtype.val : E → StoneCech ℕ) continuous_subtype_val).comp S,
          fun e => ?_, ?_⟩
        · ext x
          rw [ContinuousLinearMap.comp_apply, pull_apply, h1, ContinuousLinearMap.comp_apply,
            pull_apply, hret]
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          refine (norm_pull_le _ _ _).trans ((S.le_opNorm v).trans ?_)
          gcongr
          refine h2.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
          exact (norm_pull_le _ _ _).trans (T.le_opNorm v))
      (exists_isometry f hf hfs) (exists_isometry r hr hrs)
    exact not_P hiso ((P_of_isolated _ isOpen_zero).transfer g hg hgs)
  · intro H
    have : ExtremallyDisconnected (StoneCech ℕ) :=
      CompactT2.Projective.extremallyDisconnected StoneCech.projective
    obtain ⟨h⟩ := H (StoneCech ℕ) E ⟨r, hr, hrs⟩ ⟨f, hf, hfs⟩
    apply hiso (h (stoneCechUnit 0))
    have := h.isOpenMap _ isOpen_zero
    rwa [Set.image_singleton] at this
