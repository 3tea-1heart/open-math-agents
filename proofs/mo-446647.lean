import OMAStatements.S_mo_446647

open OMA.S_mo_446647 Set Filter Topology
namespace OMA

abbrev coords : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))
lemma compact_coords : IsCompact coords := (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range
abbrev H2 := lp (fun _ : ℕ => ℝ) 2
abbrev evalE (x : CompleteErdosSpace) (i : ℕ) := x.val i
instance : Preorder CompleteErdosSpace := Preorder.lift evalE
lemma cEval (i : ℕ) : Continuous (fun x : CompleteErdosSpace => evalE x i) :=
  ((continuous_apply i).comp lp.uniformContinuous_coe.continuous).comp continuous_subtype_val
lemma upClosed (x : CompleteErdosSpace) : IsClosed (Ici x) := by
  convert isClosed_iInter (fun i : ℕ => isClosed_le (continuous_const (y := evalE x i)) (cEval i)) using 1
  ext y
  simp [Set.mem_Ici]; rfl
lemma ec_closed : IsClosed {x : H2 | ∀ i : ℕ, x i = 0 ∨ ∃ n : ℕ, x i = 1 / ((n : ℝ) + 1)} := by
  have he (i : ℕ) : Continuous (fun x : H2 => x i) := (continuous_apply i).comp lp.uniformContinuous_coe.continuous
  convert isClosed_iInter (fun i : ℕ => compact_coords.isClosed.preimage (he i)) using 1
  ext x
  simp [coords, eq_comm]
instance ecComplete : CompleteSpace CompleteErdosSpace := ec_closed.completeSpace_coe
lemma sumsq (x : H2) : HasSum (fun i => (x i)^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x
lemma coord_pos (x : CompleteErdosSpace) (i : ℕ) : 0 ≤ x.val i := by
  rcases x.property i with h | ⟨n,h⟩ <;> rw [h] <;> positivity
lemma energy_bound (x y : CompleteErdosSpace) (h : x ≤ y) : dist x y ^ 2 ≤ ‖y.val‖^2 - ‖x.val‖^2 := by
  change dist x.val y.val ^ 2 ≤ _
  rw [dist_eq_norm]
  apply hasSum_le _ (sumsq _) ((sumsq y.val).sub (sumsq x.val))
  intro i
  change (x.val i - y.val i)^2 ≤ (y.val i)^2 - (x.val i)^2
  nlinarith [mul_nonneg (coord_pos x i) (sub_nonneg.mpr (h i))]
lemma no_max (U : Set CompleteErdosSpace) (hU : IsOpen U) {x} (hx : Maximal (· ∈ U) x) : False := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx.1
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let t := 1 / ((n : ℝ)+1)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨i,hi⟩ := ((sumsq x.val).summable.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos ht))).exists
  have hit : x.val i < t := by nlinarith
  let z : H2 := x.val + lp.single 2 i (t - x.val i)
  have hzi : z i = t := by change x.val i + (lp.single 2 i (t - x.val i) : H2) i = t; simp
  have hzj (j : ℕ) (h : j ≠ i) : z j = x.val j := by change x.val j + (lp.single 2 i (t - x.val i) : H2) j = _; simp [lp.single_apply,h]
  let y : CompleteErdosSpace := ⟨z, fun j => by
    by_cases h : j = i
    · exact Or.inr ⟨n,h ▸ hzi⟩
    · rw [hzj j h]; exact x.2 j⟩
  have hb : y ∈ Metric.ball x ε := by
    change dist z x.val < ε
    rw [dist_eq_norm]
    simp only [z,add_sub_cancel_left, lp.norm_single (by norm_num : 0 < (2 : ENNReal)), Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hit)]
    linarith [coord_pos x i]
  have hxy : x ≤ y := fun j => by
    change x.val j ≤ z j
    by_cases h : j = i
    · subst j; simpa [hzi] using hit.le
    · rw [hzj j h]
  have hle : z i ≤ x.val i := hx.2 (hball hb) hxy i
  linarith
lemma max_energy {E : Type} [MetricSpace E] [Preorder E] [CompleteSpace E]
    (e : E → ℝ) (he : ∀ x y, x ≤ y → dist x y ^ 2 ≤ e y - e x)
    (hup : ∀ x : E, IsClosed (Ici x)) (U : Set E) (hu : IsClosed U) (hn : U.Nonempty) (hbound : ∀ x ∈ U, e x ≤ 1) :
    ∃ x, Maximal (· ∈ U) x := by
  obtain ⟨a,ha⟩ := hn
  suffices ∀ c ⊆ U, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ z ∈ U, ∀ v ∈ c, v ≤ z by
    obtain ⟨x,_,hx⟩ := zorn_le_nonempty₀ U this a ha
    exact ⟨x,hx⟩
  intro c hc hch a ha
  have : Nonempty c := ⟨⟨a,ha⟩⟩
  have : IsDirectedOrder c := hch.directedOn.isDirectedOrder
  let g (t : c) := e t.val
  have hm : Monotone g := fun i j hij => by dsimp [g]; linarith [he i j hij, sq_nonneg (dist i.val j.val)]
  have hb : BddAbove (range g) := ⟨1, by rintro _ ⟨i,rfl⟩; exact hbound _ (hc i.2)⟩
  let M := ⨆ i, g i
  have ht : Tendsto g atTop (𝓝 M) := tendsto_atTop_ciSup hm hb
  have hC : Cauchy (map ((↑) : c → E) atTop) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance, fun ε hε => ?_⟩
    have hl : ∀ᶠ i in atTop, M - ε^2 < g i := ht.eventually (lt_mem_nhds (by nlinarith [sq_pos_of_pos hε]))
    let V := {x ∈ c | M - ε^2 < e x}
    refine ⟨V, ?_, ?_⟩
    · exact mem_map.mpr (hl.mono fun i hi => ⟨i.2,hi⟩)
    · intro x hx y hy
      have hrel {x y : E} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≤ y) : dist x y < ε := by
        have hsup : e y ≤ M := le_ciSup hb (⟨y,hy.1⟩ : c)
        nlinarith [he x y hxy, hx.2, (dist_nonneg : 0 ≤ dist x y)]
      exact (hch.total hx.1 hy.1).elim (hrel hx hy) (fun h => dist_comm y x ▸ hrel hy hx h)
  obtain ⟨z,hz⟩ := CompleteSpace.complete hC
  refine ⟨z,hu.mem_of_tendsto (show Tendsto ((↑) : c → E) atTop (𝓝 z) from hz) (Eventually.of_forall fun v => hc v.2), ?_⟩
  intro v hv
  exact (hup v).mem_of_tendsto (show Tendsto ((↑) : c → E) atTop (𝓝 z) from hz) (eventually_ge_atTop (⟨v,hv⟩ : c))
lemma no_small (U : Set CompleteErdosSpace) (hu : IsClopen U) (hn : U.Nonempty) (hb : ∀ x ∈ U, ‖x.val‖^2 ≤ 1) : False := by
  obtain ⟨x,hx⟩ := max_energy (fun x : CompleteErdosSpace => ‖x.val‖^2) energy_bound upClosed U hu.1 hn hb
  exact no_max U hu.2 hx

lemma ranges {E K : Type} [MetricSpace E] [CompleteSpace E] [TopologicalSpace K] [T2Space K] {j : E → K} (hj : IsEmbedding j) (hd : DenseRange j) :
    ∃ D : ℕ → Set K, (∀ n, IsOpen (D n)) ∧ (∀ n, Dense (D n)) ∧ ∀ z, (∀ n, z ∈ D n) → z ∈ range j := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let Good (n : ℕ) (s : Set K) := IsOpen s ∧ ∀ a, j a ∈ s → ∀ b, j b ∈ s → dist a b < r n
  let D (n) := ⋃₀ {s | Good n s}
  have hm n (x : E) : j x ∈ D n := by
    have hr : 0 < r n := by dsimp [r]; positivity
    obtain ⟨V,hV,he⟩ := hj.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := x) (ε := r n / 2))
    refine mem_sUnion.mpr ⟨V,⟨hV,?_⟩,?_⟩
    · intro a ha b hb
      have ha' : a ∈ Metric.ball x (r n / 2) := he ▸ ha
      have hb' : b ∈ Metric.ball x (r n / 2) := he ▸ hb
      have := dist_triangle_right a b x
      linarith [Metric.mem_ball.mp ha', Metric.mem_ball.mp hb']
    · change x ∈ j ⁻¹' V
      rw [he]
      exact Metric.mem_ball_self (by positivity)
  refine ⟨D, fun n => isOpen_sUnion (fun s hs => hs.1), fun n => hd.mono (range_subset_iff.mpr (hm n)), ?_⟩
  intro z hz
  let l := comap j (𝓝 z)
  have hl : l.NeBot := (show IsDenseInducing j from ⟨hj.isInducing,hd⟩).comap_nhds_neBot z
  have hc : Cauchy l := Metric.cauchy_iff.mpr ⟨hl, fun ε hε => by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s,⟨hs,hs'⟩,hzs⟩ := mem_sUnion.mp (hz n)
    exact ⟨_, preimage_mem_comap (hs.mem_nhds hzs), fun a ha b hb => (hs' a ha b hb).trans hn⟩⟩
  obtain ⟨x,hx⟩ := CompleteSpace.complete hc
  exact ⟨x,tendsto_nhds_unique (hj.continuous.continuousAt.tendsto.mono_left hx) tendsto_comap⟩

abbrev Nested (X : Type) [TopologicalSpace X] := ∀ A B : Set X, IsCompact A → IsConnected A → IsCompact B → IsConnected B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A
abbrev Link {X : Type} [TopologicalSpace X] (U : Set X) (x y : X) := ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ U ∧ x ∈ C ∧ y ∈ C
lemma link_swap {X : Type} [TopologicalSpace X] {O : Set X} {x y : X} (h : Link O x y) : Link O y x := by
  obtain ⟨C,hc,hd,hs,hx,hy⟩ := h
  exact ⟨C,hc,hd,hs,hy,hx⟩
section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
lemma comp_neighborhood {x : X} {U : Set X} (hU : IsOpen U) (h : connectedComponent x ⊆ U) :
    ∃ Q : Set X, IsClopen Q ∧ x ∈ Q ∧ Q ⊆ U := by
  let N := {s : Set X // IsClopen s ∧ x ∈ s}
  have : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ x⟩⟩
  have hd : Directed (· ≥ ·) fun s : N => s.val := by
    rintro ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩
    exact ⟨⟨s ∩ t, hs.inter ht, ⟨hxs,hxt⟩⟩, inter_subset_left, inter_subset_right⟩
  rw [connectedComponent_eq_iInter_isClopen] at h
  obtain ⟨s,hs⟩ := exists_subset_nhds_of_compactSpace hd (fun s : N => s.property.1.1) (fun y hy => hU.mem_nhds (h hy))
  exact ⟨s, s.property.1, s.property.2, hs⟩
lemma lift_clopen {F : Set X} (hF : IsClosed F) {s : Set F} (hs : IsClopen s)
    (hsub : Subtype.val '' s ⊆ interior F) : IsClopen (Subtype.val '' s : Set X) := by
  refine ⟨(hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).1 hs.1, ?_⟩
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.1 hs.2
  rw [Subtype.image_preimage_coe] at hsub ⊢
  convert hv.inter isOpen_interior using 1
  exact Set.Subset.antisymm (fun _ h => ⟨h.2, hsub h⟩) (fun _ h => ⟨interior_subset h.2, h.1⟩)
lemma bump {O F : Set X} (hF : IsClosed F) (hFO : F ⊆ O)
    (hO : ∀ s : Set X, IsClopen s → s ⊆ O → ¬ s.Nonempty) (x : F) :
    ∃ z ∈ connectedComponent x, z.val ∉ interior F := by
  by_contra! hn
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  obtain ⟨s,hs,hxs,hsub⟩ := comp_neighborhood (isOpen_interior.preimage continuous_subtype_val) hn
  have hg : Subtype.val '' s ⊆ interior F := image_subset_iff.mpr hsub
  exact hO _ (lift_clopen hF hs hg) (hg.trans (interior_subset.trans hFO)) ⟨_, x, hxs, rfl⟩
lemma bump_to_link {F : Set X} (hF : IsClosed F) (x : F) (hb : ∃ z ∈ connectedComponent x, z.val ∉ interior F) : ∃ z, Link F x.val z ∧ z ∉ interior F := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  obtain ⟨z,hz,hb⟩ := hb
  exact ⟨z.val,⟨Subtype.val '' connectedComponent x, isClosed_connectedComponent.isCompact.image continuous_subtype_val, isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, Subtype.coe_image_subset _ _, mem_image_of_mem _ mem_connectedComponent, mem_image_of_mem _ hz⟩,hb⟩
lemma link_closed {F : Set X} (hF : IsClosed F) : IsClosed {p : X × X | Link F p.1 p.2} := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let s := {p : F × F | ConnectedComponents.mk p.1 = ConnectedComponents.mk p.2}
  have hs : IsClosed s := isClosed_eq (ConnectedComponents.continuous_coe.comp continuous_fst) (ConnectedComponents.continuous_coe.comp continuous_snd)
  let g (p : F × F) : X × X := (p.1.1,p.2.1)
  have hg : Continuous g := by fun_prop
  convert (hs.isCompact.image hg).isClosed using 1
  ext ⟨x,y⟩
  constructor
  · rintro ⟨C,hc,hd,hs,hx,hy⟩
    let D : Set F := Subtype.val ⁻¹' C
    have he : Subtype.val '' D = C := by rw [Subtype.image_preimage_coe,inter_eq_self_of_subset_right hs]
    have hD : IsPreconnected D := IsInducing.subtypeVal.isPreconnected_image.mp (he ▸ hd.2)
    refine ⟨(⟨x,hs hx⟩,⟨y,hs hy⟩), ConnectedComponents.coe_eq_coe'.mpr ?_, rfl⟩
    exact hD.subset_connectedComponent (show (⟨y,hs hy⟩ : F) ∈ D from hy) hx
  · rintro ⟨⟨a,b⟩,hab,h⟩
    rcases Prod.mk.inj (show (a.val,b.val) = (x,y) from h) with ⟨rfl,rfl⟩
    have hb : a ∈ connectedComponent b := ConnectedComponents.coe_eq_coe'.mp hab
    exact ⟨Subtype.val '' connectedComponent b, isClosed_connectedComponent.isCompact.image continuous_subtype_val, isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn, Subtype.coe_image_subset _ _, mem_image_of_mem _ hb, mem_image_of_mem _ mem_connectedComponent⟩
lemma shrink {C O : Set X} (hc : IsCompact C) (ho : IsOpen O) (h : C ⊆ O) : ∃ G : Set X, IsOpen G ∧ C ⊆ G ∧ closure G ⊆ O := by
  obtain ⟨G,H,hG,hH,hCG,hOH,hdis⟩ := normal_separation hc.isClosed ho.isClosed_compl (disjoint_compl_right_iff_subset.mpr h)
  exact ⟨G,hG,hCG, (closure_minimal (disjoint_left.mp hdis) hH.isClosed_compl).trans (compl_subset_comm.mp hOH)⟩
lemma kelley (hN : Nested X) {O : Set X} (ho : IsOpen O)
    (hb : ∀ F : Set X, IsClosed F → F ⊆ O → ∀ x ∈ F, ∃ z, Link F x z ∧ z ∉ interior F)
    {x y : X} (hl : Link O x y) {V : Set X} (hv : IsOpen V) (hy : y ∈ V) :
    ∀ᶠ w in 𝓝 x, ∃ v ∈ V, Link O w v := by
  obtain ⟨C,hC,hCc,hCO,hx,hyC⟩ := hl
  obtain ⟨G,hG,hCG,hGO⟩ := shrink hC ho hCO
  let F := closure G
  have hCF : C ⊆ interior F := hCG.trans (interior_maximal subset_closure hG)
  let Bad : Set (X × X) := {p | Link (F \ V) p.1 p.2} ∩ Prod.snd ⁻¹' (interior F)ᶜ
  have hbad : IsClosed Bad := (link_closed (isClosed_closure.sdiff hv)).inter (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hgood : x ∉ Prod.fst '' Bad := by
    rintro ⟨⟨a,b⟩,⟨⟨D,hD,hDc,hDF,hxD,hbD⟩,hbo⟩,rfl⟩
    rcases hN C D hC hCc hD hDc ⟨a,hx,hxD⟩ with h | h
    · exact (hDF (h hyC)).2 hy
    · exact hbo (hCF (h hbD))
  filter_upwards [(hbad.isCompact.image continuous_fst).isClosed.isOpen_compl.mem_nhds hgood, isOpen_interior.mem_nhds (hCF hx)] with w hw hwF
  obtain ⟨z,⟨D,hD,hd,hDF,hwD,hzD⟩,hz⟩ := hb F isClosed_closure hGO w (interior_subset hwF)
  by_contra hn
  have hDV : D ⊆ F \ V := fun t ht => ⟨hDF ht, fun htv => hn ⟨t,htv,D,hD,hd,hDF.trans hGO,hwD,ht⟩⟩
  exact hw ⟨(w,z),⟨⟨D,hD,hd,hDV,hwD,hzD⟩,hz⟩,rfl⟩
lemma category_link {O : Set X}
    (hk : ∀ {x y : X}, Link O x y → ∀ {V : Set X}, IsOpen V → y ∈ V → ∀ᶠ w in 𝓝 x, ∃ v ∈ V, Link O w v)
    {D : ℕ → Set X} (hD : ∀ n, IsOpen (D n)) (hd : ∀ n, Dense (D n))
    {x y : X} (hxy : Link O x y) (hne : x ≠ y) :
    ∃ p ∈ closure {p : X × X | Link O p.1 p.2}, p.1 ≠ p.2 ∧ ∀ n, p.1 ∈ D n ∧ p.2 ∈ D n := by
  let L := {p : X × X | Link O p.1 p.2}
  let R := closure L
  have : CompactSpace R := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let U (n : ℕ) := ((↑) : R → X × X) ⁻¹' (D n ×ˢ D n)
  have hu (n) : IsOpen (U n) := ((hD n).prod (hD n)).preimage continuous_subtype_val
  have hdens (n) : Dense (U n) := by
    rw [dense_iff_inter_open]
    intro V hv hV
    obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.1 hv
    obtain ⟨⟨p,hp⟩,hpW⟩ := hV
    obtain ⟨⟨a,b⟩,habW,habL⟩ := mem_closure_iff.1 hp W hW hpW
    obtain ⟨A,B,hA,hB,ha,hb,hAB⟩ := isOpen_prod_iff.mp hW a b habW
    have hm := (hk habL hB hb).and (hA.mem_nhds ha)
    obtain ⟨a',haD,⟨⟨b',hb',hab'⟩,ha'⟩⟩ := ((mem_closure_iff_frequently.mp (hd n a)).and_eventually hm).exists
    have hm' := (hk (link_swap hab') (hA.inter (hD n)) ⟨ha',haD⟩).and (hB.mem_nhds hb')
    obtain ⟨b'',hbD,⟨⟨a'',⟨ha'',haD'⟩,hab''⟩,hb''⟩⟩ := ((mem_closure_iff_frequently.mp (hd n b')).and_eventually hm').exists
    exact ⟨⟨(a'',b''),subset_closure (link_swap hab'')⟩, hAB ⟨ha'',hb''⟩, haD',hbD⟩
  have hdall := dense_iInter_of_isOpen hu hdens
  let V := ((↑) : R → X × X) ⁻¹' {p | p.1 ≠ p.2}
  have hv : IsOpen V := (isOpen_ne_fun continuous_fst continuous_snd).preimage continuous_subtype_val
  obtain ⟨p,hp,hall⟩ := hdall.inter_open_nonempty V hv ⟨⟨(x,y),subset_closure hxy⟩,hne⟩
  exact ⟨p.val,p.property,hp,fun n => mem_iInter.mp hall n⟩
lemma initial_link {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O)
    (hb : ∀ F : Set X, IsClosed F → F ⊆ O → ∀ w ∈ F, ∃ z, Link F w z ∧ z ∉ interior F) : ∃ y, Link O x y ∧ x ≠ y := by
  obtain ⟨F,⟨hFn,hF⟩,hFO⟩ := (closed_nhds_basis x).mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨z,⟨D,hD,hc,hDF,hxD,hzD⟩,hz⟩ := hb F hF hFO x (mem_of_mem_nhds hFn)
  exact ⟨z,⟨D,hD,hc,hDF.trans hFO,hxD,hzD⟩,fun e => hz (e ▸ mem_interior_iff_mem_nhds.mpr hFn)⟩
lemma forced_pair {j : CompleteErdosSpace → X} (hj : IsEmbedding j) (hd : DenseRange j) (hN : Nested X) : ∃ a b, a ≠ b ∧ Link univ (j a) (j b) := by
  let o : CompleteErdosSpace := ⟨0,fun _ => Or.inl rfl⟩
  have ho : IsOpen {x : CompleteErdosSpace | ‖x.val‖ < 1} := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨O,hO,he⟩ := hj.isInducing.isOpen_iff.mp ho
  have hne : j o ∈ O := by change o ∈ j ⁻¹' O; rw [he]; simp [o]
  have hcl : ∀ Q : Set X, IsClopen Q → Q ⊆ O → ¬ Q.Nonempty := by
    intro Q hQ hQO hn
    obtain ⟨_,hx, a,rfl⟩ := (show Dense (range j) from hd).inter_open_nonempty Q hQ.2 hn
    apply no_small (j ⁻¹' Q) (hQ.preimage hj.continuous) ⟨a,hx⟩
    intro b hb
    have ht : b ∈ j ⁻¹' O := hQO hb
    rw [he] at ht
    have : ‖b.val‖ < 1 := ht
    nlinarith [norm_nonneg b.val]
  have hb : ∀ F : Set X, IsClosed F → F ⊆ O → ∀ w ∈ F, ∃ z, Link F w z ∧ z ∉ interior F := by
    intro F hF hFO w hw
    exact bump_to_link hF ⟨w,hw⟩ (bump hF hFO hcl ⟨w,hw⟩)
  obtain ⟨y,hl,hy⟩ := initial_link hO hne hb
  obtain ⟨D,hD,hdD,hr⟩ := ranges hj hd
  obtain ⟨p,hp,hne',hDp⟩ := category_link (fun {x y} h {V} hv hvy => kelley hN hO hb h hv hvy) hD hdD hl hy
  have hsub : {p : X × X | Link O p.1 p.2} ⊆ {p | Link univ p.1 p.2} := by
    rintro z ⟨C,hc,hd,_,ha,hb⟩
    exact ⟨C,hc,hd,subset_univ _,ha,hb⟩
  have hfin := closure_minimal hsub (link_closed isClosed_univ) hp
  obtain ⟨a,ha⟩ := hr p.1 fun n => (hDp n).1
  obtain ⟨b,hb⟩ := hr p.2 fun n => (hDp n).2
  refine ⟨a,b,fun e => hne' (ha.symm.trans ((congrArg j e).trans hb)), ?_⟩
  rw [ha,hb]; exact hfin
end

lemma coordDisc : TotallyDisconnectedSpace coords := by
  have hc : coords.Countable := (countable_range _).insert 0
  constructor
  intro s _ hs
  have hI := (hs.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
  have hsc : (Subtype.val '' s : Set ℝ).Countable := hc.mono (Subtype.coe_image_subset _ _)
  intro a ha b hb
  by_contra hn
  wlog h : a.val < b.val generalizing a b
  · exact this hb ha (Ne.symm hn) (lt_of_le_of_ne (le_of_not_gt h) (Subtype.val_injective.ne (Ne.symm hn)))
  exact h.not_ge (Cardinal.Real.Icc_countable_iff.mp (hsc.mono (hI.out (mem_image_of_mem _ ha) (mem_image_of_mem _ hb))))
lemma nested_graph {C P : Type} [TopologicalSpace C] [TopologicalSpace P] [TotallyDisconnectedSpace C]
    (K : Set (C × P)) (hp : Nested P) : Nested K := by
  let f (x : K) := x.val.1
  let g (x : K) := x.val.2
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  have cg : Continuous g := continuous_snd.comp continuous_subtype_val
  intro A B hA hcA hB hcB hi
  obtain ⟨z,za,zb⟩ := hi
  have hss {A : Set K} (h : IsConnected A) := (h.image f cf.continuousOn).2.subsingleton
  have hh {A B : Set K} (hA : IsConnected A) (hB : IsConnected B) (za : z ∈ A) (zb : z ∈ B) (hh : g '' A ⊆ g '' B) : A ⊆ B := by
    intro a ha
    obtain ⟨b,hb,he⟩ := hh (mem_image_of_mem _ ha)
    suffices a = b from this ▸ hb
    apply Subtype.ext
    exact Prod.ext ((hss hA (mem_image_of_mem _ ha) (mem_image_of_mem _ za)).trans (hss hB (mem_image_of_mem _ zb) (mem_image_of_mem _ hb))) he.symm
  exact (hp _ _ (hA.image cg) (hcA.image _ cg.continuousOn) (hB.image cg) (hcB.image _ cg.continuousOn) ⟨g z, mem_image_of_mem _ za, mem_image_of_mem _ zb⟩).imp (hh hcA hcB za zb) (hh hcB hcA zb za)
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446647.main) := by
  rintro ⟨P,m,h⟩
  letI : MetricSpace P := m
  obtain ⟨_,hpc,_,_,hN,f,hf⟩ := h
  letI : CompactSpace P := hpc
  have : CompactSpace coords := isCompact_iff_compactSpace.mp compact_coords
  have : TotallyDisconnectedSpace coords := coordDisc
  let c (x : CompleteErdosSpace) (i : ℕ) : coords := ⟨x.val i, by simpa [coords,eq_comm] using x.property i⟩
  have cc : Continuous c := continuous_pi fun i => (cEval i).subtype_mk _
  let g (x : CompleteErdosSpace) := (c x,f x)
  let K := closure (range g)
  let j (x : CompleteErdosSpace) : K := ⟨g x,subset_closure (mem_range_self x)⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have cj : Continuous j := (cc.prodMk hf.continuous).subtype_mk _
  have hj : IsEmbedding j := IsEmbedding.of_comp cj (continuous_snd.comp continuous_subtype_val) hf
  have hd : DenseRange j := by
    intro z
    rw [closure_subtype, ← range_comp]
    exact z.2
  obtain ⟨a,b,hab,T,ht,hct,_,ha,hb⟩ := forced_pair hj hd (nested_graph K hN)
  let F (v : K) := v.val.1
  have cF : Continuous F := continuous_fst.comp continuous_subtype_val
  have he : c a = c b := (hct.image F cF.continuousOn).2.subsingleton (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  apply hab
  apply Subtype.ext
  apply lp.ext
  funext i
  exact congrArg Subtype.val (congrFun he i)
