import OMAStatements.S_mo_489065

open Set Filter Function Manifold Topology ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_489065.main := by
  intro E _ _ _ B _ _ _ M _ _ _ _ _ N _ _ _ _ _ p hp f hf hpf W hW hfW
  classical
  have := ChartedSpace.locallyCompactSpace B N
  -- Cover `N` by bump functions, each supported where `f` stays in one submersion chart.
  obtain ⟨ι, c, hsub⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, B) (M := N)
    isClosed_univ fun x _ =>
      ((hp (f x)).domChart.open_source.preimage hf).mem_nhds (hp (f x)).mem_domChart_source
  have := countable_univ_iff.mp (c.locallyFinite.countable_univ fun i => (c i).nonempty_support)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  have hK := c.locallyFinite.closure
  -- Shrink the allowed graph neighborhood so later sections stay in the chosen charts.
  let V : Set (N × M) := W \ ⋃ i, tsupport (c i) ×ˢ (hp (f (c.c i))).domChart.sourceᶜ
  have hV : IsOpen V := hW.sdiff <| (hK.prod_right _).isClosed_iUnion fun i =>
    (isClosed_tsupport _).prod (hp _).domChart.open_source.isClosed_compl
  let State := {g : N → M // Continuous g ∧ ∀ x, p (g x) = x ∧ (x, g x) ∈ V}
  let S (g : N → M) := ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ g
  -- Smooth a section on the support of the `n`-th bump function, if there is one.
  have step (n : ℕ) (s : State) : ∃ t : State,
      (∀ x, t.1 x ≠ s.1 x → ∃ i, e i = n ∧ x ∈ tsupport (c i)) ∧
      ∀ x, S s.1 x ∨ (∃ i, e i = n ∧ ⇑(c i) =ᶠ[𝓝 x] 1) → S t.1 x := by
    by_cases hn : ∃ i, e i = n
    swap
    · exact ⟨s, fun x h => (h rfl).elim, fun x h => h.resolve_right fun ⟨i, hi, _⟩ => hn ⟨i, hi⟩⟩
    obtain ⟨i, rfl⟩ := hn
    obtain ⟨g, hg, hgV⟩ := s
    let h := hp (f (c.c i))
    let C := h.domChart
    let P := h.codChart
    let L := h.equiv
    let D := g ⁻¹' C.source
    let K := tsupport (c i)
    have hD : IsOpen D := C.open_source.preimage hg
    have hKD : K ⊆ D := fun x hx => by_contra fun h' => (hgV x).2.2 (mem_iUnion.mpr ⟨i, hx, h'⟩)
    have hDP : D ⊆ P.source := fun x hx => (hgV x).1 ▸ h.source_subset_preimage_source hx
    -- In the submersion normal form, the section identity fixes the first coordinate.
    let u x := (L (C (g x))).2
    let q (z : N × h.complement) := L.symm (P z.1, z.2)
    let d z := C.symm (q z)
    let A := Prod.fst ⁻¹' P.source ∩ q ⁻¹' C.target
    let U := A ∩ (fun z => (z.1, d z)) ⁻¹' V
    have hq : ContinuousOn q (Prod.fst ⁻¹' P.source) := L.symm.continuous.comp_continuousOn
      ((P.continuousOn.comp continuousOn_fst fun _ => id).prodMk continuousOn_snd)
    have hd : ContinuousOn d A := C.continuousOn_symm.comp (hq.mono inter_subset_left) fun _ h => h.2
    have hU : IsOpen U := (continuousOn_fst.prodMk hd).isOpen_inter_preimage
      (hq.isOpen_inter_preimage (P.open_source.preimage continuous_fst) C.open_target) hV
    have hu : ContinuousOn u D :=
      (L.continuous.comp_continuousOn (C.continuousOn.comp hg.continuousOn fun _ => id)).snd
    have hform w (hw : w ∈ C.target) : P (p (C.symm w)) = (L w).1 := h.writtenInCharts ⟨trivial, hw⟩
    have hrec x (hx : x ∈ D) : q (x, u x) = C (g x) := L.symm_apply_eq.mpr <| Prod.ext
      (by simpa [C.left_inv hx, (hgV x).1] using hform _ (C.map_source hx)) rfl
    have hrec' x (hx : x ∈ D) : d (x, u x) = g x := by simp [d, hrec x hx, C.left_inv hx]
    have huU x (hx : x ∈ D) : (x, u x) ∈ U :=
      ⟨⟨hDP hx, by simpa [hrec x hx] using C.map_source hx⟩,
        by simpa [hrec' x hx] using (hgV x).2⟩
    -- Admissible balls have a common center, so choosing inside them is a convex condition.
    have hT x : Convex ℝ {z | x ∈ K → ∀ w, dist w (u x) ≤ dist z (u x) → (x, w) ∈ U} :=
      fun y hy z hz a b ha hb hab hx w hw => by
        rcases le_max_iff.mp (hw.trans ((convexOn_univ_dist (u x)).le_on_segment trivial trivial
          ⟨a, b, ha, hb, hab, rfl⟩)) with h | h
        exacts [hy hx w h, hz hx w h]
    obtain ⟨⟨b, hbs⟩, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
        (n := ⊤) 𝓘(ℝ, B) hT fun x => by
      by_cases hx : x ∈ K
      · obtain ⟨V₁, hV₁, Q, hQ, hVQ⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (huU x (hKD hx)))
        obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.mp hQ
        refine ⟨u x, ?_⟩
        filter_upwards [hV₁, Metric.tendsto_nhds.mp (hu.continuousAt (hD.mem_nhds (hKD hx)))
          _ (half_pos hr)] with y hy hy' _ w hw
        exact hVQ ⟨hy, hrQ (show dist w (u x) < r by
          linarith [dist_triangle w (u y) (u x), dist_comm (u x) (u y)])⟩
      · exact ⟨0, eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
          fun y hy h => (hy h).elim⟩
    -- Interpolate only in the second coordinate and glue across the bump support.
    let v x := u x + c i x • (b x - u x)
    have hvu x (hx : x ∉ K) : v x = u x := by simp [v, image_eq_zero_of_notMem_tsupport hx]
    have hvU x (hx : x ∈ D) : (x, v x) ∈ U :=
      if hk : x ∈ K then
        hb x hk _ ((convex_closedBall (u x) _).add_smul_sub_mem
          (Metric.mem_closedBall_self dist_nonneg) (le_refl (dist (b x) (u x)))
          ⟨(c i).nonneg, (c i).le_one⟩)
      else hvu x hk ▸ huU x hx
    let g' x := if x ∈ D then d (x, v x) else g x
    have hgD : EqOn g' (fun x => d (x, v x)) D := fun x hx => if_pos hx
    have hgK : EqOn g' g Kᶜ := fun x hx =>
      ite_eq_right_iff.mpr fun h => by rw [hvu x hx, hrec' x h]
    have hv : ContinuousOn v D :=
      hu.add ((c i).continuous.continuousOn.smul (hbs.continuous.continuousOn.sub hu))
    have hg' x : p (g' x) = x ∧ (x, g' x) ∈ V := by
      by_cases hx : x ∈ K
      · rw [hgD (hKD hx)]
        have h' := hvU x (hKD hx)
        exact ⟨P.injOn (h.source_subset_preimage_source (C.map_target h'.1.2)) h'.1.1
          ((hform _ h'.1.2).trans (by simp [q])), h'.2⟩
      · rw [hgK hx]
        exact hgV x
    refine ⟨⟨g', continuous_iff_continuousAt.mpr fun x => ?_, hg'⟩,
      fun x hx => ⟨i, rfl, by_contra fun h => hx (hgK h)⟩, fun x hx => ?_⟩
    · by_cases hx : x ∈ K
      · exact ((hd.comp (continuousOn_id.prodMk hv) fun y hy => (hvU y hy).1).congr
          hgD).continuousAt (hD.mem_nhds (hKD hx))
      · exact (hg.continuousOn.congr hgK).continuousAt (isClosed_closure.isOpen_compl.mem_nhds hx)
    by_cases hxK : x ∈ K
    · have hxD := hKD hxK
      have hv' : ContMDiffAt 𝓘(ℝ, B) 𝓘(ℝ, h.complement) ∞ v x := by
        rcases hx with hx | ⟨j, hj, hx⟩
        · have hu' := (contDiff_snd.comp L.contDiff).contMDiff.contMDiffAt.comp x
            (((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
              (C.open_source.mem_nhds hxD)).comp x hx)
          exact hu'.add ((c i).contMDiffAt.smul (hbs.contMDiffAt.sub hu'))
        · exact hbs.contMDiffAt.congr_of_eventuallyEq
            ((he hj ▸ hx).mono fun y hy => by simp [v, hy])
      exact (((contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
        (C.open_target.mem_nhds (hvU x hxD).1.2)).comp x
          (L.symm.contDiff.contMDiff.contMDiffAt.comp x
            (((contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
              (P.open_source.mem_nhds (hDP hxD))).prodMk_space hv'))).congr_of_eventuallyEq
        (hgD.eventuallyEq_of_mem (hD.mem_nhds hxD))
    · rcases hx with hx | ⟨j, hj, hx⟩
      · exact hx.congr_of_eventuallyEq
          (hgK.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxK))
      · exact (one_ne_zero
          ((he hj ▸ hx).eq_of_nhds.symm.trans (image_eq_zero_of_notMem_tsupport hxK))).elim
  choose next h1 h2 using step
  let seq : ℕ → State := Nat.rec ⟨f, hf, fun x => ⟨hpf x, hfW x, fun hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hi.2 (hsub i hi.1)⟩⟩ next
  -- Only finitely many modifications affect a neighborhood of any given point.
  have hfin : LocallyFinite fun n => {x | (seq (n + 1)).1 x ≠ (seq n).1 x} := fun x => by
    obtain ⟨t, ht, hI⟩ := hK x
    refine ⟨t, ht, (hI.image e).subset fun n ⟨y, hy, hyt⟩ => ?_⟩
    obtain ⟨i, rfl, hi⟩ := h1 _ _ y hy
    exact ⟨i, ⟨y, hi, hyt⟩, rfl⟩
  obtain ⟨g, hg⟩ := hfin.exists_forall_eventually_atTop_eventuallyEq (f := fun n => (seq n).1)
  have hlim x : p (g x) = x ∧ (x, g x) ∈ V := by
    obtain ⟨n, hn⟩ := (hg x).exists
    exact hn.eq_of_nhds ▸ (seq n).2.2 x
  refine ⟨g, fun x => ?_, fun x => (hlim x).1, fun x => (hlim x).2.1⟩
  obtain ⟨n, hn, hk⟩ := ((hg x).and (eventually_gt_atTop (e (c.ind x trivial)))).exists
  exact (monotone_nat_of_le_succ (f := fun k => S (seq k).1 x) (fun k hk => h2 k _ x (.inl hk)) hk
    (h2 _ _ x (.inr ⟨_, rfl, c.eventuallyEq_one x trivial⟩))).congr_of_eventuallyEq hn.symm
