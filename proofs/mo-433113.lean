import OMAStatements.S_mo_433113

/- A continuous map h can be corrected on one compact set K at a time: a homotopy
stationary outside K moves h to a map which is smooth near a closed set L inside the
interior of K, stays smooth wherever h was, and keeps (h x, g x) in a given open
neighbourhood R of the diagonal. M is covered by a locally finite family of such sets
and the homotopies are concatenated on [0,1). The set R is chosen so that every
compact piece stays inside its chart during the whole iteration.

The local interpolation and locally finite iteration follow Hirsch,
Differential Topology, Chapter 2, Theorems 2.5 and 2.6. -/

namespace OMA

open Set Filter unitInterval
open scoped ContDiff Manifold Topology

private theorem telescope {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : ℕ → C(X, Y)) {K : ℕ → Set X} (H : ∀ n, (a n).HomotopyRel (a (n + 1)) (K n)ᶜ)
    (hK : LocallyFinite K) :
    ∃ g : C(X, Y), (a 0).Homotopic g ∧ ∀ x, ∀ᶠ m in atTop, g =ᶠ[𝓝 x] a m := by
  -- `u n t` is the parameter of the `n`th homotopy, run while `t` is in `[1-2⁻ⁿ, 1-2⁻ⁿ⁻¹]`
  let u (n : ℕ) (t : I) : ℝ := 2 - (1 - t) * 2 ^ (n + 1)
  let P (n : ℕ) : I × X → Y := Nat.rec (fun p ↦ a 0 p.2) (fun n prev p ↦
    if u n p.1 ≤ 0 then prev p else H n (projIcc 0 1 zero_le_one (u n p.1), p.2)) n
  have hpEnd (n : ℕ) (t : I) (x : X) (ht : (1 - t : ℝ) * 2 ^ n ≤ 1) : P n (t, x) = a n x := by
    cases n with
    | zero => rfl
    | succ n =>
      have h1 : 1 ≤ u n t := by dsimp [u]; linarith
      refine (if_neg (by linarith)).trans ?_
      rw [projIcc_of_right_le _ h1]
      exact (H n).apply_one x
  have hP (n : ℕ) : Continuous (P n) := by
    induction n with
    | zero => exact (a 0).continuous.comp continuous_snd
    | succ n ih =>
      refine ih.if_le (by fun_prop) (by fun_prop) continuous_const fun p hp ↦ ?_
      rw [hpEnd n _ _ (by dsimp [u] at hp; rw [pow_succ] at hp; linarith), hp, projIcc_left]
      exact ((H n).apply_zero _).symm
  have hstep (n : ℕ) (p : I × X) (hx : p.2 ∉ K n) : P (n + 1) p = P n p := by
    refine ite_eq_left_iff.2 fun ht ↦ ?_
    exact ((H n).eq_fst _ hx).trans
      (hpEnd n p.1 p.2 (by dsimp [u] at ht; rw [pow_succ] at ht; linarith)).symm
  have h0 (n : ℕ) (x : X) : P n (0, x) = a 0 x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      refine (if_pos ?_).trans ih
      simpa [u] using le_self_pow₀ (one_le_two (α := ℝ)) n.succ_ne_zero
  have hlf : LocallyFinite fun n ↦ {p | P (n + 1) p ≠ P n p} :=
    (hK.preimage_continuous continuous_snd).subset fun n p h ↦ not_imp_comm.1 (hstep n p) h
  obtain ⟨Q, hQ⟩ := hlf.exists_forall_eventually_atTop_eventuallyEq
  have hQc : Continuous Q := continuous_iff_continuousAt.2 fun p ↦
    let ⟨n, hn⟩ := (hQ p).exists
    (hP n).continuousAt.congr hn
  refine ⟨⟨fun x ↦ Q (1, x), by fun_prop⟩, ⟨⟨⟨Q, hQc⟩, fun x ↦ ?_, fun _ ↦ rfl⟩⟩, fun x ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (hQ (0, x)).exists
    exact hn.self_of_nhds.symm.trans (h0 n x)
  · filter_upwards [hQ (1, x)] with m hm
    filter_upwards [(Continuous.prodMk_right (1 : I)).continuousAt.eventually hm] with y hy
    exact hy.symm.trans (hpEnd m 1 y (by simp))

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

private theorem smoothInChart (h : C(M, N)) (y : N) {K L : Set M}
    (hK : IsCompact K) (hL : IsClosed L) (hLK : L ⊆ interior K)
    (hchart : MapsTo h K (chartAt F y).source)
    {R : Set (N × N)} (hR : IsOpen R) (hdiag : ∀ p : N, (p, p) ∈ R) :
    ∃ g : C(M, N), h.HomotopicRel g Kᶜ ∧ (∀ x, (h x, g x) ∈ R) ∧
      ∀ x, x ∈ L ∨ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h x →
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g x := by
  classical
  have := ChartedSpace.locallyCompactSpace E M
  let c := chartAt F y
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, E) (n := ⊤) hL hLK
  -- extend the chart coordinates of `h` continuously from `K`
  obtain ⟨a, ha⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨_, (c.continuousOn.comp h.continuous.continuousOn hchart).domRestrict⟩
  have haK (x : M) (hx : x ∈ K) : a x = c (h x) := DFunLike.congr_fun ha ⟨x, hx⟩
  -- a uniform tolerance along the compact diagonal controls each interpolating segment
  obtain ⟨δ, hδ, hδW⟩ := (hK.image (a.continuous.prodMk a.continuous)).exists_thickening_subset_open
    ((c.prod c).isOpen_inter_preimage_symm hR) (forall_mem_image.2 fun x hx ↦
      haK x hx ▸ ⟨⟨c.map_source (hchart hx), c.map_source (hchart hx)⟩, hdiag _⟩)
  obtain ⟨b, hb, -⟩ := a.continuous.exists_contMDiff_approx 𝓘(ℝ, E) ⊤ continuous_const fun _ ↦ hδ
  let q : I × M → F := fun p ↦ a p.2 + ((p.1 : ℝ) * χ p.2) • (b p.2 - a p.2)
  have hqK (t : I) (x : M) (hx : x ∈ K) : q (t, x) ∈ c.target ∧ (h x, c.symm (q (t, x))) ∈ R := by
    have hW := hδW (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hx,
      show dist (a x, q (t, x)) (a x, a x) < δ by
        simpa [q, Prod.dist_eq, hδ] using
          (convex_ball _ _).add_smul_sub_mem (Metric.mem_ball_self hδ) (hb x)
            ⟨mul_nonneg t.2.1 (hχ x).1, mul_le_one₀ t.2.2 (hχ x).1 (hχ x).2⟩⟩)
    rw [← c.left_inv (hchart hx), ← haK x hx]
    exact ⟨hW.1.2, hW.2⟩
  let P : I × M → N := fun p ↦ if p.2 ∈ K then c.symm (q p) else h p.2
  have hP : Continuous P := by
    rw [← continuousOn_univ, ← show Prod.snd ⁻¹' K ∪ (fun p : I × M ↦ χ p.2) ⁻¹' {0} = univ from
      eq_univ_of_forall fun p ↦ (em (p.2 ∈ K)).imp_right (hχ0 _)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.isClosed.preimage continuous_snd)
      (isClosed_singleton.preimage (by fun_prop))
    · exact (c.continuousOn_symm.comp (by fun_prop : Continuous q).continuousOn
        fun p hp ↦ (hqK p.1 p.2 hp).1).congr fun p hp ↦ if_pos hp
    · refine (h.continuous.comp continuous_snd).continuousOn.congr fun p (hp : χ p.2 = 0) ↦ ?_
      by_cases hk : p.2 ∈ K
      · simp [P, q, hk, hp, haK, c.left_inv (hchart hk)]
      · exact if_neg hk
  refine ⟨⟨fun x ↦ P (1, x), by fun_prop⟩, ⟨⟨⟨P, hP⟩, fun x ↦ ?_, fun _ ↦ rfl⟩,
    fun t x hx ↦ if_neg hx⟩, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ K
    · simp [P, q, hx, haK, c.left_inv (hchart hx)]
    · exact if_neg hx
  · by_cases hx : x ∈ K
    · simpa [P, hx] using (hqK 1 x hx).2
    · simpa [P, hx] using hdiag _
  · by_cases hk : x ∈ K
    · have hq₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun z ↦ c (h z) + χ z • (b z - c (h z))) x := by
        rcases hx with hx | hx
        · refine (b.contMDiff x).congr_of_eventuallyEq ?_
          filter_upwards [mem_nhdsSet_iff_forall.1 hχ1 x hx] with z hz
          simp [hz]
        · have hc₁ := (contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (hchart hk))).comp x hx
          exact hc₁.add ((χ.contMDiff x).smul ((b.contMDiff x).sub hc₁))
      refine ((contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds
        (by simpa [q, haK x hk] using (hqK 1 x hk).1))).comp x hq₁).congr_of_eventuallyEq ?_
      filter_upwards [(c.open_source.preimage h.continuous).mem_nhds (hchart hk)] with z hz
      by_cases hzk : z ∈ K
      · simp [P, q, c, hzk, haK]
      · simp [P, hzk, hχ0]
        exact (c.left_inv hz).symm
    · refine (hx.resolve_left fun hl ↦ hk (interior_subset (hLK hl))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hk] with z hz
      exact if_neg hz

private theorem smoothFromCover [Nonempty M] (f : C(M, N)) :
    ∃ g : C(M, N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g ∧ f.Homotopic g := by
  have := ChartedSpace.locallyCompactSpace E M
  -- a locally finite cover by compact sets, each mapped by `f` into one chart
  choose B hBc hBx hBs using fun x ↦ exists_compact_subset
    ((chartAt F (f x)).open_source.preimage f.continuous) (mem_chart_source F (f x))
  obtain ⟨s, hs⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x ↦ interior (B x)) (fun _ ↦ isOpen_interior) fun x _ ↦ mem_iUnion.2 ⟨x, hBx x⟩
  obtain ⟨U, hUo, hUc, hUf, hUB⟩ := precise_refinement
    (fun i ↦ interior (B (s i))) (fun _ ↦ isOpen_interior) (univ_subset_iff.1 hs)
  obtain ⟨L, hLc, hL, hLU⟩ := exists_iUnion_eq_closed_subset hUo hUf.point_finite hUc
  let K i := closure (U i)
  have hKB (i) : K i ⊆ B (s i) :=
    closure_minimal ((hUB i).trans interior_subset) (hBc (s i)).isClosed
  have hK (i) : IsCompact (K i) := (hBc (s i)).of_isClosed_subset isClosed_closure (hKB i)
  let Good (n : ℕ) := { h : C(M, N) //
    (∀ i, MapsTo h (K i) (chartAt F (f (s i))).source) ∧
    ∀ i < n, ∀ x ∈ L i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ h x }
  have step (n : ℕ) (h : Good n) : ∃ g : Good (n + 1), h.1.HomotopicRel g.1 (K n)ᶜ := by
    obtain ⟨g, H, hR, hsmooth⟩ := smoothInChart (E := E) h.1 (f (s n)) (hK n) (hL n)
      ((hLU n).trans (interior_maximal subset_closure (hUo n))) (h.2.1 n)
      (R := ⋂ j ∈ {j | (K j ∩ K n).Nonempty}, ((h.1 '' K j) ×ˢ (chartAt F (f (s j))).sourceᶜ)ᶜ)
      ((hUf.closure.finite_nonempty_inter_compact (hK n)).isOpen_biInter fun j _ ↦
        (((hK j).image h.1.continuous).isClosed.prod
          (chartAt F _).open_source.isClosed_compl).isOpen_compl)
      fun _ ↦ mem_iInter₂.2 fun j _ hp ↦ hp.2 ((h.2.1 j).image_subset hp.1)
    refine ⟨⟨g, fun i x hx ↦ ?_, fun i hi x hx ↦ hsmooth x ?_⟩, H⟩
    · by_cases hxn : x ∈ K n
      · exact not_not.1 fun hg ↦ mem_iInter₂.1 (hR x) i ⟨x, hx, hxn⟩ ⟨mem_image_of_mem _ hx, hg⟩
      · exact H.some.fst_eq_snd hxn ▸ h.2.1 i hx
    · exact (Nat.lt_succ_iff.1 hi).eq_or_lt.imp (fun e : i = n ↦ e ▸ hx) (h.2.2 i · x hx)
  choose next Hnext using step
  let a : ∀ n, Good n := Nat.rec ⟨f, fun i x hx ↦ hBs _ (hKB i hx), by simp⟩ next
  obtain ⟨g, hfg, hg⟩ := telescope (fun n ↦ (a n).1) (fun n ↦ (Hnext n (a n)).some) hUf.closure
  refine ⟨g, fun x ↦ ?_, hfg⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hLc.ge (mem_univ x))
  obtain ⟨m, hm, him⟩ := ((hg x).and (eventually_gt_atTop i)).exists
  exact ((a m).2.2 i him x hi).congr_of_eventuallyEq hm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_433113.main := by
  intro E _ _ _ F _ _ _ M _ _ _ _ _ N _ _ _ _ _ f
  cases isEmpty_or_nonempty M
  · exact ⟨f, fun x ↦ isEmptyElim x, .refl f⟩
  · exact OMA.smoothFromCover f
