import OMAReductions.R_opg_strong_edge_colouring_conjecture_R4

open SimpleGraph OMA.S_opg_strong_edge_colouring_conjecture

private lemma isAcyclic_of_le {V : Type} {H G : SimpleGraph V} (hle : H ≤ G) (hG : G.IsAcyclic) :
    H.IsAcyclic := by
  intro v c hc
  exact hG (c.mapLe hle) (hc.mapLe hle)

private lemma maxDegree_of_le {V : Type} [Fintype V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hle : H ≤ G) : H.maxDegree ≤ G.maxDegree := by
  have hdeg : ∀ v : V, H.degree v ≤ G.degree v := fun v => by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw => by
      rw [mem_neighborFinset] at hw ⊢
      exact hle hw
  by_cases hne : Nonempty V
  · have hmax : ∃ v : V, H.degree v = H.maxDegree := by
      have himg : (Finset.univ.image (fun v : V => H.degree v)).Nonempty :=
        (Finset.univ_nonempty_iff.mpr hne).image _
      obtain ⟨a, ha⟩ := Finset.max_of_nonempty himg
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max ha)
      refine ⟨v, hv.trans ?_⟩
      simp [SimpleGraph.maxDegree, ha]
    obtain ⟨v, hv⟩ := hmax
    rw [← hv]
    exact (hdeg v).trans (G.degree_le_maxDegree v)
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp [SimpleGraph.maxDegree]

private lemma mem_support_of_mem_edges' {V : Type} {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v) {e : Sym2 V}, e ∈ w.edges → ∀ {x : V}, x ∈ e → x ∈ w.support
  | _, _, .nil, _, he, _, _ => by simp at he
  | _, _, .cons _ q, _, he, _, hx => by
    rw [Walk.edges_cons, List.mem_cons] at he
    rw [Walk.support_cons, List.mem_cons]
    rcases he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr q.start_mem_support
    · exact Or.inr (mem_support_of_mem_edges' q he hx)

private lemma path_length_le_card {V : Type} [Fintype V] {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.IsPath) : p.length ≤ Fintype.card V := by
  have hlen : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  rw [Walk.length_support] at hlen
  omega

private lemma exists_max_path {V : Type} [Fintype V] {H : SimpleGraph V}
    (hE : H.edgeSet.Nonempty) :
    ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ 1 ≤ p.length ∧
      ∀ (u' v' : V) (q : H.Walk u' v'), q.IsPath → q.length ≤ p.length := by
  classical
  let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ p.length = k)
  have hLne : L.Nonempty := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := he
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u, v, Walk.cons huv .nil, ?_, rfl⟩⟩
      · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv.ne⟩
        omega
      · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
  let kmax := L.max' hLne
  have hkmem : kmax ∈ L := Finset.max'_mem L hLne
  obtain ⟨u, v, p, hp, hplen⟩ := (Finset.mem_filter.mp hkmem).2
  have hk1 : 1 ≤ kmax := by
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have h1mem : 1 ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, a, b, Walk.cons hab .nil, ?_, rfl⟩
        · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab.ne⟩
          omega
        · exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne])
      exact Finset.le_max' L 1 h1mem
  refine ⟨u, v, p, hp, by omega, fun u' v' q hq => ?_⟩
  have hqmem : q.length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (path_length_le_card q hq)),
      u', v', q, hq, rfl⟩
  rw [hplen]
  exact Finset.le_max' L q.length hqmem

private lemma cycle_from_chord {V : Type} [DecidableEq V] {H : SimpleGraph V}
    {a b : V} (q : H.Walk a b) (hq : q.IsPath) {y : V}
    (hay : H.Adj a y) (hy : y ∈ q.support) (hnot : ∀ {c : V} (hc : H.Adj a c) (q' : H.Walk c b),
      q = Walk.cons hc q' → y ≠ c) :
    ∃ (z : V) (c : H.Walk z z), c.IsCycle := by
  cases q with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hy
    subst hy
    exact False.elim (hay.ne rfl)
  | @cons _ c _ hac q' =>
    have hyne : y ≠ c := hnot hac q' rfl
    have hya : y ≠ a := hay.ne.symm
    have hyq' : y ∈ q'.support := by
      rw [Walk.support_cons, List.mem_cons] at hy
      exact hy.resolve_left hya
    let r : H.Walk c y := q'.takeUntil y hyq'
    have hr_path : r.IsPath := (hq.of_cons).takeUntil hyq'
    have ha_notq' : a ∉ q'.support := by
      have hnd := hq.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ha_notr : a ∉ r.support := fun h => ha_notq' (Walk.support_takeUntil_subset_support q' hyq' h)
    have hstep : (Walk.cons hac r).IsPath := Walk.IsPath.cons hr_path ha_notr
    have hne_edge : s(y, a) ∉ (Walk.cons hac r).edges := by
      rw [Walk.edges_cons, List.mem_cons, not_or]
      constructor
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hyc, _⟩ | ⟨hyc', _⟩
        · exact hya hyc
        · exact hyne hyc'
      · intro hmem
        exact ha_notr (mem_support_of_mem_edges' r hmem (Sym2.mem_mk_right y a))
    let cyc : H.Walk y y := Walk.cons hay.symm (Walk.cons hac r)
    have hcyc : cyc.IsCycle := by
      refine ⟨⟨⟨?_⟩, fun h => by have hl := congrArg Walk.length h; simp [cyc] at hl⟩, ?_⟩
      · rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨hne_edge, hstep.isTrail.edges_nodup⟩
      · simpa [cyc, Walk.support_cons] using hstep.support_nodup
    exact ⟨y, cyc, hcyc⟩

private lemma max_path_leaf_and_unique_branch {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hac : H.IsAcyclic)
    {u x v : V} (hux : H.Adj u x) (q : H.Walk x v) (hp : (Walk.cons hux q).IsPath)
    (hmax : ∀ (u' v' : V) (q' : H.Walk u' v'), q'.IsPath → q'.length ≤ (Walk.cons hux q).length) :
    H.neighborFinset u = {x} ∧
    ∃ wopt : Option V,
      (∀ w, wopt = some w → H.Adj x w ∧ w ≠ u) ∧
      ∀ y ∈ H.neighborFinset x, 2 ≤ H.degree y → wopt = some y := by
  have hu_nbr : H.neighborFinset u = {x} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro huw
      by_contra hwx
      by_cases hwin : w ∈ (Walk.cons hux q).support
      · obtain ⟨_, cyc, hcyc⟩ := cycle_from_chord (Walk.cons hux q) hp huw hwin
          (fun hc q' heq => by
            cases heq
            exact hwx)
        exact hac cyc hcyc
      · have hlonger : (Walk.cons huw.symm (Walk.cons hux q)).IsPath :=
          Walk.IsPath.cons hp hwin
        have hle := hmax w v (Walk.cons huw.symm (Walk.cons hux q)) hlonger
        simp only [Walk.length_cons] at hle
        omega
    · rintro rfl; exact hux
  have hu_deg1 : H.degree u = 1 := by
    rw [← card_neighborFinset_eq_degree, hu_nbr, Finset.card_singleton]
  have hu_not_q : u ∉ q.support := by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hbranch : ∀ y ∈ H.neighborFinset x, 2 ≤ H.degree y →
      y ∈ q.support ∧ (∀ {c : V} (hxc : H.Adj x c) (q' : H.Walk c v), q = Walk.cons hxc q' → y = c) := by
    intro y hy hdy
    have hxy : H.Adj x y := (mem_neighborFinset H x y).mp hy
    have hyu : y ≠ u := fun h => by subst h; omega
    have hother : ∃ z ∈ H.neighborFinset y, z ≠ x := by
      have hcard : 2 ≤ (H.neighborFinset y).card := by rwa [card_neighborFinset_eq_degree]
      by_contra hall
      push Not at hall
      have hsub : H.neighborFinset y ⊆ {x} := fun z hz => Finset.mem_singleton.mpr (hall z hz)
      have := Finset.card_le_card hsub
      simp at this
      omega
    obtain ⟨z, hz, hzx⟩ := hother
    have hyz : H.Adj y z := (mem_neighborFinset H y z).mp hz
    have hzu : z ≠ u := by
      intro h
      have hmem : y ∈ H.neighborFinset u := (mem_neighborFinset H u y).mpr (h ▸ hyz.symm)
      rw [hu_nbr, Finset.mem_singleton] at hmem
      exact hxy.ne hmem.symm
    have hy_in_q : y ∈ q.support := by
      by_contra hynotq
      by_cases hzinq : z ∈ q.support
      · cases q with
        | nil =>
          rw [Walk.support_nil, List.mem_singleton] at hzinq
          subst hzinq
          exact hzx rfl
        | @cons _ c _ hxc q' =>
          have hzx_ne : z ≠ x := hzx
          have hzq' : z ∈ q'.support := by
            rw [Walk.support_cons, List.mem_cons] at hzinq
            exact hzinq.resolve_left hzx_ne
          let r : H.Walk c z := q'.takeUntil z hzq'
          have hr_path : r.IsPath := ((hp.of_cons).of_cons).takeUntil hzq'
          have hx_notq' : x ∉ q'.support := by
            have hnd := (hp.of_cons).support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hx_notr : x ∉ r.support := fun h => hx_notq' (Walk.support_takeUntil_subset_support q' hzq' h)
          have hy_notq' : y ∉ q'.support := fun h => hynotq (by rw [Walk.support_cons]; exact List.mem_cons_of_mem x h)
          have hy_notr : y ∉ r.support := fun h => hy_notq' (Walk.support_takeUntil_subset_support q' hzq' h)
          have hstep1 : (Walk.cons hxc r).IsPath := Walk.IsPath.cons hr_path hx_notr
          have hy_not_s1 : y ∉ (Walk.cons hxc r).support := by
            rw [Walk.support_cons, List.mem_cons, not_or]
            exact ⟨hxy.ne.symm, hy_notr⟩
          have hstep2 : (Walk.cons hxy.symm (Walk.cons hxc r)).IsPath :=
            Walk.IsPath.cons hstep1 hy_not_s1
          have hne_edge : s(z, y) ∉ (Walk.cons hxy.symm (Walk.cons hxc r)).edges := by
            rw [Walk.edges_cons, List.mem_cons, not_or]
            constructor
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hz1, _⟩ | ⟨hz2, _⟩
              · exact hyz.ne.symm hz1
              · exact hzx hz2
            · rw [Walk.edges_cons, List.mem_cons, not_or]
              constructor
              · intro heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hyc⟩ | ⟨hzx', hyx⟩
                · exact hynotq (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (hyc ▸ q'.start_mem_support))
                · exact hxy.ne hyx.symm
              · intro hmem
                exact hy_notr (mem_support_of_mem_edges' r hmem (Sym2.mem_mk_right z y))
          let cyc : H.Walk z z := Walk.cons hyz.symm (Walk.cons hxy.symm (Walk.cons hxc r))
          have hcyc : cyc.IsCycle := by
            refine ⟨⟨⟨?_⟩, fun h => by have hl := congrArg Walk.length h; simp [cyc] at hl⟩, ?_⟩
            · rw [Walk.edges_cons, List.nodup_cons]
              exact ⟨hne_edge, hstep2.isTrail.edges_nodup⟩
            · simpa [cyc, Walk.support_cons] using hstep2.support_nodup
          exact hac cyc hcyc
      · have hq_path : q.IsPath := hp.of_cons
        have h1 : (Walk.cons hxy.symm q).IsPath := Walk.IsPath.cons hq_path hynotq
        have hz_not_1 : z ∉ (Walk.cons hxy.symm q).support := by
          rw [Walk.support_cons, List.mem_cons, not_or]
          exact ⟨hyz.ne.symm, hzinq⟩
        have h2 : (Walk.cons hyz.symm (Walk.cons hxy.symm q)).IsPath :=
          Walk.IsPath.cons h1 hz_not_1
        have hle := hmax z v (Walk.cons hyz.symm (Walk.cons hxy.symm q)) h2
        simp only [Walk.length_cons] at hle
        omega
    refine ⟨hy_in_q, ?_⟩
    intro c hxc q' heq
    by_contra hyc
    subst heq
    obtain ⟨_, cyc, hcyc⟩ := cycle_from_chord (Walk.cons hxc q') (hp.of_cons) hxy hy_in_q
      (fun hc2 q'' heq2 => by cases heq2; exact hyc)
    exact hac cyc hcyc
  refine ⟨hu_nbr, ?_⟩
  cases q with
  | nil =>
    refine ⟨none, fun _ h => (Option.some_ne_none _ h.symm).elim, fun y hy hdy => ?_⟩
    obtain ⟨hyq, _⟩ := hbranch y hy hdy
    rw [Walk.support_nil, List.mem_singleton] at hyq
    exact False.elim ((mem_neighborFinset H x y).mp hy |>.ne hyq.symm)
  | @cons _ c _ hxc q' =>
    have hcu : c ≠ u := fun h => hu_not_q (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr (h ▸ q'.start_mem_support))
    refine ⟨some c, fun w h => by cases h; exact ⟨hxc, hcu⟩, fun y hy hdy => ?_⟩
    obtain ⟨_, heq⟩ := hbranch y hy hdy
    exact congrArg some (heq hxc q' rfl).symm

private lemma incident_edges_card_le_degree {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    (H.edgeFinset.filter (fun e => x ∈ e)).card ≤ H.degree x := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn (fun e =>
    if h : ∃ y, e = s(x, y) then Classical.choose h else x) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he
    have hex : ∃ y, e = s(x, y) := Sym2.mem_iff_exists.mp he.2
    simp only [dif_pos hex, Finset.mem_coe, mem_neighborFinset]
    have hsp := Classical.choose_spec hex
    rw [hsp] at he
    exact he.1
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have h1 : ∃ y, e₁ = s(x, y) := Sym2.mem_iff_exists.mp he₁.2
    have h2 : ∃ y, e₂ = s(x, y) := Sym2.mem_iff_exists.mp he₂.2
    simp only [dif_pos h1, dif_pos h2] at heq
    rw [Classical.choose_spec h1, Classical.choose_spec h2, heq]

private lemma forest_strong_coloring_aux {V : Type} [Fintype V] [DecidableEq V] (Δ : ℕ) :
    ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n → H.IsAcyclic → H.maxDegree ≤ Δ →
      ∃ c : H.edgeSet → Fin (2 * Δ - 1), IsStrongEdgeColouring H c := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ hcard hac hΔ
    by_cases hE : H.edgeSet.Nonempty
    · obtain ⟨u, v, p, hp, hplen, hmax⟩ := exists_max_path hE
      cases p with
      | nil => simp at hplen
      | @cons _ x _ hux q =>
        have hΔpos : 1 ≤ Δ := by
          have hd : 1 ≤ H.degree u := by
            rw [← card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset H u x).mpr hux⟩
          exact hd.trans ((H.degree_le_maxDegree u).trans hΔ)
        obtain ⟨hu_nbr, wopt, hwopt_adj, hwopt⟩ := max_path_leaf_and_unique_branch hac hux q hp hmax
        let e0 : Sym2 V := s(u, x)
        have he0 : e0 ∈ H.edgeSet := hux
        let H' : SimpleGraph V := H.deleteEdges {e0}
        classical
        have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
        have hac' : H'.IsAcyclic := isAcyclic_of_le hle hac
        have hΔ' : H'.maxDegree ≤ Δ := (maxDegree_of_le hle).trans hΔ
        have hlt : H'.edgeFinset.card < n := by
          rw [← hcard]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => ?_, fun heq => ?_⟩
          · rw [mem_edgeFinset] at he ⊢; exact edgeSet_mono hle he
          · have hmem : e0 ∈ H.edgeFinset := mem_edgeFinset.mpr he0
            rw [← heq, mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
            exact hmem.2 rfl
        obtain ⟨c', hc'⟩ := ih H'.edgeFinset.card hlt H' rfl hac' hΔ'
        have hu_no_H' : ∀ f ∈ H'.edgeFinset, u ∉ f := by
          intro f hf huf
          rw [mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hf
          obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp huf
          have hmem : y ∈ H.neighborFinset u := (mem_neighborFinset H u y).mpr hf.1
          rw [hu_nbr, Finset.mem_singleton] at hmem
          subst hmem
          exact hf.2 rfl
        let Sx : Finset (Sym2 V) := H'.edgeFinset.filter (fun f => x ∈ f)
        have hSx_card : Sx.card ≤ Δ - 1 := by
          have hsub : Sx ⊆ (H.edgeFinset.filter (fun f => x ∈ f)).erase e0 := by
            intro f hf
            simp only [Sx, Finset.mem_filter, mem_edgeFinset] at hf
            rw [SimpleGraph.edgeSet_deleteEdges] at hf
            exact Finset.mem_erase.mpr ⟨hf.1.2, Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hf.1.1, hf.2⟩⟩
          have he0_mem : e0 ∈ H.edgeFinset.filter (fun f => x ∈ f) :=
            Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he0, Sym2.mem_mk_right u x⟩
          have hle1 : Sx.card ≤ (H.edgeFinset.filter (fun f => x ∈ f)).card - 1 := by
            simpa [Finset.card_erase_of_mem he0_mem] using Finset.card_le_card hsub
          have hle2 : (H.edgeFinset.filter (fun f => x ∈ f)).card ≤ H.degree x :=
            incident_edges_card_le_degree H x
          have hle3 : H.degree x ≤ Δ := (H.degree_le_maxDegree x).trans hΔ
          omega
        let Sw : Finset (Sym2 V) :=
          wopt.elim ∅ fun w => (H'.edgeFinset.filter (fun f => w ∈ f)).erase s(x, w)
        have hSw_card : Sw.card ≤ Δ - 1 := by
          cases hw : wopt with
          | none => simp [Sw, hw]
          | some w =>
            have hSw_eq : Sw = (H'.edgeFinset.filter (fun f => w ∈ f)).erase s(x, w) := by
              simp [Sw, hw]
            rw [hSw_eq]
            obtain ⟨hwx_H, hwu⟩ := hwopt_adj w hw
            have hne : s(x, w) ≠ s(u, x) := by
              intro hs
              rw [Sym2.eq_iff] at hs
              rcases hs with ⟨hxu, _⟩ | ⟨_, hwu'⟩
              · exact hux.ne hxu.symm
              · exact hwu hwu'
            have hxw_H' : H'.Adj x w := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hwx_H, hne⟩
            have hmem : s(x, w) ∈ H'.edgeFinset.filter (fun f => w ∈ f) :=
              Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxw_H', Sym2.mem_mk_right x w⟩
            have hle1 : ((H'.edgeFinset.filter (fun f => w ∈ f)).erase s(x, w)).card =
                (H'.edgeFinset.filter (fun f => w ∈ f)).card - 1 := Finset.card_erase_of_mem hmem
            have hle2 := incident_edges_card_le_degree H' w
            have hle3 := (H'.degree_le_maxDegree w).trans hΔ'
            omega
        let badEdges : Finset (Sym2 V) := Sx ∪ Sw
        have hbad_card : badEdges.card ≤ 2 * Δ - 2 := by
          have hun : (Sx ∪ Sw).card ≤ Sx.card + Sw.card := Finset.card_union_le Sx Sw
          change (Sx ∪ Sw).card ≤ 2 * Δ - 2
          omega
        let badCols : Finset (Fin (2 * Δ - 1)) :=
          badEdges.attach.image fun ⟨f, hf⟩ =>
            if hH' : f ∈ H'.edgeSet then c' ⟨f, hH'⟩ else ⟨0, by omega⟩
        have hfree : ∃ col : Fin (2 * Δ - 1), col ∉ badCols := by
          have hcard_lt : badCols.card < Fintype.card (Fin (2 * Δ - 1)) := by
            have h1 : badCols.card ≤ badEdges.card := by
              calc
                badCols.card ≤ badEdges.attach.card := Finset.card_image_le
                _ = badEdges.card := Finset.card_attach
            rw [Fintype.card_fin]
            omega
          by_contra hall
          push Not at hall
          have hsub : (Finset.univ : Finset (Fin (2 * Δ - 1))) ⊆ badCols := fun a _ => hall a
          have := Finset.card_le_card hsub
          rw [Finset.card_univ] at this
          omega
        obtain ⟨col, hcol⟩ := hfree
        have hconflict_mem : ∀ f ∈ H'.edgeFinset,
            (∃ a ∈ e0, ∃ b ∈ f, a = b ∨ H.Adj a b) → f ∈ badEdges := by
          intro f hf ⟨a, ha, b, hb, hrel⟩
          rw [Finset.mem_union]
          rcases Sym2.mem_iff.mp ha with hau | hax
          · subst a
            rcases hrel with hub_eq | hub
            · subst b; exact False.elim (hu_no_H' f hf hb)
            · have hbx : b = x := by
                have hmem : b ∈ H.neighborFinset u := (mem_neighborFinset H u b).mpr hub
                rw [hu_nbr, Finset.mem_singleton] at hmem
                exact hmem
              subst b
              left
              exact Finset.mem_filter.mpr ⟨hf, hb⟩
          · subst a
            rcases hrel with hxb_eq | hxb
            · subst b
              left
              exact Finset.mem_filter.mpr ⟨hf, hb⟩
            · obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hb
              have hbz : H'.Adj b z := by
                rw [mem_edgeFinset] at hf
                rw [hz] at hf
                exact hf
              by_cases hzx : z = x
              · left
                refine Finset.mem_filter.mpr ⟨hf, ?_⟩
                rw [hz, hzx]
                exact Sym2.mem_mk_right b x
              · have hdegb : 2 ≤ H.degree b := by
                  rw [← card_neighborFinset_eq_degree]
                  have hsub : ({x, z} : Finset V) ⊆ H.neighborFinset b := by
                    intro t ht
                    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                    rw [mem_neighborFinset]
                    rcases ht with rfl | rfl
                    · exact hxb.symm
                    · exact hle hbz
                  calc
                    2 = ({x, z} : Finset V).card := (Finset.card_pair (Ne.symm hzx)).symm
                    _ ≤ (H.neighborFinset b).card := Finset.card_le_card hsub
                have hw_eq : wopt = some b := hwopt b ((mem_neighborFinset H x b).mpr hxb) hdegb
                right
                have hSw_eq : Sw = (H'.edgeFinset.filter (fun g => b ∈ g)).erase s(x, b) := by
                  simp [Sw, hw_eq]
                rw [hSw_eq]
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hf, hb⟩⟩
                rw [hz]
                intro heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hbx, _⟩ | ⟨_, hzx'⟩
                · exact hxb.ne hbx.symm
                · exact hzx hzx'
        let c : H.edgeSet → Fin (2 * Δ - 1) := fun e =>
          if h : (e : Sym2 V) = e0 then col
          else c' ⟨e.1, by rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.2, h⟩⟩
        refine ⟨c, ?_⟩
        intro e f hef hcef a ha b hb
        by_cases he : (e : Sym2 V) = e0
        · have hfne : (f : Sym2 V) ≠ e0 := fun hf => hef (Subtype.ext (he.trans hf.symm))
          have hfH' : (f : Sym2 V) ∈ H'.edgeSet := by
            rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨f.2, hfne⟩
          have hceq : c' ⟨f.1, hfH'⟩ = col := by
            simpa [c, he, hfne] using hcef.symm
          have hnotbad : (f : Sym2 V) ∉ badEdges := by
            intro hmem
            apply hcol
            exact Finset.mem_image.mpr ⟨⟨f.1, hmem⟩, Finset.mem_attach _ _, by simp [hfH', hceq]⟩
          constructor
          · intro hab
            exact hnotbad (hconflict_mem f.1 (mem_edgeFinset.mpr hfH') ⟨a, he ▸ ha, b, hb, Or.inl hab⟩)
          · intro hab
            exact hnotbad (hconflict_mem f.1 (mem_edgeFinset.mpr hfH') ⟨a, he ▸ ha, b, hb, Or.inr hab⟩)
        · by_cases hf : (f : Sym2 V) = e0
          · have heH' : (e : Sym2 V) ∈ H'.edgeSet := by
              rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.2, he⟩
            have hceq : c' ⟨e.1, heH'⟩ = col := by
              simpa [c, he, hf] using hcef
            have hnotbad : (e : Sym2 V) ∉ badEdges := by
              intro hmem
              apply hcol
              exact Finset.mem_image.mpr ⟨⟨e.1, hmem⟩, Finset.mem_attach _ _, by simp [heH', hceq]⟩
            constructor
            · intro hab
              exact hnotbad (hconflict_mem e.1 (mem_edgeFinset.mpr heH') ⟨b, hf ▸ hb, a, ha, Or.inl hab.symm⟩)
            · intro hab
              exact hnotbad (hconflict_mem e.1 (mem_edgeFinset.mpr heH') ⟨b, hf ▸ hb, a, ha, Or.inr hab.symm⟩)
          · have heH' : (e : Sym2 V) ∈ H'.edgeSet := by
              rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.2, he⟩
            have hfH' : (f : Sym2 V) ∈ H'.edgeSet := by
              rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨f.2, hf⟩
            have hne' : (⟨e.1, heH'⟩ : H'.edgeSet) ≠ ⟨f.1, hfH'⟩ :=
              fun h => hef (Subtype.ext (congrArg (Subtype.val : H'.edgeSet → Sym2 V) h))
            have hceq : c' ⟨e.1, heH'⟩ = c' ⟨f.1, hfH'⟩ := by
              simpa [c, he, hf] using hcef
            obtain ⟨hneq, hnotadj⟩ := hc' ⟨e.1, heH'⟩ ⟨f.1, hfH'⟩ hne' hceq a ha b hb
            refine ⟨hneq, fun hadj => hnotadj ?_⟩
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨hadj, fun heq => ?_⟩
            rw [Set.mem_singleton_iff] at heq
            -- Wait: if s(a, b) = e0 = s(u, x), then u is in e or f, contradicting u not in H'
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hu_no_H' e.1 (mem_edgeFinset.mpr heH') ha
            · exact hu_no_H' f.1 (mem_edgeFinset.mpr hfH') hb
    · refine ⟨fun e => False.elim (hE ⟨e.1, e.2⟩), fun e => False.elim (hE ⟨e.1, e.2⟩)⟩

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R4.H1 := by
  classical
  intro V _ G _ hac
  exact forest_strong_coloring_aux G.maxDegree G.edgeFinset.card G rfl hac le_rfl
