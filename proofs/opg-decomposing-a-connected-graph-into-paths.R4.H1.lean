import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R4

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped BigOperators

private lemma isAcyclic_of_le {V : Type} {H G : SimpleGraph V} (hle : H ≤ G) (hG : G.IsAcyclic) :
    H.IsAcyclic := by
  intro v c hc
  exact hG (c.mapLe hle) (hc.mapLe hle)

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

private lemma edges_mapLe' {V : Type} {H G : SimpleGraph V} (hle : H ≤ G) :
    ∀ {u v : V} (w : H.Walk u v), (w.mapLe hle).edges = w.edges
  | _, _, .nil => rfl
  | _, _, .cons _ q => congrArg _ (edges_mapLe' hle q)

private lemma path_edges_incident_card {V : Type} [DecidableEq V] {H : SimpleGraph V} :
    ∀ {u v : V} (p : H.Walk u v), p.IsPath → ∀ x : V,
      (p.edges.filter (fun e => decide (x ∈ e))).length =
        (if x = u then 1 else 0) + (if x = v then 1 else 0) +
        (if x ∈ p.support ∧ x ≠ u ∧ x ≠ v then 2 else 0) -
        (if p.length = 0 ∧ x = u then 2 else 0) := by
  intro u v p hp
  induction p with
  | @nil w =>
    intro x
    simp only [Walk.edges_nil, List.filter_nil, List.length_nil, Walk.length_nil, Walk.support_nil,
      List.mem_singleton, true_and]
    by_cases hx : x = w <;> simp [hx]
  | @cons a b c hab q ih =>
    intro x
    have hq : q.IsPath := hp.of_cons
    have ha_not : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hab_ne : a ≠ b := hab.ne
    have hrec := ih hq x
    rw [Walk.edges_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := hab_ne
      have hx_notq : x ∉ q.support := ha_not
      have hxc : x ≠ c := fun h => hx_notq (h ▸ q.end_mem_support)
      have hq_filt : (q.edges.filter (fun e => decide (x ∈ e))).length = 0 := by
        rw [hrec]
        have : ¬ (x = b) := hxb
        have : ¬ (x = c) := hxc
        have : ¬ (x ∈ q.support ∧ x ≠ b ∧ x ≠ c) := fun h => hx_notq h.1
        split_ifs <;> omega
      have hdec : decide (x ∈ s(x, b)) = true := by simp
      rw [hdec]
      simp only [ite_true, List.length_cons, hq_filt, Walk.length_cons, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, false_and, ite_false]
      simp [hxc]
    · by_cases hxb : x = b
      · subst hxb
        have hdec : decide (x ∈ s(a, x)) = true := by simp
        rw [hdec]
        simp only [ite_true, List.length_cons, hrec, Walk.length_cons, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, false_and, ite_false, Walk.support_cons, List.mem_cons]
        have hx_in_q : x ∈ q.support := q.start_mem_support
        by_cases hxc : x = c
        · subst hxc
          have hq0 : q.length = 0 := by
            cases q with
            | nil => rfl
            | cons _ q1 =>
              exfalso
              have hnd := hq.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 q1.end_mem_support
          simp [hxa, hq0]
        · have hqne0 : q.length ≠ 0 := fun h0 => hxc (Walk.eq_of_length_eq_zero h0)
          simp [hxa, hxc, hx_in_q, hqne0]
      · have hdec : decide (x ∈ s(a, b)) = false := by simp [Sym2.mem_iff, hxa, hxb]
        rw [hdec]
        simp only [Bool.false_eq_true, ite_false, hrec, Walk.length_cons, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, false_and, ite_false, Walk.support_cons, List.mem_cons]
        simp [hxa, hxb]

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

private lemma max_path_start_degree_one {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hac : H.IsAcyclic)
    {u v : V} (p : H.Walk u v) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ (u' v' : V) (q : H.Walk u' v'), q.IsPath → q.length ≤ p.length) :
    H.degree u = 1 := by
  cases p with
  | nil => simp at hlen
  | cons hab q =>
    rename_i b
    have hsub : H.neighborFinset u = {b} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro haw
        by_contra hwb
        by_cases hwin : w ∈ (Walk.cons hab q).support
        · have hwa : w ≠ u := haw.ne.symm
          have hwinq : w ∈ q.support := by
            rw [Walk.support_cons, List.mem_cons] at hwin
            exact hwin.resolve_left hwa
          let r : H.Walk b w := q.takeUntil w hwinq
          have hr_path : r.IsPath := (hp.of_cons).takeUntil hwinq
          have ha_notq : u ∉ q.support := by
            have hnd := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have ha_notr : u ∉ r.support := fun h => ha_notq (Walk.support_takeUntil_subset_support q hwinq h)
          have hstep : (Walk.cons hab r).IsPath := Walk.IsPath.cons hr_path ha_notr
          have hne_edge : s(w, u) ∉ (Walk.cons hab r).edges := by
            rw [Walk.edges_cons, List.mem_cons, not_or]
            constructor
            · intro heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hwu, _⟩ | ⟨hwb', _⟩
              · exact hwa hwu
              · exact hwb hwb'
            · intro hmem
              exact ha_notr (mem_support_of_mem_edges' r hmem (Sym2.mem_mk_right w u))
          let cyc : H.Walk w w := Walk.cons haw.symm (Walk.cons hab r)
          have hcyc : cyc.IsCycle := by
            refine ⟨⟨⟨?_⟩, fun h => by have hl := congrArg Walk.length h; simp [cyc] at hl⟩, ?_⟩
            · rw [Walk.edges_cons, List.nodup_cons]
              exact ⟨hne_edge, hstep.isTrail.edges_nodup⟩
            · simpa [cyc, Walk.support_cons] using hstep.support_nodup
          exact hac cyc hcyc
        · have hlonger : (Walk.cons haw.symm (Walk.cons hab q)).IsPath :=
            Walk.IsPath.cons hp hwin
          have hle := hmax w v (Walk.cons haw.symm (Walk.cons hab q)) hlonger
          simp only [Walk.length_cons] at hle
          omega
      · rintro rfl; exact hab
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_singleton]

private lemma max_path_end_degree_one {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hac : H.IsAcyclic)
    {u v : V} (p : H.Walk u v) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ (u' v' : V) (q : H.Walk u' v'), q.IsPath → q.length ≤ p.length) :
    H.degree v = 1 := by
  refine max_path_start_degree_one hac p.reverse hp.reverse (by simpa using hlen) ?_
  intro u' v' q hq
  simpa using hmax u' v' q hq

private lemma degree_deleteEdges_path {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {u v : V} (p : H.Walk u v) (hp : p.IsPath) (x : V) :
    let H' := H.deleteEdges (p.edges.toFinset : Set (Sym2 V))
    (by classical exact H'.degree x) + (p.edges.filter (fun e => decide (x ∈ e))).length =
      H.degree x := by
  classical
  intro H'
  have hsub : H'.neighborFinset x ⊆ H.neighborFinset x := by
    intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy.1
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  have hbij : (H.neighborFinset x \ H'.neighborFinset x).card =
      (p.edges.toFinset.filter (fun e => x ∈ e)).card := by
    refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset, SimpleGraph.deleteEdges_adj] at hy
      have hadj : H.Adj x y := hy.1
      have hmem : s(x, y) ∈ p.edges.toFinset := by
        by_contra hnot
        exact hy.2 ⟨hadj, Finset.mem_coe.not.mpr hnot⟩
      exact Finset.mem_filter.mpr ⟨hmem, Sym2.mem_mk_left x y⟩
    · intro y₁ _ y₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · intro e he
      rw [Finset.mem_filter, List.mem_toFinset] at he
      rcases he with ⟨he_edges, hx_in⟩
      have he_H : e ∈ H.edgeSet := Walk.edges_subset_edgeSet p he_edges
      rcases Sym2.mem_iff_exists.mp hx_in with ⟨y, rfl⟩
      have hadj : H.Adj x y := he_H
      refine ⟨y, ?_, rfl⟩
      rw [Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset, SimpleGraph.deleteEdges_adj]
      refine ⟨hadj, fun h' => h'.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr he_edges))⟩
  have hlen_eq : (p.edges.filter (fun e => decide (x ∈ e))).length =
      (p.edges.toFinset.filter (fun e => x ∈ e)).card := by
    have hnd : (p.edges.filter (fun e => decide (x ∈ e))).Nodup :=
      hp.isTrail.edges_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext e
    simp
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hlen_eq, ← hbij]
  omega

private lemma forest_path_decomp_aux {V : Type} [Fintype V] [DecidableEq V] :
    ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = n → H.IsAcyclic →
      HasPathDecomposition H ((Finset.univ.filter (fun x : V => Odd (H.degree x))).card / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ hcard hac
    by_cases hE : H.edgeSet.Nonempty
    · obtain ⟨u, v, p, hp, hplen, hmax⟩ := exists_max_path hE
      have huv : u ≠ v := by
        cases p with
        | nil => simp at hplen
        | cons hab q =>
          intro heq
          subst heq
          have hnd := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 q.end_mem_support
      have hdu : H.degree u = 1 := max_path_start_degree_one hac p hp hplen hmax
      have hdv : H.degree v = 1 := max_path_end_degree_one hac p hp hplen hmax
      let H' : SimpleGraph V := H.deleteEdges (p.edges.toFinset : Set (Sym2 V))
      classical
      have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
      have hac' : H'.IsAcyclic := isAcyclic_of_le hle hac
      have hlt : H'.edgeFinset.card < n := by
        rw [← hcard]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono hle he
        · intro heq
          cases p with
          | nil => simp at hplen
          | cons hab q =>
            rename_i b
            have hmem : s(u, b) ∈ H.edgeFinset := mem_edgeFinset.mpr hab
            rw [← heq, mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
            exact hmem.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr (by simp [Walk.edges_cons])))
      have hdeg' : ∀ x : V,
          H'.degree x + (p.edges.filter (fun e => decide (x ∈ e))).length = H.degree x :=
        fun x => by simpa [H'] using degree_deleteEdges_path H p hp x
      have hdu' : H'.degree u = 0 := by
        have h1 := hdeg' u
        have h2 := path_edges_incident_card p hp u
        have hlen0 : p.length ≠ 0 := by omega
        simp [huv, hlen0] at h2
        omega
      have hdv' : H'.degree v = 0 := by
        have h1 := hdeg' v
        have h2 := path_edges_incident_card p hp v
        have hlen0 : p.length ≠ 0 := by omega
        simp [huv.symm, hlen0] at h2
        omega
      have hodd_eq : Finset.univ.filter (fun x : V => Odd (H.degree x)) =
          insert u (insert v (Finset.univ.filter (fun x : V => Odd (H'.degree x)))) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxu : x = u
        · subst hxu; simp [hdu]
        · by_cases hxv : x = v
          · subst hxv; simp [hdv]
          · simp only [hxu, hxv, false_or]
            have h1 := hdeg' x
            have h2 := path_edges_incident_card p hp x
            have hlen0 : p.length ≠ 0 := by omega
            simp only [hxu, hxv, hlen0, ite_false, zero_add, add_zero, false_and, Nat.sub_zero] at h2
            split_ifs at h2
            · rw [h2] at h1
              rw [← h1]
              constructor
              · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
              · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
            · rw [h2] at h1
              rw [← h1, add_zero]
      have hu_not : u ∉ Finset.univ.filter (fun x : V => Odd (H'.degree x)) := by
        simp [hdu']
      have hv_not : v ∉ Finset.univ.filter (fun x : V => Odd (H'.degree x)) := by
        simp [hdv']
      have hodd_card : (Finset.univ.filter (fun x : V => Odd (H.degree x))).card =
          (Finset.univ.filter (fun x : V => Odd (H'.degree x))).card + 2 := by
        rw [hodd_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hv_not]
        simp [huv, hu_not]
      set m' := (Finset.univ.filter (fun x : V => Odd (H'.degree x))).card / 2
      have hm_eq : (Finset.univ.filter (fun x : V => Odd (H.degree x))).card / 2 = m' + 1 := by
        rw [hodd_card]; omega
      rw [hm_eq]
      obtain ⟨P', hP'path, hP'cov⟩ := ih H'.edgeFinset.card hlt H' rfl hac'
      let P : Fin (m' + 1) → Σ a b : V, H.Walk a b :=
        Fin.lastCases ⟨u, v, p⟩ (fun i => ⟨(P' i).1, (P' i).2.1, (P' i).2.2.mapLe hle⟩)
      have hPlast : P (Fin.last m') = ⟨u, v, p⟩ := Fin.lastCases_last
      have hPcast : ∀ j : Fin m', P j.castSucc = ⟨(P' j).1, (P' j).2.1, (P' j).2.2.mapLe hle⟩ :=
        fun j => Fin.lastCases_castSucc j
      refine ⟨P, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · rw [hPlast]; exact hp
        · intro j; rw [hPcast j]; exact (hP'path j).mapLe hle
      · intro e he
        by_cases hep : e ∈ p.edges
        · refine ⟨Fin.last m', ?_, ?_⟩
          · change e ∈ (P (Fin.last m')).2.2.edges; rw [hPlast]; exact hep
          · intro j hj
            refine Fin.lastCases (fun _ => rfl) (fun k hmemk => ?_) j hj
            change e ∈ (P k.castSucc).2.2.edges at hmemk
            rw [hPcast k] at hmemk
            dsimp only at hmemk
            rw [edges_mapLe' hle] at hmemk
            have heH' : e ∈ H'.edgeSet := Walk.edges_subset_edgeSet (P' k).2.2 hmemk
            rw [SimpleGraph.edgeSet_deleteEdges] at heH'
            exact False.elim (heH'.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr hep)))
        · have heH' : e ∈ H'.edgeSet := by
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨he, fun h => hep (List.mem_toFinset.mp (Finset.mem_coe.mp h))⟩
          obtain ⟨k, hk, huniq⟩ := hP'cov e heH'
          refine ⟨k.castSucc, ?_, ?_⟩
          · change e ∈ (P k.castSucc).2.2.edges; rw [hPcast k]; dsimp only; rw [edges_mapLe' hle]; exact hk
          · intro j hj
            refine Fin.lastCases (fun hlast => ?_) (fun l hl => ?_) j hj
            · change e ∈ (P (Fin.last m')).2.2.edges at hlast
              rw [hPlast] at hlast; exact False.elim (hep hlast)
            · change e ∈ (P l.castSucc).2.2.edges at hl
              rw [hPcast l] at hl
              dsimp only at hl
              rw [edges_mapLe' hle] at hl
              exact congrArg Fin.castSucc (huniq l hl)
    · have hempty : ∀ e : Sym2 V, e ∉ H.edgeSet := fun e he => hE ⟨e, he⟩
      have hdeg0 : ∀ x : V, H.degree x = 0 := by
        intro x
        rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        exact hempty s(x, y) ((mem_neighborFinset H x y).mp hy)
      have hodd0 : (Finset.univ.filter (fun x : V => Odd (H.degree x))).card = 0 := by
        simp [hdeg0]
      rw [hodd0]
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun e he => False.elim (hempty e he)⟩

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R4.H1 := by
  classical
  intro V _ G htree
  let m := (Finset.univ.filter (fun x : V => Odd (G.degree x))).card / 2
  refine ⟨m, ?_, forest_path_decomp_aux G.edgeFinset.card G rfl htree.isAcyclic⟩
  have hle : (Finset.univ.filter (fun x : V => Odd (G.degree x))).card ≤ Fintype.card V := by
    simpa using Finset.card_filter_le (Finset.univ : Finset V) (fun x : V => Odd (G.degree x))
  omega
