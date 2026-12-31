import OMAReductions.R_arxiv_2302_12224_c2_R1

open Filter MeasureTheory OMA.S_arxiv_2302_12224_c2 OMA.R_arxiv_2302_12224_c2_R1
open scoped BigOperators Topology

/-- Every edge of a walk in `edgeGraph` corresponds to an occupied label in `Edge ℤ d`. -/
private lemma walk_edge_labels {d : ℕ} {occupied : Edge ℤ d → Prop} :
    ∀ {x y : Vertex ℤ d} (w : (edgeGraph occupied).Walk x y),
      ∃ F : Finset (Edge ℤ d),
        (∀ e ∈ F, occupied e) ∧
        ∀ {R : Type} [AddZeroClass R] [One R] (f : Vertex ℤ d → Vertex R d)
          (occ' : Edge R d → Prop)
          (hf_add : ∀ x (i : Fin d), f (x + Pi.single i 1) = f x + Pi.single i 1)
          (hf_occ : ∀ e ∈ F, occ' (f e.1, e.2))
          (hf_inj : Set.InjOn f {v | v ∈ w.support}),
          ∃ w' : (edgeGraph occ').Walk (f x) (f y),
            w'.support = w.support.map f ∧ w'.edges = w.edges.map (Sym2.map f)
  | _, _, .nil => ⟨∅, by simp, fun f _ _ _ _ => ⟨.nil, rfl, rfl⟩⟩
  | x, z, SimpleGraph.Walk.cons (v := y) hxy q => by
    classical
    obtain ⟨Fq, hFq_occ, hFq_map⟩ := walk_edge_labels q
    have hstep : ∃ e : Edge ℤ d, occupied e ∧
        ((e.1 = x ∧ y = e.1 + Pi.single e.2 1) ∨ (e.1 = y ∧ x = e.1 + Pi.single e.2 1)) := by
      rcases hxy.2 with ⟨i, hi, hy⟩ | ⟨i, hi, hx⟩
      · exact ⟨(x, i), hi, Or.inl ⟨rfl, hy⟩⟩
      · exact ⟨(y, i), hi, Or.inr ⟨rfl, hx⟩⟩
    obtain ⟨e0, he0_occ, he0_end⟩ := hstep
    refine ⟨insert e0 Fq, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | hq
      · exact he0_occ
      · exact hFq_occ e hq
    · intro R _ _ f occ' hf_add hf_occ hf_inj
      have hx_mem : x ∈ (SimpleGraph.Walk.cons hxy q).support := by simp
      have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy q).support := by simp [q.start_mem_support]
      have hne_f : f x ≠ f y := fun h => hxy.1 (hf_inj hx_mem hy_mem h)
      have hq_inj : Set.InjOn f {v | v ∈ q.support} :=
        hf_inj.mono fun v hv => List.mem_cons_of_mem x hv
      obtain ⟨q', hq'supp, hq'edges⟩ :=
        hFq_map f occ' hf_add (fun e he => hf_occ e (Finset.mem_insert_of_mem he)) hq_inj
      have hxy' : (edgeGraph occ').Adj (f x) (f y) := by
        refine ⟨hne_f, ?_⟩
        have he0' : occ' (f e0.1, e0.2) := hf_occ e0 (Finset.mem_insert_self e0 Fq)
        rcases he0_end with ⟨hx0, hy0⟩ | ⟨hy0, hx0⟩
        · left
          refine ⟨e0.2, ?_, ?_⟩
          · rwa [hx0] at he0'
          · rw [hy0, hf_add, hx0]
        · right
          refine ⟨e0.2, ?_, ?_⟩
          · rwa [hy0] at he0'
          · rw [hx0, hf_add, hy0]
      refine ⟨SimpleGraph.Walk.cons hxy' q', ?_, ?_⟩
      · simp [hq'supp]
      · simp [hq'edges]

/-- A finite edge set `F` contains a cycle if `edgeGraph (· ∈ F)` is not acyclic. -/
private def ContainsCycle {d : ℕ} (F : Finset (Edge ℤ d)) : Prop :=
  ¬ (edgeGraph fun e : Edge ℤ d => e ∈ F).IsAcyclic

private lemma cylinder_null_of_containsCycle {d : ℕ} {β : ℝ} (_hβ : 0 < β)
    {μ : Measure (Configuration d)} [IsProbabilityMeasure μ]
    (hlim : IsTorusLimit β μ) (F : Finset (Edge ℤ d)) (hcyc : ContainsCycle F) :
    μ {ω | ∀ e ∈ F, ω e = true} = 0 := by
  classical
  have hex : ∃ (v : Vertex ℤ d) (c : (edgeGraph fun e => e ∈ F).Walk v v), c.IsCycle := by
    unfold ContainsCycle SimpleGraph.IsAcyclic at hcyc
    push Not at hcyc
    exact hcyc
  obtain ⟨v, c, hc⟩ := hex
  obtain ⟨Fc, hFc_sub, hFc_map⟩ := walk_edge_labels c
  obtain ⟨sides, hmono, htend⟩ := hlim
  -- Choose N large enough that reduction mod (n + 3) is injective on c.support
  let M : ℕ := c.support.toFinset.sup fun x => Finset.univ.sup fun i : Fin d => (x i).natAbs
  let N : ℕ := 2 * M
  have hzero_ev : ∀ᶠ k in atTop,
      (∑ A : Finset (TorusEdge d (sides k)),
        if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
      (∑ A : Finset (TorusEdge d (sides k)), weight β A) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have hsk : N ≤ sides k := hk.trans (hmono.id_le k)
    let f : Vertex ℤ d → Vertex (ZMod (sides k + 3)) d := fun x i => (x i : ZMod (sides k + 3))
    have hf_add : ∀ x (i : Fin d), f (x + Pi.single i 1) = f x + Pi.single i 1 := by
      intro x i
      funext j
      by_cases hji : j = i
      · subst hji; simp [f]
      · simp [f, Pi.single_eq_of_ne hji]
    have hf_inj : Set.InjOn f {v | v ∈ c.support} := by
      intro x hx y hy heq
      funext i
      have hxb : (x i).natAbs ≤ M :=
        (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun z : Vertex ℤ d => Finset.univ.sup fun j : Fin d => (z j).natAbs)
            (List.mem_toFinset.mpr hx))
      have hyb : (y i).natAbs ≤ M :=
        (Finset.le_sup (f := fun j : Fin d => (y j).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun z : Vertex ℤ d => Finset.univ.sup fun j : Fin d => (z j).natAbs)
            (List.mem_toFinset.mpr hy))
      have hmod : (x i : ZMod (sides k + 3)) = (y i : ZMod (sides k + 3)) := congrFun heq i
      have hdvd : ((sides k + 3 : ℕ) : ℤ) ∣ x i - y i :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) (sides k + 3)).mp hmod.symm
      have hsub : (x i - y i).natAbs < sides k + 3 := by omega
      have hdvd_nat : (sides k + 3) ∣ (x i - y i).natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr hdvd
      have h0 : (x i - y i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_nat hsub
      have hd0 : x i - y i = 0 := Int.natAbs_eq_zero.mp h0
      omega
    have hnum0 : ∑ A : Finset (TorusEdge d (sides k)),
        (if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) = 0 := by
      refine Finset.sum_eq_zero fun A _ => ?_
      split_ifs with hA
      · have hnot_ac : ¬ (edgeGraph fun e => e ∈ A).IsAcyclic := by
          intro hAac
          have hf_occ : ∀ e ∈ Fc, (f e.1, e.2) ∈ A := fun e he => hA e (hFc_sub e he)
          obtain ⟨c', hc'supp, hc'edges⟩ := hFc_map f (fun e => e ∈ A) hf_add hf_occ hf_inj
          have hsym_inj : Set.InjOn (Sym2.map f) {e | e ∈ c.edges} := by
            intro e₁ he₁ e₂ he₂ heq
            induction e₁ using Sym2.ind with
            | _ a₁ b₁ =>
              induction e₂ using Sym2.ind with
              | _ a₂ b₂ =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
                have ha₁ : a₁ ∈ c.support := c.fst_mem_support_of_mem_edges he₁
                have hb₁ : b₁ ∈ c.support := c.snd_mem_support_of_mem_edges he₁
                have ha₂ : a₂ ∈ c.support := c.fst_mem_support_of_mem_edges he₂
                have hb₂ : b₂ ∈ c.support := c.snd_mem_support_of_mem_edges he₂
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · left; exact ⟨hf_inj ha₁ ha₂ h1, hf_inj hb₁ hb₂ h2⟩
                · right; exact ⟨hf_inj ha₁ hb₂ h1, hf_inj hb₁ ha₂ h2⟩
          have hc'_nd : c'.edges.Nodup := by
            rw [hc'edges]
            exact hc.isTrail.edges_nodup.map_on hsym_inj
          have hc'_ne : c' ≠ .nil := by
            intro hnil
            have hlen : c'.edges.length = c.edges.length := by rw [hc'edges, List.length_map]
            rw [hnil, SimpleGraph.Walk.edges_nil, List.length_nil] at hlen
            have := hc.three_le_length
            rw [SimpleGraph.Walk.length_edges] at hlen
            omega
          have hc'_snd : c'.support.tail.Nodup := by
            rw [hc'supp]
            have htail : (c.support.map f).tail = c.support.tail.map f := List.map_tail.symm
            rw [htail]
            exact hc.support_nodup.map_on (hf_inj.mono fun x hx => List.mem_of_mem_tail hx)
          have hc'_cyc : c'.IsCycle := ⟨⟨⟨hc'_nd⟩, hc'_ne⟩, hc'_snd⟩
          exact hAac c' hc'_cyc
        unfold weight
        rw [if_neg hnot_ac]
      · rfl
    rw [hnum0, zero_div]
  have hreal0 : (μ {ω | ∀ e ∈ F, ω e = true}).toReal = 0 :=
    tendsto_nhds_unique (htend F) (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
  have hne_top : μ {ω | ∀ e ∈ F, ω e = true} ≠ ⊤ := measure_ne_top μ _
  exact (ENNReal.toReal_eq_zero_iff (μ {ω | ∀ e ∈ F, ω e = true})).mp hreal0 |>.resolve_right hne_top

theorem OMA.solution : OMA.R_arxiv_2302_12224_c2_R1.H1 := by
  intro d _ β hβ μ _ hlim
  rw [ae_iff]
  have hsub : {ω : Configuration d | ¬ (edgeGraph fun e => ω e = true).IsAcyclic} ⊆
      ⋃ (F : Finset (Edge ℤ d)), ⋃ (_ : ContainsCycle F), {ω : Configuration d | ∀ e ∈ F, ω e = true} := by
    intro ω hω
    have hex : ∃ (v : Vertex ℤ d) (c : (edgeGraph fun e => ω e = true).Walk v v), c.IsCycle := by
      simp only [Set.mem_ofPred_eq, SimpleGraph.IsAcyclic] at hω
      push Not at hω
      exact hω
    obtain ⟨v, c, hc⟩ := hex
    obtain ⟨F, hFocc, hFmap⟩ := walk_edge_labels c
    have hFcyc : ContainsCycle F := by
      intro hFac
      obtain ⟨c', hc'supp, hc'edges⟩ := hFmap id (fun e => e ∈ F)
        (fun _ _ => rfl) (fun _ h => h) (Set.injOn_id _)
      have hc'_cyc : c'.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · rw [hc'edges]; simpa using hc.isTrail.edges_nodup
        · intro hnil
          have hl : c'.edges.length = c.edges.length := by rw [hc'edges, List.length_map]
          rw [hnil, SimpleGraph.Walk.edges_nil, List.length_nil, SimpleGraph.Walk.length_edges] at hl
          have := hc.three_le_length
          omega
        · rw [hc'supp]; simpa using hc.support_nodup
      exact hFac c' hc'_cyc
    exact Set.mem_iUnion₂.mpr ⟨F, hFcyc, hFocc⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun F => ?_
  refine measure_iUnion_null fun hFcyc => ?_
  exact cylinder_null_of_containsCycle hβ hlim F hFcyc
