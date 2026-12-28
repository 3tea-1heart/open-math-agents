import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1

-- Credit: @AvPrince26
-- Original Hall proof by @muhuuh. Fiber counts and induced-graph edge bound by @scsa007316.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.bounded_degree.R3.H2.lean#L24-L148 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Erdos743.erdos_743.variants.bounded_degree.R3.H2.lean#L150-L191 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374855
-- Count directly on Hall subfamilies. For a set of requests S, either each
-- requested vertex can pay from its own outgoing edges, or the requests
-- outside the support of S pay for every edge missed by S.

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2_H1_R1.H2 := by
  intro n ι J A L x hA hdeg hx hload ht
  let t := fun j : J => L.edgeFinset.filter (fun e => x j ∈ e)
  have hall : ∀ S : Finset J, #S ≤ #(S.biUnion t) := by
    intro S
    let U := S.image (fun j : J => x j)
    let r := fun v => #{j ∈ J | x j = v}
    have sub : U ⊆ A := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact hx j j.2
    have size : #S ≤ #(J.filter (fun j => x j ∈ U)) := by
      let f := Function.Embedding.subtype (fun j => j ∈ J)
      have hs : S.map f ⊆ J.filter (fun j => x j ∈ U) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
        exact mem_filter.mpr ⟨k.2, mem_image_of_mem (fun j : J => x j) hk⟩
      simpa only [card_map] using card_le_card hs
    have hit (e) (he : e ∈ L.edgeFinset) (v) (hv : v ∈ U) (hve : v ∈ e) : e ∈ S.biUnion t := by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨he, hve⟩⟩
    by_cases small : ∀ v ∈ U, r v + (#U - 1) ≤ L.degree v
    · let B := fun v => (L.neighborFinset v \ U).image (fun w => s(v,w))
      have disj : (U : Set _).PairwiseDisjoint B := by
        intro v _ v' hv' hne
        refine Finset.disjoint_left.mpr ?_
        intro e he he'
        obtain ⟨w, hw, rfl⟩ := mem_image.mp he
        obtain ⟨z, _, hz⟩ := mem_image.mp he'
        rcases Sym2.eq_iff.mp hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne h.symm
        · exact (mem_sdiff.mp hw).2 (h ▸ mem_coe.mp hv')
      calc
        #S ≤ ∑ v ∈ U, r v := by
          unfold r
          rwa [sum_card_fiberwise_eq_card_filter]
        _ ≤ ∑ v ∈ U, #(B v) := by
          refine sum_le_sum fun v hv => ?_
          have hin : L.neighborFinset v ∩ U ⊆ U.erase v := by
            intro w hw
            obtain ⟨hw, hu⟩ := mem_inter.mp hw
            exact mem_erase.mpr ⟨((L.mem_neighborFinset v w).mp hw).ne.symm, hu⟩
          have h := card_le_card hin
          rw [card_erase_of_mem hv] at h
          have hs := card_sdiff_add_card_inter (L.neighborFinset v) U
          rw [card_neighborFinset_eq_degree] at hs
          have hd := small v hv
          unfold B
          rw [card_image_of_injective _ (fun _ _ he => Sym2.congr_right.mp he)]
          omega
        _ = #(U.biUnion B) := (card_biUnion disj).symm
        _ ≤ _ := by
          refine card_le_card fun e he => ?_
          obtain ⟨v, hv, he⟩ := mem_biUnion.mp he
          obtain ⟨w, hw, rfl⟩ := mem_image.mp he
          refine hit s(v,w) ?_ v hv (Sym2.mem_mk_left v w)
          rw [mem_edgeFinset, mem_edgeSet]
          exact (L.mem_neighborFinset v w).mp (mem_sdiff.mp hw).1
    · push Not at small
      obtain ⟨v, hv, hbad⟩ := small
      let W := A \ U
      have hu : 0 < #U := card_pos.mpr ⟨v, hv⟩
      have hw : #W = #A - #U := card_sdiff_of_subset sub
      have lower : ∀ w ∈ W, #W - 1 ≤ 2 * r w := by
        intro w h
        have hd := hdeg v (sub hv)
        have hi := (hload v (sub hv)).2
        have lo := (hload w (mem_sdiff.mp h).1).1
        unfold r at hbad ⊢
        omega
      have pay : (#W).choose 2 ≤ #(J.filter (fun j => x j ∉ U)) := by
        have h := card_nsmul_le_sum W (fun w => 2 * r w) (#W - 1) lower
        unfold r at h
        rw [smul_eq_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter] at h
        have hm : #(J.filter (fun j => x j ∈ W)) ≤ #(J.filter (fun j => x j ∉ U)) := by
          refine card_le_card fun j hj => ?_
          exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_sdiff.mp (mem_filter.mp hj).2).2⟩
        rw [Nat.choose_two_right]
        omega
      have miss : #(L.edgeFinset \ S.biUnion t) ≤ (#W).choose 2 := by
        have hbound := (L.induce (W : Set _)).card_edgeFinset_le_card_choose_two
        have hcard : Fintype.card (W : Set (Fin n)) = #W := by simp
        rw [← L.card_filter_edgeFinset_toFinset_subset W, hcard] at hbound
        refine le_trans (card_le_card ?_) hbound
        intro e he
        obtain ⟨he, hmiss⟩ := mem_sdiff.mp he
        refine mem_filter.mpr ⟨he, fun w hw' => ?_⟩
        have hwe := Sym2.mem_toFinset.mp hw'
        refine mem_sdiff.mpr ⟨?_, fun h => hmiss (hit e he w h hwe)⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : L.Adj a b := mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact hA _ _ hab
          · exact hA _ _ hab.symm
      have inc : S.biUnion t ⊆ L.edgeFinset := by
        intro e he
        obtain ⟨j, _, he⟩ := mem_biUnion.mp he
        exact (mem_filter.mp he).1
      have splitJ := card_filter_add_card_filter_not (s := J) (fun j => x j ∈ U)
      have splitE := card_sdiff_of_subset inc
      omega
  obtain ⟨f, inj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have mem : ∀ j : J, x j ∈ f j := fun j => (mem_filter.mp (hf j)).2
  let y := fun j : ι => if h : j ∈ J then Sym2.Mem.other (mem ⟨j,h⟩) else x j
  have hy : ∀ j (h : j ∈ J), s(x j, y j) = f ⟨j,h⟩ := by
    intro j h
    simp only [y, dif_pos h]
    exact Sym2.other_spec (mem ⟨j,h⟩)
  refine ⟨y, fun j hj => ?_, fun j hj k hk heq => ?_⟩
  · have h := mem_edgeFinset.mp (mem_filter.mp (hf ⟨j,hj⟩)).1
    rw [← hy j hj, mem_edgeSet] at h
    exact h
  · exact congrArg Subtype.val (inj ((hy j hj).symm.trans (heq.trans (hy k hk))))
