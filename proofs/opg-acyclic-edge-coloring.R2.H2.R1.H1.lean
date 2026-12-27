import OMAReductions.R_opg_acyclic_edge_coloring_R2_H2_R1

namespace OMA_opg_acyclic_edge_coloring_R2_H2_R1_H1

open SimpleGraph Finset

private lemma exists_perm_image_union_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) :
    ∃ σ : Equiv.Perm α, (A.image σ ∪ B).card ≤ max A.card B.card := by
  classical
  have hle : ∀ X Y : Finset α, X.card ≤ Y.card →
      ∃ σ : Equiv.Perm α, X.image σ ⊆ Y := by
    intro X Y hXY
    obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hXY
    have h1 : Fintype.card {x : α // x ∈ X} = Fintype.card {y : α // y ∈ Y'} := by
      rw [Fintype.card_coe, Fintype.card_coe, hY'card]
    have h2 : Fintype.card {x : α // x ∉ X} = Fintype.card {y : α // y ∉ Y'} := by
      have hc1 : Fintype.card {x : α // x ∉ X} = Fintype.card (Xᶜ : Finset α) := by
        refine Fintype.card_congr ?_
        exact Equiv.subtypeEquivRight (fun x => by simp)
      have hc2 : Fintype.card {y : α // y ∉ Y'} = Fintype.card (Y'ᶜ : Finset α) := by
        refine Fintype.card_congr ?_
        exact Equiv.subtypeEquivRight (fun y => by simp)
      rw [hc1, hc2, Fintype.card_coe, Fintype.card_coe, card_compl, card_compl, hY'card]
    let e1 : {x : α // x ∈ X} ≃ {y : α // y ∈ Y'} := Fintype.equivOfCardEq h1
    let e2 : {x : α // x ∉ X} ≃ {y : α // y ∉ Y'} := Fintype.equivOfCardEq h2
    let eX : {x : α // x ∈ X} ⊕ {x : α // x ∉ X} ≃ α := Equiv.sumCompl (fun x => x ∈ X)
    let eY : {y : α // y ∈ Y'} ⊕ {y : α // y ∉ Y'} ≃ α := Equiv.sumCompl (fun y => y ∈ Y')
    let σ : Equiv.Perm α := eX.symm.trans ((Equiv.sumCongr e1 e2).trans eY)
    refine ⟨σ, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hσx : σ x = (e1 ⟨x, hx⟩).1 := by
      simp [σ, eX, eY, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hσx]
    exact hY'sub (e1 ⟨x, hx⟩).2
  by_cases hAB : A.card ≤ B.card
  · obtain ⟨σ, hσ⟩ := hle A B hAB
    refine ⟨σ, ?_⟩
    rw [union_eq_right.mpr hσ]
    exact le_max_right _ _
  · have hBA : B.card ≤ A.card := le_of_not_ge hAB
    obtain ⟨τ, hτ⟩ := hle B A hBA
    refine ⟨τ.symm, ?_⟩
    have hsub : A.image τ.symm ∪ B ⊆ A.image τ.symm := by
      intro x hx
      rcases mem_union.mp hx with hxA | hxB
      · exact hxA
      · exact mem_image.mpr ⟨τ x, hτ (mem_image_of_mem τ hxB), τ.symm_apply_apply x⟩
    calc (A.image τ.symm ∪ B).card
        ≤ (A.image τ.symm).card := card_le_card hsub
      _ = A.card := card_image_of_injective A τ.symm.injective
      _ ≤ max A.card B.card := le_max_left _ _

end OMA_opg_acyclic_edge_coloring_R2_H2_R1_H1

open SimpleGraph Finset OMA_opg_acyclic_edge_coloring_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H2_R1.H1 := by
  classical
  intro V _ G _ _ _ _
  dsimp only
  intro S hS _ e he hnocyc ⟨c, hc⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeFinset.mp (hS he)
    let H : SimpleGraph V :=
      { Adj := fun x y => s(x, y) ∈ S.erase s(a, b)
        symm := ⟨fun x y h => by simpa [Sym2.eq_swap] using h⟩
        loopless := ⟨fun x h =>
          G.loopless.irrefl x (G.mem_edgeFinset.mp (hS (mem_of_mem_erase h)))⟩ }
    have hH_le : ∀ {x y : V}, H.Adj x y → G.Adj x y := fun h =>
      G.mem_edgeFinset.mp (hS (mem_of_mem_erase h))
    let fHG : H →g G := ⟨id, fun h => hH_le h⟩
    have hnot_reach : ¬ H.Reachable a b := by
      intro hreach
      obtain ⟨w⟩ := hreach
      let q := w.toPath
      let pG : G.Walk b a := q.1.reverse.map fHG
      have hpG_path : pG.IsPath := by
        refine Walk.IsPath.mk' ?_
        have hnodup : q.1.reverse.support.Nodup := by
          rw [Walk.support_reverse]
          exact List.nodup_reverse.mpr q.2.support_nodup
        simpa [pG, fHG] using hnodup
      have hpG_edges : ∀ t ∈ pG.edges, t ∈ S.erase s(a, b) := by
        intro t ht
        have hmap : pG.edges = q.1.reverse.edges := by
          simp [pG, fHG, Walk.edges_map]
        rw [hmap, Walk.edges_reverse, List.mem_reverse] at ht
        induction t using Sym2.ind with
        | _ u v =>
          exact q.1.adj_of_mem_edges ht
      have he_not_in : s(a, b) ∉ pG.edges := fun hm =>
        (mem_erase.mp (hpG_edges _ hm)).1 rfl
      let cyc : G.Walk a a := Walk.cons hab pG
      have hcyc : cyc.IsCycle :=
        ⟨⟨⟨by dsimp [cyc]; exact List.nodup_cons.mpr ⟨he_not_in, hpG_path.isTrail.edges_nodup⟩⟩,
          by simp [cyc]⟩,
         by simpa [cyc, Walk.support_cons] using hpG_path.support_nodup⟩
      have hcyc_sub : cyc.edges.toFinset ⊆ S := by
        intro t ht
        rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact he
        · exact mem_of_mem_erase (hpG_edges t ht)
      have he_mem : s(a, b) ∈ cyc.edges.toFinset := by
        rw [List.mem_toFinset, Walk.edges_cons]
        exact List.mem_cons_self
      exact hnocyc ⟨a, cyc, hcyc, hcyc_sub, he_mem⟩
    -- Incident color sets at endpoints a and b in S.erase s(a, b)
    let Na := (G.neighborFinset a).filter (fun w => s(a, w) ∈ S.erase s(a, b))
    let Nb := (G.neighborFinset b).filter (fun w => s(b, w) ∈ S.erase s(a, b))
    let Au := Na.image (fun w => c s(a, w))
    let Av := Nb.image (fun w => c s(b, w))
    have hAu_card : Au.card ≤ G.maxDegree := by
      have hsub : Na ⊆ (G.neighborFinset a).erase b := by
        intro w hw
        obtain ⟨hwN, hwS⟩ := mem_filter.mp hw
        refine mem_erase.mpr ⟨?_, hwN⟩
        rintro rfl
        exact (mem_erase.mp hwS).1 rfl
      calc Au.card ≤ Na.card := card_image_le
        _ ≤ ((G.neighborFinset a).erase b).card := card_le_card hsub
        _ ≤ (G.neighborFinset a).card := card_erase_le
        _ = G.degree a := G.card_neighborFinset_eq_degree a
        _ ≤ G.maxDegree := G.degree_le_maxDegree a
    have hAv_card : Av.card ≤ G.maxDegree := by
      have hsub : Nb ⊆ (G.neighborFinset b).erase a := by
        intro w hw
        obtain ⟨hwN, hwS⟩ := mem_filter.mp hw
        refine mem_erase.mpr ⟨?_, hwN⟩
        rintro rfl
        rw [Sym2.eq_swap] at hwS
        exact (mem_erase.mp hwS).1 rfl
      calc Av.card ≤ Nb.card := card_image_le
        _ ≤ ((G.neighborFinset b).erase a).card := card_le_card hsub
        _ ≤ (G.neighborFinset b).card := card_erase_le
        _ = G.degree b := G.card_neighborFinset_eq_degree b
        _ ≤ G.maxDegree := G.degree_le_maxDegree b
    obtain ⟨σ, hσ_card⟩ := exists_perm_image_union_card_le Au Av
    let c' : Sym2 V → Fin (G.maxDegree + 2) :=
      fun t => if ∃ x ∈ t, H.Reachable a x then σ (c t) else c t
    have hc'_in : ∀ {x y : V}, s(x, y) ∈ S.erase s(a, b) → H.Reachable a x →
        c' s(x, y) = σ (c s(x, y)) := fun {x y} _ hx =>
      if_pos ⟨x, Sym2.mem_mk_left x y, hx⟩
    have hc'_out : ∀ {x y : V}, s(x, y) ∈ S.erase s(a, b) → ¬ H.Reachable a x →
        c' s(x, y) = c s(x, y) := by
      intro x y hxy hnx
      refine if_neg ?_
      rintro ⟨z, hz, hrz⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hnx hrz
      · exact hnx (hrz.trans (Reachable.symm (Adj.reachable hxy)))
    refine ⟨c', Au.image σ ∪ Av, ⟨?_, ?_⟩, ?_, ?_⟩
    · -- proper (S.erase s(a, b)) c'
      intro u v w huv huw hvw h1 h2
      by_cases hu : H.Reachable a u
      · rw [hc'_in h1 hu, hc'_in h2 hu]
        exact fun h => hc.1 u v w huv huw hvw h1 h2 (σ.injective h)
      · rw [hc'_out h1 hu, hc'_out h2 hu]
        exact hc.1 u v w huv huw hvw h1 h2
    · -- cycles in S.erase s(a, b) keep >= 3 colors
      intro x p hcyc hsub
      have hedge_reach : ∀ {u v : V} (w : G.Walk u v),
          w.edges.toFinset ⊆ S.erase s(a, b) →
          ∀ t ∈ w.edges.toFinset, ∀ z ∈ t, H.Reachable u z := by
        intro u v w
        induction w with
        | nil =>
          intro _ t ht
          simp at ht
        | @cons u₁ u₂ v h12 w' ih =>
          intro hsub' t ht z hz
          have h12H : H.Adj u₁ u₂ :=
            hsub' (List.mem_toFinset.mpr (by rw [Walk.edges_cons]; exact List.mem_cons_self))
          have hsub_tail : w'.edges.toFinset ⊆ S.erase s(a, b) := fun e' he' =>
            hsub' (List.mem_toFinset.mpr (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (List.mem_toFinset.mp he')))
          rw [List.mem_toFinset, Walk.edges_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Reachable.refl _
            · exact Adj.reachable h12H
          · exact (Adj.reachable h12H).trans (ih hsub_tail t (List.mem_toFinset.mpr ht') z hz)
      by_cases hx : H.Reachable a x
      · have heq : p.edges.toFinset.image c' = (p.edges.toFinset.image c).image σ := by
          rw [image_image]
          refine image_congr fun t ht => ?_
          induction t using Sym2.ind with
          | _ u v =>
            have hru : H.Reachable a u := hx.trans (hedge_reach p hsub s(u, v) ht u (Sym2.mem_mk_left u v))
            exact hc'_in (hsub ht) hru
        rw [heq, card_image_of_injective _ σ.injective]
        exact hc.2 x p hcyc hsub
      · have heq : p.edges.toFinset.image c' = p.edges.toFinset.image c := by
          refine image_congr fun t ht => ?_
          induction t using Sym2.ind with
          | _ u v =>
            have hnru : ¬ H.Reachable a u := fun hru =>
              hx (hru.trans (hedge_reach p hsub s(u, v) ht u (Sym2.mem_mk_left u v)).symm)
            exact hc'_out (hsub ht) hnru
        rw [heq]
        exact hc.2 x p hcyc hsub
    · -- incident edges to s(a, b) have color in Au.image σ ∪ Av
      intro u v w huv huw hvw heq hmem
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hc'_in hmem (Reachable.refl _)]
        exact mem_union_left _ (mem_image_of_mem σ (mem_image_of_mem _ (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hmem⟩)))
      · rw [hc'_out hmem hnot_reach]
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hmem⟩))
    · -- card bound
      have hmax : max Au.card Av.card ≤ G.maxDegree := max_le hAu_card hAv_card
      omega
