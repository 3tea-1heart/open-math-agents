import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

-- Credit: ThatServerGuy (the endpoint-choice argument in reduction #392415).

open Finset SimpleGraph

private theorem outside_maximal_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} (h : G.IsBigMaximalClique ({a, b} : Finset V))
    (hv : v ∉ ({a, b} : Finset V)) (ha : G.Adj v a) (hb : G.Adj v b) : False := by
  have hc : G.IsClique (↑(insert v ({a, b} : Finset V)) : Set V) := by
    rw [Finset.coe_insert, G.isClique_insert_of_notMem (by simpa using hv)]
    refine ⟨h.1.1, ?_⟩
    intro x hx
    have hx' : x = a ∨ x = b := by simpa using hx
    rcases hx' with rfl | rfl
    · exact ha
    · exact hb
  exact hv (h.1.2 hc (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  classical
  unfold OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2
  intro n k G M cover maximal U size _
  dsimp only
  intro A f good extra
  obtain ⟨hAU, hinj, hdisj, hpairs, hinside⟩ := good
  let W := U ∪ A.image f
  let C := U \ A
  let T := fun X : Finset (Fin n) => (U \ X) ∪ X.image f
  let B := fun v => A.filter (G.Adj v)
  let D := fun v => A.filter fun i => G.Adj v (f i)
  let L := fun v => A \ (B v ∪ D v)
  let F := fun v => (L v).powerset.image fun Y => B v ∪ Y
  have imageOutside : ∀ i ∈ A, f i ∉ U := by
    intro i hi hui
    exact (Finset.disjoint_left.mp hdisj) (Finset.mem_image_of_mem f hi) hui
  have support : ∀ {X}, X ⊆ A → T X ⊆ W := by
    intro X hX x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1
    · exact Finset.mem_union_right _ (Finset.image_subset_image hX hx)
  have transversalSize : ∀ {X}, X ⊆ A → (T X).card = U.card := by
    intro X hX
    have hd : Disjoint (U \ X) (X.image f) := by
      exact hdisj.symm.mono Finset.sdiff_subset (Finset.image_subset_image hX)
    change ((U \ X) ∪ X.image f).card = U.card
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_iff.mpr (hinj.mono hX)]
    exact Finset.card_sdiff_add_card_eq_card (hX.trans hAU)
  -- 各対から片方だけを選ぶため、選択集合にはクリーク族の元が含まれない。
  have avoidsFamily : ∀ {X}, X ⊆ A → ∀ t ∈ M, ¬ t ⊆ T X := by
    intro X hX t ht htT
    obtain ⟨i, hi, rfl⟩ := hinside t ht (htT.trans (support hX))
    have hiT : i ∈ T X := htT (by simp)
    have hfiT : f i ∈ T X := htT (by simp)
    have hnX : i ∉ X := by
      rcases Finset.mem_union.mp hiT with h | h
      · exact (Finset.mem_sdiff.mp h).2
      · obtain ⟨a, ha, eh⟩ := Finset.mem_image.mp h
        exact False.elim (imageOutside a (hX ha) (eh.symm ▸ hAU hi))
    rcases Finset.mem_union.mp hfiT with h | h
    · exact imageOutside i hi (Finset.mem_sdiff.mp h).1
    · obtain ⟨a, ha, hf⟩ := Finset.mem_image.mp h
      exact hnX ((hinj (hX ha) hi hf) ▸ ha)
  have keepsC : ∀ {X}, X ⊆ A → C ⊆ T X := by
    intro X hX x hx
    obtain ⟨hU, hA⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hU, fun hh => hA (hX hh)⟩)
  have choices : ∀ {v X}, X ∈ F v → X ⊆ A := by
    intro v X hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.mem_powerset.mp hY).trans Finset.sdiff_subset)
  have onlyC : ∀ {v X}, v ∉ W → X ∈ F v →
      ∀ x ∈ T X, G.Adj v x → x ∈ C := by
    intro v X hv hX x hx hadj
    have hXA := choices hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    have hYL : Y ⊆ L v := Finset.mem_powerset.mp hY
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hxU, hxX⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxU, fun hxA =>
        hxX (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hadj⟩))⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiD : i ∈ D v := Finset.mem_filter.mpr ⟨hXA hi, hadj⟩
      exfalso
      rcases Finset.mem_union.mp hi with hi | hi
      · have hiA := (Finset.mem_filter.mp hi).1
        apply outside_maximal_pair (maximal _ (hpairs i hiA)) _ (Finset.mem_filter.mp hi).2 hadj
        intro hvpair
        apply hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvpair
        rcases hvpair with rfl | rfl
        · exact Finset.mem_union_left _ (hAU hiA)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f hiA)
      · exact (Finset.mem_sdiff.mp (hYL hi)).2 (Finset.mem_union_right _ hiD)
  have takeClique : ∀ {v X}, v ∉ W → X ∈ F v →
      ∃ t ∈ M, v ∈ t ∧ t ⊆ insert v (T X) := by
    intro v X hv hX
    have hvT : v ∉ T X := fun h => hv (support (choices hX) h)
    have hs : (insert v (T X)).card = k := by
      rw [Finset.card_insert_of_notMem hvT, transversalSize (choices hX), size]
    obtain ⟨t, ht, htT⟩ := cover _ hs
    refine ⟨t, ht, ?_, htT⟩
    by_contra hv'
    apply avoidsFamily (choices hX) t ht
    intro x hx
    exact (Finset.mem_insert.mp (htT hx)).resolve_left (fun e => hv' (e ▸ hx))
  have anyChoice : ∀ v, B v ∈ F v := by
    intro v
    exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  change (∀ v ∉ W, (∃ j ∈ C, G.Adj v j) ∧ 2 ≤ (W.filter (G.Adj v)).card) ∧
    ∀ j ∈ C,
      let P := Wᶜ.filter fun v => C.filter (G.Adj v) = {j}
      (∀ v ∈ P, ({v,j} : Finset (Fin n)) ∈ M) ∧
      (∑ v ∈ P, 2 ^ (L v).card) ≤ 2 ^ A.card
  constructor
  · intro v hv
    obtain ⟨t, ht, hvt, htT⟩ := takeClique hv (anyChoice v)
    have hb := maximal t ht
    have ht2 := hb.2
    obtain ⟨x, hx, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp (by omega : 1 < t.card)).exists_ne v
    have ha : G.Adj v x := hb.1.1 hvt hx hne.symm
    have hxT := (Finset.mem_insert.mp (htT hx)).resolve_left hne
    have hxC := onlyC hv (anyChoice v) x hxT ha
    obtain ⟨z, hz, haz, hzx⟩ := extra v hv x hxC
    refine ⟨⟨x, hxC, ha⟩, ?_⟩
    have hsub : ({x, z} : Finset (Fin n)) ⊆ W.filter (G.Adj v) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨support (choices (anyChoice v)) hxT, ha⟩
      · exact Finset.mem_filter.mpr ⟨hz, haz⟩
    simpa [Finset.card_insert_of_notMem, hzx.symm] using Finset.card_le_card hsub
  · intro j hj
    let P := Wᶜ.filter fun v => C.filter (G.Adj v) = {j}
    change (∀ v ∈ P, ({v,j} : Finset (Fin n)) ∈ M) ∧
      (∑ v ∈ P, 2 ^ (L v).card) ≤ 2 ^ A.card
    have outside : ∀ {v}, v ∈ P → v ∉ W := fun h => by
      simpa using (Finset.mem_filter.mp h).1
    have adjJ : ∀ {v}, v ∈ P → G.Adj v j := by
      intro v hv
      have h := (Finset.mem_filter.mp hv).2
      exact (Finset.mem_filter.mp (show j ∈ C.filter (G.Adj v) by rw [h]; simp)).2
    have contact : ∀ {v X}, v ∈ P → X ∈ F v →
        ∀ x ∈ T X, G.Adj v x → x = j := by
      intro v X hv hX x hx h
      have hcx := Finset.mem_filter.mpr ⟨onlyC (outside hv) hX x hx h, h⟩
      rw [(Finset.mem_filter.mp hv).2] at hcx
      exact Finset.mem_singleton.mp hcx
    constructor
    · intro v hv
      obtain ⟨t, ht, hvt, htT⟩ := takeClique (outside hv) (anyChoice v)
      have hm := maximal t ht
      have hsub : t ⊆ ({v,j} : Finset (Fin n)) := by
        intro x hx
        rcases Finset.mem_insert.mp (htT hx) with rfl | hxT
        · simp
        · have hne : x ≠ v := fun e => outside hv (e ▸ support (choices (anyChoice v)) hxT)
          have he := contact hv (anyChoice v) x hxT (hm.1.1 hvt hx hne.symm)
          simp [he]
      have he : t = ({v,j} : Finset (Fin n)) :=
        Finset.eq_of_subset_of_card_le hsub ((Finset.card_insert_le v {j}).trans (by simpa using hm.2))
      exact he ▸ ht
    · have pairwise : (↑P : Set (Fin n)).PairwiseDisjoint F := by
        intro v hv w hw hvw
        apply Finset.disjoint_left.mpr
        intro X hvX hwX
        have hX := choices hvX
        have hjT : j ∈ T X := keepsC hX hj
        have hvT : v ∉ T X := fun h => outside hv (support hX h)
        have hwT : w ∉ T X := fun h => outside hw (support hX h)
        let S := insert v (insert w ((T X).erase j))
        have hS : S.card = k := by
          have hv' : v ∉ insert w ((T X).erase j) := by
            simp [hvw, Finset.mem_erase, hvT]
          have hw' : w ∉ (T X).erase j := fun hm => hwT (Finset.mem_erase.mp hm).2
          have hc := transversalSize hX
          have hpos := Finset.card_pos.mpr ⟨j, hjT⟩
          change (insert v (insert w ((T X).erase j))).card = k
          rw [Finset.card_insert_of_notMem hv', Finset.card_insert_of_notMem hw',
            Finset.card_erase_of_mem hjT]
          omega
        obtain ⟨t, ht, hts⟩ := cover S hS
        have hm := maximal t ht
        have hsplit : ∀ x ∈ t, x = v ∨ x = w ∨ x ∈ (T X).erase j := by
          intro x hx
          simpa [S] using hts hx
        have hext : v ∈ t ∨ w ∈ t := by
          by_contra hn
          apply avoidsFamily hX t ht
          intro x hx
          rcases hsplit x hx with rfl | rfl | he
          · exact (hn (Or.inl hx)).elim
          · exact (hn (Or.inr hx)).elim
          · exact (Finset.mem_erase.mp he).2
        have hsub : t ⊆ ({v,w} : Finset (Fin n)) := by
          intro x hx
          rcases hsplit x hx with rfl | rfl | he
          · simp
          · simp
          · obtain ⟨hnj, hxT⟩ := Finset.mem_erase.mp he
            rcases hext with hv' | hw'
            · have hne : v ≠ x := fun e => hvT (e.symm ▸ hxT)
              exact (hnj (contact hv hvX x hxT (hm.1.1 hv' hx hne))).elim
            · have hne : w ≠ x := fun e => hwT (e.symm ▸ hxT)
              exact (hnj (contact hw hwX x hxT (hm.1.1 hw' hx hne))).elim
        have he : t = ({v,w} : Finset (Fin n)) :=
          Finset.eq_of_subset_of_card_le hsub ((Finset.card_insert_le v {w}).trans (by simpa using hm.2))
        have hnj : j ∉ ({v,w} : Finset (Fin n)) := by
          simp [show j ≠ v from fun e => hvT (e ▸ hjT), show j ≠ w from fun e => hwT (e ▸ hjT)]
        exact outside_maximal_pair (he ▸ hm) hnj ((adjJ hv).symm) ((adjJ hw).symm)
      -- vごとの自由な選択を、許される選択全体の中で重複なく数える。
      have count : ∀ v, (F v).card = 2 ^ (L v).card := by
        intro v
        change ((L v).powerset.image fun Y => B v ∪ Y).card = 2 ^ (L v).card
        rw [← Finset.card_powerset, Finset.card_image_iff]
        intro Y hY Z hZ e
        have hdisjoint : ∀ Y ∈ (L v).powerset, ∀ i ∈ B v, i ∉ Y := by
          intro Y hY i hi hy
          exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hY) hy)).2
            (Finset.mem_union_left _ hi)
        ext i
        by_cases hi : i ∈ B v
        · simp [hdisjoint Y hY i hi, hdisjoint Z hZ i hi]
        · simpa [hi] using Finset.ext_iff.mp e i
      calc
        (∑ v ∈ P, 2 ^ (L v).card) = ∑ v ∈ P, (F v).card :=
          Finset.sum_congr rfl (fun v _ => (count v).symm)
        _ = (P.biUnion F).card := (Finset.card_biUnion pairwise).symm
        _ ≤ A.powerset.card := Finset.card_le_card fun X hX => by
          obtain ⟨v, _, hvX⟩ := Finset.mem_biUnion.mp hX
          exact Finset.mem_powerset.mpr (choices hvX)
        _ = 2 ^ A.card := Finset.card_powerset A
