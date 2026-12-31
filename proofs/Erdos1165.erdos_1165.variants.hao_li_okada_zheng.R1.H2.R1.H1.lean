import OMAReductions.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1

/-! Two horizontal dominoes force three columns. Two vertical dominoes leave at most two. -/
theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1.H1 := by
  intro S h
  by_contra! hn
  have key (P : ℤ → Prop) (c r n y : ℤ) (h0 : P n) (h1 : P y)
      (hy : (y = n + 1 ∨ y = n - 1) ∧ (c + min n y) % 2 = r) :
      ∃ m, P m ∧ P (m + 1) ∧ (c + m) % 2 = r := by
    refine ⟨min n y, ?_, ?_, hy.2⟩ <;> rcases hy.1 with rfl | rfl <;> simpa
  obtain ⟨⟨a,p⟩, ha, hp⟩ := not_forall₂.mp (hn 2)
  obtain ⟨b, ha, hb, he⟩ := key (fun m => (a,m) ∈ S) a 0 p _ ha (not_not.mp hp) (by split <;> omega)
  obtain ⟨⟨c,q⟩, hc, hq⟩ := not_forall₂.mp (hn 3)
  obtain ⟨d, hc, hd, ho⟩ := key (fun m => (c,m) ∈ S) c 1 q _ hc (not_not.mp hq) (by split <;> omega)
  obtain ⟨⟨s,v⟩, hu, hs⟩ := not_forall₂.mp (hn 4)
  obtain ⟨u, hu, hv, eu⟩ := key (fun m => (m,v) ∈ S) 0 0 s _ hu (not_not.mp hs) (by split <;> omega)
  obtain ⟨⟨t,z⟩, hw, ht⟩ := not_forall₂.mp (hn 5)
  obtain ⟨w, hw, hz, ew⟩ := key (fun m => (m,z) ∈ S) 0 1 t _ hw (not_not.mp ht) (by split <;> omega)
  have := (Set.finite_of_encard_eq_coe h).to_subtype
  let T := S \ {(a,b+1), (c,d+1)}
  have count : T.ncard = 2 := by
    rw [Set.ncard_sdiff (Set.pair_subset hb hd), Set.ncard_pair (by simp; omega), Set.ncard_def, h]
    rfl
  have col (x y : ℤ) (hy : (x,y) ∈ S) : x ∈ Prod.fst '' T := by
    simp [T]; grind +splitImp
  refine ((Set.ncard_image_le (f := Prod.fst)).trans_eq count).not_gt ((Set.two_lt_ncard).mpr ?_)
  rcases lt_or_ge u w with hl | hl
  · exact ⟨_, col _ _ hu, _, col _ _ hw, _, col _ _ hz, by omega, by omega, by omega⟩
  exact ⟨_, col _ _ hw, _, col _ _ hu, _, col _ _ hv, by omega, by omega, by omega⟩
