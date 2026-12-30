import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1

-- Step Erdos64.erdos_64.R3.H2.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R3.H2.R3.H1.R1.H2.R1
-- Credit: @chaplinkyle

open SimpleGraph Finset

namespace Erdos64R3H2R3H1R1H2R1H1

private lemma cycle4_of_quad {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  refine ⟨2, a, w, le_rfl, ?_, rfl⟩
  have h1 : a ≠ b := G.ne_of_adj hab
  have h2 : b ≠ c := G.ne_of_adj hbc
  have h3 : c ≠ d := G.ne_of_adj hcd
  have h4 : d ≠ a := G.ne_of_adj hda
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [w, Walk.edges, h1, h1.symm, h2, h3, h4, h4.symm, hac, hac.symm, hbd]
  · simp [w]
  · simp [w, h1.symm, h2, h3, h4, hac.symm, hbd]

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  by_cases h : p x <;> simp [h]

private lemma exists_mem_sdiff_of_le_one {α : Type*} [DecidableEq α]
    {A B : Finset α} (hA : 2 ≤ A.card) (hI : (A ∩ B).card ≤ 1) :
    ∃ x, x ∈ A ∧ x ∉ B := by
  have h3 := Finset.card_sdiff_add_card_inter A B
  have hpos : 0 < (A \ B).card := by omega
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  exact ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩

private lemma card_le_of_unique_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Finset V}
    (hex : ∀ u ∈ A, ∃ w ∈ B, G.Adj u w)
    (huniq : ∀ u₁ ∈ A, ∀ u₂ ∈ A, ∀ w ∈ B, G.Adj u₁ w → G.Adj u₂ w → u₁ = u₂) :
    A.card ≤ B.card := by
  classical
  let f : V → V := fun u =>
    if h : u ∈ A then Classical.choose (hex u h) else u
  have hmaps : Set.MapsTo f (A : Set V) (B : Set V) := by
    intro u hu
    have hu' : u ∈ A := Finset.mem_coe.mp hu
    simp only [Finset.mem_coe, f, dif_pos hu']
    exact (Classical.choose_spec (hex u hu')).1
  have hinj : Set.InjOn f (A : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ A := Finset.mem_coe.mp hu₁
    have hu₂' : u₂ ∈ A := Finset.mem_coe.mp hu₂
    simp only [f, dif_pos hu₁', dif_pos hu₂'] at heq
    have h₁ := Classical.choose_spec (hex u₁ hu₁')
    have h₂ := Classical.choose_spec (hex u₂ hu₂')
    rw [heq] at h₁
    exact huniq u₁ hu₁' u₂ hu₂' _ h₂.1 h₁.2 h₂.2
  exact Finset.card_le_card_of_injOn f hmaps hinj

private lemma card_SF_ge_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    {a b z : V} {S : Set V} [DecidablePred (· ∈ S)]
    (hab : G.Adj a b) (hda : 3 < G.degree a)
    (haS : a ∈ S) (haz : a ≠ z)
    (hcut : ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    6 ≤ (univ.filter (fun v => v ∈ S)).card := by
  have hab_ne : a ≠ b := G.ne_of_adj hab
  set SF : Finset V := univ.filter (fun v => v ∈ S)
  set Na : Finset V := (G.neighborFinset a).erase b
  have hb_mem_a : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
  have hNa_card : 3 ≤ Na.card := by
    have h1 : Na.card = G.degree a - 1 := by
      rw [Finset.card_erase_of_mem hb_mem_a, G.card_neighborFinset_eq_degree]
    omega
  have hNa_sub : Na ⊆ SF := by
    intro u hu
    simp only [SF, mem_filter, mem_univ, true_and]
    by_contra huS
    have hu_ne_b : u ≠ b := (mem_erase.mp hu).1
    have hau : G.Adj a u := (G.mem_neighborFinset a u).mp (mem_erase.mp hu).2
    have hsym := hcut a haS haz u huS hau
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hu_ne_b rfl
    · exact hab_ne rfl
  have ha_not_Na : a ∉ Na := fun h =>
    G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_erase.mp h).2)
  have ha_SF : a ∈ SF := by simp [SF, haS]
  set Na' : Finset V := Na.erase z
  have hNa'_card : 2 ≤ Na'.card := by
    by_cases hzNa : z ∈ Na
    · have h1 : Na'.card = Na.card - 1 := Finset.card_erase_of_mem hzNa; omega
    · have h1 : Na' = Na := Finset.erase_eq_of_notMem hzNa; rw [h1]; omega
  set Ra : Finset V := (SF.erase a) \ Na
  have hSF_lb : 1 + Na.card + Ra.card ≤ SF.card := by
    have hNa_sub' : Na ⊆ SF.erase a := fun u hu =>
      mem_erase.mpr ⟨fun h => ha_not_Na (h ▸ hu), hNa_sub hu⟩
    have h1 : Ra.card + Na.card = (SF.erase a).card :=
      Finset.card_sdiff_add_card_eq_card hNa_sub'
    have h2 : (SF.erase a).card = SF.card - 1 := Finset.card_erase_of_mem ha_SF
    omega
  have hRa_lb : Na'.card ≤ Ra.card := by
    apply card_le_of_unique_neighbor (G := G)
    · intro u hu
      have huz : u ≠ z := (mem_erase.mp hu).1
      have huNa : u ∈ Na := (mem_erase.mp hu).2
      have hub : u ≠ b := (mem_erase.mp huNa).1
      have hau : G.Adj a u := (G.mem_neighborFinset a u).mp (mem_erase.mp huNa).2
      have hua : u ≠ a := (G.ne_of_adj hau).symm
      have huS : u ∈ S := (mem_filter.mp (hNa_sub huNa)).2
      have hsub_S : G.neighborFinset u ⊆ SF := by
        intro w hw
        simp only [SF, mem_filter, mem_univ, true_and]
        by_contra hwS
        have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hsym := hcut u huS huz w hwS huw
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hua rfl
        · exact hub rfl
      have hle1 : ((G.neighborFinset u) ∩ Na).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro w₁ hw₁ w₂ hw₂
        by_contra hne
        have huw₁ : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp (mem_inter.mp hw₁).1
        have huw₂ : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp (mem_inter.mp hw₂).1
        have haw₁ : G.Adj a w₁ := (G.mem_neighborFinset a w₁).mp (mem_erase.mp (mem_inter.mp hw₁).2).2
        have haw₂ : G.Adj a w₂ := (G.mem_neighborFinset a w₂).mp (mem_erase.mp (mem_inter.mp hw₂).2).2
        exact hno4 a w₁ u w₂ hua.symm hne haw₁ huw₁.symm huw₂ haw₂.symm
      have hA : 2 ≤ ((G.neighborFinset u).erase a).card := by
        have ha_mem_u : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hau.symm
        rw [Finset.card_erase_of_mem ha_mem_u, G.card_neighborFinset_eq_degree]
        have := hdeg u; omega
      have hI : (((G.neighborFinset u).erase a) ∩ Na).card ≤ 1 :=
        le_trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset a _))) hle1
      rcases exists_mem_sdiff_of_le_one hA hI with ⟨w, hw_era, hw_not_Na⟩
      have hwa : w ≠ a := (mem_erase.mp hw_era).1
      have hw_nb : w ∈ G.neighborFinset u := (mem_erase.mp hw_era).2
      refine ⟨w, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwa, hsub_S hw_nb⟩, hw_not_Na⟩,
        (G.mem_neighborFinset u w).mp hw_nb⟩
    · intro u₁ hu₁ u₂ hu₂ w hw hu₁w hu₂w
      by_contra hne
      have haw₁ : G.Adj a u₁ := (G.mem_neighborFinset a u₁).mp (mem_erase.mp (mem_erase.mp hu₁).2).2
      have haw₂ : G.Adj a u₂ := (G.mem_neighborFinset a u₂).mp (mem_erase.mp (mem_erase.mp hu₂).2).2
      have hwa : w ≠ a := (mem_erase.mp (mem_sdiff.mp hw).1).1
      exact hno4 a u₁ w u₂ hwa.symm hne haw₁ hu₁w hu₂w.symm haw₂.symm
  omega

private lemma card_SC_ge_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    {a b z : V} {S : Set V} [DecidablePred (· ∈ S)]
    (hab : G.Adj a b) (hdb : 3 < G.degree b)
    (hzS : z ∈ S) (haS : a ∈ S) (hbS : b ∉ S)
    (hcut : ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    5 ≤ (univ.filter (fun v => v ∉ S)).card := by
  set SC : Finset V := univ.filter (fun v => v ∉ S)
  set Nb' : Finset V := ((G.neighborFinset b).erase a).erase z
  have ha_mem_b : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
  have hNb'_card : 2 ≤ Nb'.card := by
    have h1 : ((G.neighborFinset b).erase a).card = G.degree b - 1 := by
      rw [Finset.card_erase_of_mem ha_mem_b, G.card_neighborFinset_eq_degree]
    by_cases hz : z ∈ (G.neighborFinset b).erase a
    · have h2 : Nb'.card = ((G.neighborFinset b).erase a).card - 1 := Finset.card_erase_of_mem hz; omega
    · have h2 : Nb' = (G.neighborFinset b).erase a := Finset.erase_eq_of_notMem hz; rw [h2]; omega
  have hNb'_sub : Nb' ⊆ SC := by
    intro w hw
    simp only [SC, mem_filter, mem_univ, true_and]
    intro hwS
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hwa : w ≠ a := (mem_erase.mp (mem_erase.mp hw).2).1
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_erase.mp (mem_erase.mp hw).2).2
    have hsym := hcut w hwS hwz b hbS hbw.symm
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hwa rfl
    · exact hbS hwS
  have hb_not_Nb' : b ∉ Nb' := fun h =>
    G.loopless.irrefl b ((G.mem_neighborFinset b b).mp (mem_erase.mp (mem_erase.mp h).2).2)
  have hb_SC : b ∈ SC := by simp [SC, hbS]
  set Rb : Finset V := (SC.erase b) \ Nb'
  have hSC_lb : 1 + Nb'.card + Rb.card ≤ SC.card := by
    have hsub' : Nb' ⊆ SC.erase b := fun w hw =>
      mem_erase.mpr ⟨fun h => hb_not_Nb' (h ▸ hw), hNb'_sub hw⟩
    have h1 : Rb.card + Nb'.card = (SC.erase b).card :=
      Finset.card_sdiff_add_card_eq_card hsub'
    have h2 : (SC.erase b).card = SC.card - 1 := Finset.card_erase_of_mem hb_SC
    omega
  have hnb_SCz : ∀ w ∈ Nb', G.neighborFinset w ⊆ insert z SC := by
    intro w hw x hx
    by_cases hxz : x = z
    · exact mem_insert.mpr (Or.inl hxz)
    · apply mem_insert.mpr; right
      simp only [SC, mem_filter, mem_univ, true_and]
      intro hxS
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      have hwS : w ∉ S := (mem_filter.mp (hNb'_sub hw)).2
      have hwb : w ≠ b := fun h => hb_not_Nb' (h ▸ hw)
      have hsym := hcut x hxS hxz w hwS hwx.symm
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hwb rfl
      · exact hwS haS
  have hRb_lb : 2 ≤ Rb.card := by
    by_cases hbz : G.Adj b z
    · have hle_rb : Nb'.card ≤ Rb.card := by
        apply card_le_of_unique_neighbor (G := G)
        · intro w hw
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_erase.mp (mem_erase.mp hw).2).2
          have hwb : w ≠ b := (G.ne_of_adj hbw).symm
          have hle1 : ((G.neighborFinset w) ∩ insert z Nb').card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro y₁ hy₁ y₂ hy₂
            by_contra hne
            have hwy₁ : G.Adj w y₁ := (G.mem_neighborFinset w y₁).mp (mem_inter.mp hy₁).1
            have hwy₂ : G.Adj w y₂ := (G.mem_neighborFinset w y₂).mp (mem_inter.mp hy₂).1
            have hby₁ : G.Adj b y₁ := by
              rcases mem_insert.mp (mem_inter.mp hy₁).2 with rfl | h
              · exact hbz
              · exact (G.mem_neighborFinset b y₁).mp (mem_erase.mp (mem_erase.mp h).2).2
            have hby₂ : G.Adj b y₂ := by
              rcases mem_insert.mp (mem_inter.mp hy₂).2 with rfl | h
              · exact hbz
              · exact (G.mem_neighborFinset b y₂).mp (mem_erase.mp (mem_erase.mp h).2).2
            exact hno4 b y₁ w y₂ hwb.symm hne hby₁ hwy₁.symm hwy₂ hby₂.symm
          have hA : 2 ≤ ((G.neighborFinset w).erase b).card := by
            have hb_mem_w : b ∈ G.neighborFinset w := (G.mem_neighborFinset w b).mpr hbw.symm
            rw [Finset.card_erase_of_mem hb_mem_w, G.card_neighborFinset_eq_degree]
            have := hdeg w; omega
          have hI : (((G.neighborFinset w).erase b) ∩ insert z Nb').card ≤ 1 :=
            le_trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset b _))) hle1
          rcases exists_mem_sdiff_of_le_one hA hI with ⟨y, hy_era, hy_not_in⟩
          have hyb : y ≠ b := (mem_erase.mp hy_era).1
          have hy_nb : y ∈ G.neighborFinset w := (mem_erase.mp hy_era).2
          have hyz : y ≠ z := fun h => hy_not_in (mem_insert.mpr (Or.inl h))
          have hy_not_Nb' : y ∉ Nb' := fun h => hy_not_in (mem_insert.mpr (Or.inr h))
          have hy_SC : y ∈ SC := by
            rcases mem_insert.mp (hnb_SCz w hw hy_nb) with h | h
            · exact absurd h hyz
            · exact h
          refine ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyb, hy_SC⟩, hy_not_Nb'⟩,
            (G.mem_neighborFinset w y).mp hy_nb⟩
        · intro w₁ hw₁ w₂ hw₂ y hy hw₁y hw₂y
          by_contra hne
          have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (mem_erase.mp (mem_erase.mp hw₁).2).2
          have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (mem_erase.mp (mem_erase.mp hw₂).2).2
          have hyb : y ≠ b := (mem_erase.mp (mem_sdiff.mp hy).1).1
          exact hno4 b w₁ y w₂ hyb.symm hne hbw₁ hw₁y hw₂y.symm hbw₂.symm
      omega
    · have hNb'_3 : 3 ≤ Nb'.card := by
        have h1 : ((G.neighborFinset b).erase a).card = G.degree b - 1 := by
          rw [Finset.card_erase_of_mem ha_mem_b, G.card_neighborFinset_eq_degree]
        have hz_not : z ∉ (G.neighborFinset b).erase a := fun h =>
          hbz ((G.mem_neighborFinset b z).mp (mem_erase.mp h).2)
        have h2 : Nb' = (G.neighborFinset b).erase a := Finset.erase_eq_of_notMem hz_not
        rw [h2]; omega
      set NbGood : Finset V := Nb'.filter (fun w => ¬ G.Adj w z)
      have hNbBad_le1 : (Nb'.filter (fun w => G.Adj w z)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro w₁ hw₁ w₂ hw₂
        by_contra hne
        have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hw₁).1).2).2
        have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hw₂).1).2).2
        have hw₁z : G.Adj w₁ z := (mem_filter.mp hw₁).2
        have hw₂z : G.Adj w₂ z := (mem_filter.mp hw₂).2
        have hbz_ne : b ≠ z := fun h => hbS (h ▸ hzS)
        exact hno4 b w₁ z w₂ hbz_ne hne hbw₁ hw₁z hw₂z.symm hbw₂.symm
      have hGood_card : 2 ≤ NbGood.card := by
        have h : (Nb'.filter (fun w => G.Adj w z)).card + NbGood.card = Nb'.card :=
          card_filter_split Nb' (fun w => G.Adj w z)
        omega
      have hle_rb : NbGood.card ≤ Rb.card := by
        apply card_le_of_unique_neighbor (G := G)
        · intro w hw
          have hwNb' : w ∈ Nb' := (mem_filter.mp hw).1
          have hnwz : ¬ G.Adj w z := (mem_filter.mp hw).2
          have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (mem_erase.mp (mem_erase.mp hwNb').2).2
          have hwb : w ≠ b := (G.ne_of_adj hbw).symm
          have hle1 : ((G.neighborFinset w) ∩ Nb').card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro y₁ hy₁ y₂ hy₂
            by_contra hne
            have hwy₁ : G.Adj w y₁ := (G.mem_neighborFinset w y₁).mp (mem_inter.mp hy₁).1
            have hwy₂ : G.Adj w y₂ := (G.mem_neighborFinset w y₂).mp (mem_inter.mp hy₂).1
            have hby₁ : G.Adj b y₁ := (G.mem_neighborFinset b y₁).mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy₁).2).2).2
            have hby₂ : G.Adj b y₂ := (G.mem_neighborFinset b y₂).mp (mem_erase.mp (mem_erase.mp (mem_inter.mp hy₂).2).2).2
            exact hno4 b y₁ w y₂ hwb.symm hne hby₁ hwy₁.symm hwy₂ hby₂.symm
          have hA : 2 ≤ ((G.neighborFinset w).erase b).card := by
            have hb_mem_w : b ∈ G.neighborFinset w := (G.mem_neighborFinset w b).mpr hbw.symm
            rw [Finset.card_erase_of_mem hb_mem_w, G.card_neighborFinset_eq_degree]
            have := hdeg w; omega
          have hI : (((G.neighborFinset w).erase b) ∩ Nb').card ≤ 1 :=
            le_trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset b _))) hle1
          rcases exists_mem_sdiff_of_le_one hA hI with ⟨y, hy_era, hy_not_Nb'⟩
          have hyb : y ≠ b := (mem_erase.mp hy_era).1
          have hy_nb : y ∈ G.neighborFinset w := (mem_erase.mp hy_era).2
          have hy_SC : y ∈ SC := by
            rcases mem_insert.mp (hnb_SCz w hwNb' hy_nb) with h | h
            · exact absurd (h ▸ (G.mem_neighborFinset w y).mp hy_nb) hnwz
            · exact h
          refine ⟨y, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyb, hy_SC⟩, hy_not_Nb'⟩,
            (G.mem_neighborFinset w y).mp hy_nb⟩
        · intro w₁ hw₁ w₂ hw₂ y hy hw₁y hw₂y
          by_contra hne
          have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hw₁).1).2).2
          have hbw₂ : G.Adj b w₂ := (G.mem_neighborFinset b w₂).mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hw₂).1).2).2
          have hyb : y ≠ b := (mem_erase.mp (mem_sdiff.mp hy).1).1
          exact hno4 b w₁ y w₂ hyb.symm hne hbw₁ hw₁y hw₂y.symm hbw₂.symm
      omega
  omega

private lemma impossible_of_sep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hle : Fintype.card V ≤ 10)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hno4 : ∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a)
    {a b z : V} {S : Set V}
    (hab : G.Adj a b) (hda : 3 < G.degree a) (hdb : 3 < G.degree b)
    (hzS : z ∈ S) (haS : a ∈ S) (haz : a ≠ z) (hbS : b ∉ S)
    (hcut : ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) :
    False := by
  classical
  have h1 := card_SF_ge_six hdeg hno4 hab hda haS haz hcut
  have h2 := card_SC_ge_five hdeg hno4 hab hdb hzS haS hbS hcut
  have h3 : (univ.filter (fun v => v ∈ S)).card + (univ.filter (fun v => v ∉ S)).card = Fintype.card V := by
    simpa using card_filter_split (univ : Finset V) (fun v => v ∈ S)
  omega

end Erdos64R3H2R3H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H2_R1.H1 := by
  intro V G _ _ hle hmin _ hab _ hsep
  classical
  by_cases hc4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · rcases hc4 with ⟨a, b, c, d, hac, hbd, h1, h2, h3, h4⟩
    exact Erdos64R3H2R3H1R1H2R1H1.cycle4_of_quad hac hbd h1 h2 h3 h4
  · push Not at hc4
    have hdeg : ∀ v, 3 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
    rcases hab with ⟨a, b, hab_adj, hda, hdb⟩
    rcases hsep a b hab_adj hda hdb with ⟨z, S, hzS, hside, hcut⟩
    exfalso
    rcases hside with ⟨haS, haz, hbS⟩ | ⟨hbS, hbz, haS⟩
    · exact Erdos64R3H2R3H1R1H2R1H1.impossible_of_sep hle hdeg hc4 hab_adj hda hdb hzS haS haz hbS hcut
    · have hcut' : ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(b, a) := by
        intro x hx hxz y hy hxy
        rw [Sym2.eq_swap (a := b) (b := a)]
        exact hcut x hx hxz y hy hxy
      exact Erdos64R3H2R3H1R1H2R1H1.impossible_of_sep hle hdeg hc4 hab_adj.symm hdb hda hzS hbS hbz haS hcut'
