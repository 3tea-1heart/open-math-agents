import OMAReductions.R_opg_5_flow_conjecture_R2_H2_R1_H3_R1

open OMA.S_opg_5_flow_conjecture

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R2_H2_R1_H3_R1.H1 := by
  intro V E _ _ _ tail head hcard _hbridge hloop hpar hdeg _hcut hgirth hno3
  exfalso
  by_cases hV : IsEmpty V
  · exact hno3 ⟨fun e => (hV.false (tail e)).elim, fun e₁ => (hV.false (tail e₁)).elim⟩
  obtain ⟨v₀⟩ := not_isEmpty_iff.mp hV
  let adj : V → V → Prop := fun x y =>
    ∃ e : E, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)
  have adj_symm : ∀ {x y : V}, adj x y → adj y x := by
    rintro x y ⟨e, h | h⟩
    · exact ⟨e, Or.inr h⟩
    · exact ⟨e, Or.inl h⟩
  have adj_ne : ∀ {x y : V}, adj x y → x ≠ y := by
    rintro x y ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hloop e
    · exact (hloop e).symm
  let inc : V → Finset E := fun x =>
    Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)
  let other : V → E → V := fun x e => if tail e = x then head e else tail e
  have hother_adj : ∀ {x : V} {e : E}, e ∈ inc x → adj x (other x e) := by
    intro x e he
    have hmem : tail e = x ∨ head e = x := (Finset.mem_filter.mp he).2
    by_cases ht : tail e = x
    · exact ⟨e, Or.inl ⟨ht, by simp only [other, ht, ↓reduceIte]⟩⟩
    · have hh : head e = x := hmem.resolve_left ht
      exact ⟨e, Or.inr ⟨by simp only [other, ht, ↓reduceIte], hh⟩⟩
  have hother_inj : ∀ x : V, Set.InjOn (other x) (inc x : Set E) := by
    intro x e₁ he₁ e₂ he₂ heq
    have h1 : tail e₁ = x ∨ head e₁ = x := (Finset.mem_filter.mp he₁).2
    have h2 : tail e₂ = x ∨ head e₂ = x := (Finset.mem_filter.mp he₂).2
    by_contra hne
    apply hpar e₁ e₂ hne
    by_cases ht1 : tail e₁ = x <;> by_cases ht2 : tail e₂ = x
    · simp only [other, ht1, ht2, ↓reduceIte] at heq
      exact Or.inl ⟨ht2.trans ht1.symm, heq.symm⟩
    · have hh2 : head e₂ = x := h2.resolve_left ht2
      simp only [other, ht1, ht2, ↓reduceIte] at heq
      exact Or.inr ⟨heq.symm, hh2.trans ht1.symm⟩
    · have hh1 : head e₁ = x := h1.resolve_left ht1
      simp only [other, ht1, ht2, ↓reduceIte] at heq
      exact Or.inr ⟨ht2.trans hh1.symm, heq.symm⟩
    · have hh1 : head e₁ = x := h1.resolve_left ht1
      have hh2 : head e₂ = x := h2.resolve_left ht2
      simp only [other, ht1, ht2, ↓reduceIte] at heq
      exact Or.inl ⟨heq.symm, hh2.trans hh1.symm⟩
  let N : V → Finset V := fun x => (inc x).image (other x)
  have hN_card : ∀ x : V, (N x).card = 3 := by
    intro x
    rw [Finset.card_image_of_injOn (hother_inj x)]
    exact hdeg x
  have hN_iff : ∀ {x y : V}, y ∈ N x ↔ adj x y := by
    intro x y
    constructor
    · intro hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact hother_adj he
    · rintro ⟨e, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ht⟩, ?_⟩
        simp only [other, ht, ↓reduceIte, hh]
      · refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hh⟩, ?_⟩
        have hne : tail e ≠ x := fun h => hloop e (h.trans hh.symm)
        dsimp only [other]; rw [if_neg hne, ht]
  have no3 : ∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c →
      adj a b → adj b c → adj c a → False := by
    intro a b c hab hac hbc h1 h2 h3
    apply hgirth 3 (Or.inl rfl)
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    · intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
  have no4 : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adj a b → adj b c → adj c d → adj d a → False := by
    intro a b c d hab hac had hbc hbd hcd h1 h2 h3 h4
    apply hgirth 4 (Or.inr (Or.inl rfl))
    refine ⟨![a, b, c, d], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    · intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  have no5 : ∀ {a b c d f : V},
      a ≠ b → a ≠ c → a ≠ d → a ≠ f → b ≠ c → b ≠ d → b ≠ f → c ≠ d → c ≠ f → d ≠ f →
      adj a b → adj b c → adj c d → adj d f → adj f a → False := by
    intro a b c d f hab hac had haf hbc hbd hbf hcd hcf hdf h1 h2 h3 h4 h5
    apply hgirth 5 (Or.inr (Or.inr (Or.inl rfl)))
    refine ⟨![a, b, c, d, f], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
    · intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
  let S₀ : Finset V := {v₀}
  let S₁ : Finset V := N v₀
  let B : V → Finset V := fun u => (N u).erase v₀
  let S₂ : Finset V := S₁.biUnion B
  have hB_card : ∀ u ∈ S₁, (B u).card = 2 := by
    intro u hu
    have hv₀ : v₀ ∈ N u := hN_iff.mpr (adj_symm (hN_iff.mp hu))
    rw [Finset.card_erase_of_mem hv₀, hN_card u]
  have hB_disj : Set.PairwiseDisjoint (S₁ : Set V) B := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (B u₁) (B u₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hwne : w ≠ v₀ := (Finset.mem_erase.mp hw₁).1
    have h1 : adj v₀ u₁ := hN_iff.mp hu₁
    have h2 : adj u₁ w := hN_iff.mp (Finset.mem_erase.mp hw₁).2
    have h3 : adj w u₂ := adj_symm (hN_iff.mp (Finset.mem_erase.mp hw₂).2)
    have h4 : adj u₂ v₀ := adj_symm (hN_iff.mp hu₂)
    exact no4 (adj_ne h1) hwne.symm (adj_ne h4).symm (adj_ne h2) hne (adj_ne h3) h1 h2 h3 h4
  have hS₂_card : S₂.card = 6 := by
    rw [Finset.card_biUnion hB_disj]
    calc
      ∑ u ∈ S₁, (B u).card = ∑ _u ∈ S₁, 2 := Finset.sum_congr rfl hB_card
      _ = S₁.card * 2 := by simp
      _ = 6 := by rw [hN_card v₀]
  have h01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_singleton_left]
    intro hv
    exact adj_ne (hN_iff.mp hv) rfl
  have h02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
    rintro ⟨u, _, hv⟩
    exact (Finset.mem_erase.mp hv).1 rfl
  have h12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro u₂ hu₂ hmem
    obtain ⟨u₁, hu₁, hu₂B⟩ := Finset.mem_biUnion.mp hmem
    have h1 : adj v₀ u₁ := hN_iff.mp hu₁
    have h2 : adj u₁ u₂ := hN_iff.mp (Finset.mem_erase.mp hu₂B).2
    have h3 : adj u₂ v₀ := adj_symm (hN_iff.mp hu₂)
    exact no3 (adj_ne h1) (adj_ne h3).symm (adj_ne h2) h1 h2 h3
  have hunion_card : (S₀ ∪ S₁ ∪ S₂).card = 10 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01, Finset.card_singleton, hN_card v₀, hS₂_card]
  have hunion_eq : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (S₀ ∪ S₁ ∪ S₂).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by rw [hN_card v₀]; omega)
  obtain ⟨u₁, hu₁⟩ := hS₁_ne
  have hB₁_ne : (B u₁).Nonempty := Finset.card_pos.mp (by rw [hB_card u₁ hu₁]; omega)
  obtain ⟨w₁, hw₁⟩ := hB₁_ne
  have hw₁_ne : w₁ ≠ v₀ := (Finset.mem_erase.mp hw₁).1
  have hu₁w₁ : adj u₁ w₁ := hN_iff.mp (Finset.mem_erase.mp hw₁).2
  have hu₁_mem : u₁ ∈ N w₁ := hN_iff.mpr (adj_symm hu₁w₁)
  have hNw₁_card : ((N w₁).erase u₁).card = 2 := by
    rw [Finset.card_erase_of_mem hu₁_mem, hN_card w₁]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < ((N w₁).erase u₁).card by omega)
  have hzu₁ : z ≠ u₁ := (Finset.mem_erase.mp hz).1
  have hw₁z : adj w₁ z := hN_iff.mp (Finset.mem_erase.mp hz).2
  have hz_mem : z ∈ S₀ ∪ S₁ ∪ S₂ := by rw [hunion_eq]; exact Finset.mem_univ z
  have hv₀u₁ : adj v₀ u₁ := hN_iff.mp hu₁
  rcases Finset.mem_union.mp hz_mem with hz01 | hz2
  · rcases Finset.mem_union.mp hz01 with hz0 | hz1
    · have hzv₀ : z = v₀ := Finset.mem_singleton.mp hz0
      subst hzv₀
      exact no3 (adj_ne hv₀u₁) hw₁_ne.symm (adj_ne hu₁w₁) hv₀u₁ hu₁w₁ hw₁z
    · have hzv₀ : adj z v₀ := adj_symm (hN_iff.mp hz1)
      exact no4 (adj_ne hv₀u₁) hw₁_ne.symm (adj_ne hzv₀).symm
        (adj_ne hu₁w₁) hzu₁.symm (adj_ne hw₁z) hv₀u₁ hu₁w₁ hw₁z hzv₀
  · obtain ⟨u₂, hu₂, hzu₂B⟩ := Finset.mem_biUnion.mp hz2
    have hzv₀ : z ≠ v₀ := (Finset.mem_erase.mp hzu₂B).1
    have hu₂z : adj u₂ z := hN_iff.mp (Finset.mem_erase.mp hzu₂B).2
    by_cases heq : u₂ = u₁
    · subst heq
      exact no3 (adj_ne hu₁w₁) hzu₁.symm (adj_ne hw₁z) hu₁w₁ hw₁z (adj_symm hu₂z)
    · have hu₂v₀ : adj u₂ v₀ := adj_symm (hN_iff.mp hu₂)
      have hw₁u₂ : w₁ ≠ u₂ := by
        intro h
        subst h
        exact Finset.disjoint_left.mp h12 hu₂ (Finset.mem_biUnion.mpr ⟨u₁, hu₁, hw₁⟩)
      exact no5 (adj_ne hv₀u₁) hw₁_ne.symm hzv₀.symm (adj_ne hu₂v₀).symm
        (adj_ne hu₁w₁) hzu₁.symm (Ne.symm heq) (adj_ne hw₁z) hw₁u₂ (adj_ne hu₂z).symm
        hv₀u₁ hu₁w₁ hw₁z (adj_symm hu₂z) hu₂v₀
